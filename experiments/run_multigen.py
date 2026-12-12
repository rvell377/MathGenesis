"""Multi-generation Expert Iteration runner and 3-way ablation benchmark for E07.

Compares under identical proof-attempt budgets:
  - E06_budget   : Non-learning baseline (fixed deterministic order)
  - E07_frozen   : Randomly-initialized Transformer scorer, weights NEVER updated
  - E07_multigen : Randomly-initialized Transformer updated every generation via RWR + pos/neg Value

Usage:
    uv run python experiments/run_multigen.py --config experiments/configs/E07_multigen.yaml --ablation --seeds 42
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import torch

from engine.abstraction import AbstractionEngine
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.reward import RewardEvaluator
from engine.search import SearchEngine
from evaluator.human_math import evaluate_run_db
from experiments.run import load_config
from models.tokenizer import ASTTokenizer
from models.train import ReplayBuffer, make_neural_scorer, train_generation
from models.transformer import MathGenesisTransformer, TransformerConfig

VALID_MODES = ("E06_budget", "E07_frozen", "E07_multigen")


def run_multigen_experiment(
    config: dict[str, Any],
    *,
    mode: str = "E07_multigen",
    run_dir: Path,
    seed_override: int | None = None,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """Run a multi-generation budgeted discovery loop in one of the 3 ablation modes."""
    if mode not in VALID_MODES:
        raise ValueError(f"Invalid mode {mode!r}; expected one of {VALID_MODES}")

    t0 = time.perf_counter()
    foundation = str(config.get("foundation", "F2"))
    classical_axioms = list(config.get("classical_axioms", []))
    seed = int(seed_override if seed_override is not None else config.get("seed", 42))
    enable_abstraction = bool(config.get("enable_abstraction", True))
    reward_preset = str(config.get("reward_preset", "E06"))
    weights = config.get("weights")

    mg_cfg = config.get("multigen", {})
    generations = int(mg_cfg.get("generations", 5))
    max_total_defs = int(mg_cfg.get("max_total_defs", 10))
    new_defs_per_gen = int(mg_cfg.get("new_defs_per_gen", 3))
    max_new_conjs = int(mg_cfg.get("max_new_conjectures_per_gen", 35))
    max_proof_attempts = int(mg_cfg.get("max_proof_attempts_per_gen", 12))
    eps_start = float(mg_cfg.get("epsilon_start", 0.20))
    eps_end = float(mg_cfg.get("epsilon_end", 0.05))
    alpha_reward = float(mg_cfg.get("alpha_reward", 0.75))
    max_abs_per_gen = int(mg_cfg.get("max_abstractions_per_gen", 2))

    n_cfg = config.get("neural", {})
    run_dir.mkdir(parents=True, exist_ok=True)
    db_path = run_dir / "knowledge.db"
    run_id = f"{mode}_seed{seed}"

    evaluator = RewardEvaluator(preset=reward_preset, weights=weights)
    search_engine = SearchEngine()
    abstraction_engine = AbstractionEngine()

    # Initialize randomly-initialized Transformer for neural modes (zero external weights)
    model: MathGenesisTransformer | None = None
    tokenizer: ASTTokenizer | None = None
    replay_buffer: ReplayBuffer | None = None
    if mode in ("E07_frozen", "E07_multigen"):
        torch.manual_seed(seed)
        tokenizer = ASTTokenizer(max_vocab_size=int(n_cfg.get("vocab_size", 1024)))
        t_cfg = TransformerConfig(
            vocab_size=tokenizer.max_vocab_size,
            n_layers=int(n_cfg.get("n_layers", 2)),
            d_model=int(n_cfg.get("d_model", 128)),
            n_heads=int(n_cfg.get("n_heads", 4)),
            d_ff=int(n_cfg.get("d_ff", 256)),
            max_seq_len=int(n_cfg.get("max_seq_len", 256)),
            pad_id=tokenizer.pad_id,
        )
        model = MathGenesisTransformer(t_cfg)
        replay_buffer = ReplayBuffer()

    evaluated_names: set[str] = set()
    step_counter = 0
    total_reward = 0.0
    total_attempts = 0
    total_hits = 0
    trajectory: list[dict[str, Any]] = []

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        db.create_run(
            run_id,
            foundation,
            classical_axioms=classical_axioms,
            seed=seed,
            reward_weights=evaluator.weights,
            lean_version="4.24.0",
        )
        init_resp = client.init(foundation, classical_axioms=classical_axioms)
        if not init_resp.get("ok"):
            raise RuntimeError(f"Kernel init failed: {init_resp}")

        for gen in range(generations):
            frac = gen / max(1, generations - 1)
            epsilon = eps_start + (eps_end - eps_start) * frac

            scorer = None
            if model is not None and tokenizer is not None:
                if mode == "E07_frozen" or (mode == "E07_multigen" and gen > 0):
                    scorer = make_neural_scorer(model, tokenizer, alpha_reward=alpha_reward)

            gen_res = search_engine.run_generation_step(
                client,
                db,
                generation=gen,
                seed=seed,
                max_total_defs=max_total_defs,
                new_defs_budget=new_defs_per_gen,
                max_new_conjectures=max_new_conjs,
                max_proof_attempts=max_proof_attempts,
                conjecture_scorer=scorer,
                epsilon=epsilon,
                step_offset=step_counter,
            )
            total_attempts += int(gen_res["proof_attempts"])
            total_hits += int(gen_res["proof_hits"])

            # Evaluate newly added declarations
            for d in db.list_declarations():
                if d["name"] in evaluated_names:
                    continue
                step_counter += 1
                rb = evaluator.evaluate_declaration(db, d["name"], step=step_counter, record=True)
                total_reward += rb.R_total
                evaluated_names.add(d["name"])

            # Run abstraction + structure composition
            abs_res: dict[str, Any] = {
                "abstractions": [],
                "composed_structures": [],
                "derived_theorems": [],
                "compression_ratios": {},
            }
            if enable_abstraction:
                abs_res = abstraction_engine.discover_abstractions(
                    client, db, max_abstractions=max_abs_per_gen, step=step_counter
                )
                for d in db.list_declarations():
                    if d["name"] in evaluated_names:
                        continue
                    step_counter += 1
                    comp_info = abs_res.get("compression_ratios", {}).get(d["name"], {})
                    comp_ratio = (
                        float(comp_info.get("compression_ratio", 0.0))
                        if isinstance(comp_info, dict)
                        else 0.0
                    )
                    n_inst = 2 if d["kind"] == "inductive" else 0
                    rb = evaluator.evaluate_declaration(
                        db,
                        d["name"],
                        step=step_counter,
                        compression_override=comp_ratio,
                        num_instances=n_inst,
                        record=True,
                    )
                    total_reward += rb.R_total
                    evaluated_names.add(d["name"])

            # Update replay buffer & warm-start train in E07_multigen mode
            train_stats: dict[str, Any] | None = None
            if mode == "E07_multigen" and model is not None and tokenizer is not None and replay_buffer is not None:
                replay_buffer.add_positives_from_db(db)
                replay_buffer.add_negatives(gen_res.get("refuted_conjecture_asts", []))
                replay_buffer.add_negatives(gen_res.get("failed_conjecture_asts", []))
                if replay_buffer.summary()["num_positives"] >= 2:
                    train_stats = train_generation(
                        model,
                        tokenizer,
                        replay_buffer,
                        epochs=int(n_cfg.get("epochs_per_gen", 6)),
                        batch_size=int(n_cfg.get("batch_size", 8)),
                        lr=float(n_cfg.get("lr", 5e-4)),
                        rwr_temp=float(n_cfg.get("rwr_temp", 2.0)),
                        value_weight=float(n_cfg.get("value_weight", 0.5)),
                        seed=seed + gen * 31,
                    )
                    ckpt_dir = run_dir / f"gen_{gen}" / "checkpoint"
                    ckpt_dir.mkdir(parents=True, exist_ok=True)
                    tokenizer.save(ckpt_dir / "tokenizer.json")
                    torch.save(
                        {"config": model.cfg.to_dict(), "state_dict": model.state_dict(), "stats": train_stats},
                        ckpt_dir / "model.pt",
                    )

            all_decls = db.list_declarations()
            trajectory.append(
                {
                    "generation": gen,
                    "epsilon": round(epsilon, 4),
                    "new_defs": len(gen_res["new_defs"]),
                    "proof_attempts": gen_res["proof_attempts"],
                    "proof_hits": gen_res["proof_hits"],
                    "hit_rate": round(float(gen_res["hit_rate"]), 4),
                    "refuted_in_gen": len(gen_res["refuted_conjecture_asts"]),
                    "open_remaining": gen_res["open_remaining"],
                    "cum_defs": sum(1 for d in all_decls if d["kind"] == "def" and d["name"].startswith("MG.D.")),
                    "cum_theorems": sum(1 for d in all_decls if d["kind"] == "theorem" and not d["name"].startswith("MG.H.")),
                    "cum_abstractions": sum(1 for d in all_decls if d["kind"] == "inductive" and d["name"].startswith("MG.Abs.")),
                    "cum_composed": sum(1 for d in all_decls if d["kind"] == "inductive" and d["name"].startswith("MG.Comp.")),
                    "cum_reward": round(total_reward, 4),
                    "train_stats": train_stats,
                }
            )

        # Export standalone prelude Lean file & verify via CLI
        export_resp = client.export_lean()
        if not export_resp.get("ok"):
            raise RuntimeError(f"export_lean failed: {export_resp}")
        exported_lean_path = run_dir / "exported_theory.lean"
        exported_lean_path.write_text(export_resp["source"], encoding="utf-8")

        cli_verified = None
        cli_error = ""
        if verify_cli:
            cli_verified, cli_error = verify_lean_file_cli(export_resp["source"], lean_backend_dir)

        all_decls = db.list_declarations()

    # Strictly offline, read-only human-math evaluation (NEVER fed back to the search loop)
    eval_res = evaluate_run_db(db_path)
    elapsed_sec = time.perf_counter() - t0

    summary: dict[str, Any] = {
        "run_id": run_id,
        "mode": mode,
        "foundation": foundation,
        "seed": seed,
        "generations": generations,
        "elapsed_sec": round(elapsed_sec, 3),
        "total_proof_attempts": total_attempts,
        "total_proof_hits": total_hits,
        "overall_hit_rate": round(total_hits / max(1, total_attempts), 4),
        "total_declarations": len(all_decls),
        "total_defs": sum(1 for d in all_decls if d["kind"] == "def" and d["name"].startswith("MG.D.")),
        "total_theorems": sum(1 for d in all_decls if d["kind"] == "theorem" and not d["name"].startswith("MG.H.")),
        "total_abstractions": sum(1 for d in all_decls if d["kind"] == "inductive" and d["name"].startswith("MG.Abs.")),
        "total_composed": sum(1 for d in all_decls if d["kind"] == "inductive" and d["name"].startswith("MG.Comp.")),
        "total_reward": round(total_reward, 4),
        "rediscovery_rate": round(float(eval_res["overall_rediscovery_rate"]), 4),
        "matched_concepts": sorted(eval_res["matched_concepts"]),
        "cli_verified": cli_verified,
        "trajectory": trajectory,
        "db_path": str(db_path),
        "exported_lean_path": str(exported_lean_path),
    }
    if cli_verified is False:
        summary["cli_error"] = cli_error

    (run_dir / "summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return summary


def run_3way_ablation(
    config: dict[str, Any],
    *,
    out_dir: Path,
    seeds: list[int] | None = None,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """Run E06_budget vs E07_frozen vs E07_multigen under identical budgets and write report."""
    seed_list = seeds or [42]
    out_dir.mkdir(parents=True, exist_ok=True)
    runs: list[dict[str, Any]] = []

    for mode in VALID_MODES:
        for s in seed_list:
            res = run_multigen_experiment(
                config,
                mode=mode,
                run_dir=out_dir / f"{mode}_seed{s}",
                seed_override=s,
                verify_cli=verify_cli,
                lean_backend_dir=lean_backend_dir,
            )
            runs.append(res)

    # Aggregate means per mode
    agg: dict[str, dict[str, Any]] = {}
    for mode in VALID_MODES:
        m_runs = [r for r in runs if r["mode"] == mode]
        n = max(1, len(m_runs))
        agg[mode] = {
            "runs": len(m_runs),
            "mean_attempts": round(sum(r["total_proof_attempts"] for r in m_runs) / n, 2),
            "mean_hits": round(sum(r["total_proof_hits"] for r in m_runs) / n, 2),
            "mean_hit_rate": round(sum(r["overall_hit_rate"] for r in m_runs) / n, 4),
            "mean_theorems": round(sum(r["total_theorems"] for r in m_runs) / n, 2),
            "mean_abstractions": round(sum(r["total_abstractions"] for r in m_runs) / n, 2),
            "mean_composed": round(sum(r["total_composed"] for r in m_runs) / n, 2),
            "mean_reward": round(sum(r["total_reward"] for r in m_runs) / n, 4),
            "mean_rediscovery_rate": round(sum(r["rediscovery_rate"] for r in m_runs) / n, 4),
            "cli_pass": f"{sum(1 for r in m_runs if r['cli_verified'])}/{len(m_runs)}",
        }

    report = {"seeds": seed_list, "summary_by_mode": agg, "runs": runs}
    (out_dir / "multigen_ablation_report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8"
    )

    lines = [
        "# E07 Multi-Generation 3-Way Ablation Report",
        "",
        f"- **Seeds**: `{seed_list}`",
        f"- **Generations**: `{config.get('multigen', {}).get('generations', 5)}`",
        f"- **Proof Budget / Gen**: `{config.get('multigen', {}).get('max_proof_attempts_per_gen', 12)}`",
        "",
        "## Summary Comparison (Mean Across Seeds)",
        "",
        "| Mode | Attempts | Proof Hits | Hit Rate | Total Thms | Semigroup Abs | Monoid Comp | Total Reward | Rediscovery | CLI Verify |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for mode in VALID_MODES:
        a = agg[mode]
        lines.append(
            f"| `{mode}` | {a['mean_attempts']:.1f} | {a['mean_hits']:.1f} | {a['mean_hit_rate']*100:.1f}% "
            f"| {a['mean_theorems']:.1f} | {a['mean_abstractions']:.1f} | {a['mean_composed']:.1f} "
            f"| {a['mean_reward']:.4f} | {a['mean_rediscovery_rate']*100:.1f}% | {a['cli_pass']} PASS |"
        )

    lines.extend(["", "## Generation-by-Generation Trajectory (First Seed)", ""])
    first_seed = seed_list[0]
    for mode in VALID_MODES:
        r = next(x for x in runs if x["mode"] == mode and x["seed"] == first_seed)
        lines.append(f"### `{mode}` (seed={first_seed})")
        lines.append("")
        lines.append("| Gen | Attempts | Hits | Hit Rate | Cum Defs | Cum Thms | Abs | Comp | Cum Reward | Train Loss |")
        lines.append("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
        for row in r["trajectory"]:
            ts = row.get("train_stats")
            loss_str = f"{ts['initial_loss']:.2f} -> {ts['final_loss']:.2f}" if isinstance(ts, dict) else "-"
            lines.append(
                f"| {row['generation']} | {row['proof_attempts']} | {row['proof_hits']} "
                f"| {row['hit_rate']*100:.1f}% | {row['cum_defs']} | {row['cum_theorems']} "
                f"| {row['cum_abstractions']} | {row['cum_composed']} | {row['cum_reward']:.3f} | {loss_str} |"
            )
        lines.append("")

    (out_dir / "multigen_ablation_report.md").write_text("\n".join(lines), encoding="utf-8")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="Run E07 multi-generation neural-guided search.")
    parser.add_argument(
        "--config",
        type=Path,
        default=REPO_ROOT / "experiments" / "configs" / "E07_multigen.yaml",
    )
    parser.add_argument("--mode", choices=VALID_MODES, default="E07_multigen")
    parser.add_argument("--ablation", action="store_true", help="Run full 3-way ablation comparison.")
    parser.add_argument("--seeds", type=int, nargs="+", default=[42])
    parser.add_argument("--out-dir", type=Path, default=REPO_ROOT / "runs" / "e07_multigen")
    parser.add_argument("--skip-cli-verify", action="store_true")
    args = parser.parse_args()

    cfg = load_config(args.config)
    if args.ablation:
        report = run_3way_ablation(
            cfg,
            out_dir=args.out_dir,
            seeds=args.seeds,
            verify_cli=not args.skip_cli_verify,
        )
        print(json.dumps(report["summary_by_mode"], indent=2, ensure_ascii=False))
    else:
        summary = run_multigen_experiment(
            cfg,
            mode=args.mode,
            run_dir=args.out_dir / f"{args.mode}_seed{args.seeds[0]}",
            seed_override=args.seeds[0],
            verify_cli=not args.skip_cli_verify,
        )
        print(json.dumps(summary, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
