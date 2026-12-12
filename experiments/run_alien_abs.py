"""E08 Alien / Abstraction-Only Autonomous Theory Formation Experiment.

Explores a wide schema-free grammar conjecture space (180+ candidates/gen) under a
scarce proof budget (6 attempts/gen), rewarding ONLY abstraction, compression, and
graph cohesion while penalizing isolated theorems (zero reward for raw proof count).

Compares:
  - E08_random     : Uniform random selection from surviving grammar candidates
  - E08_neural_abs : Multi-generation RWR + pos/neg Value self-learning on R_abs

Usage:
    uv run python experiments/run_alien_abs.py --config experiments/configs/E08_alien_abs.yaml --out-dir runs/e08_alien_v0.1
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import networkx as nx
import torch

from engine.abstraction import discover_generic_abstractions, format_abstract_law
from engine.grammar_search import GrammarSearchEngine
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from experiments.run import load_config
from models.tokenizer import ASTTokenizer
from models.train import ReplayBuffer, make_neural_scorer, train_generation
from models.transformer import MathGenesisTransformer, TransformerConfig


def _analyze_theory_graph(db: KnowledgeDB) -> dict[str, Any]:
    """Compute cohesion metrics, isolated theorem rate, and abstract structure catalog."""
    decls = db.list_declarations()
    by_name = {d["name"]: d for d in decls}
    g = db.get_dependency_graph()

    concrete_thms = [
        d["name"]
        for d in decls
        if d["kind"] == "theorem"
        and not d["name"].startswith("MG.H.")
        and d["origin"] != "abstraction"
    ]
    gabs_decls = [
        d for d in decls if d["kind"] == "inductive" and d["name"].startswith("MG.GAbs.")
    ]
    ginst_decls = [
        d for d in decls if d["kind"] == "def" and d["name"].startswith("MG.GInst.")
    ]

    # Map each MG.GAbs.* to its instances and underlying theorems
    clustered_thms: set[str] = set()
    catalog: list[dict[str, Any]] = []
    for abs_d in gabs_decls:
        abs_name = abs_d["name"]
        ctors = (abs_d.get("value_ast") or {}).get("ctors", [])
        formula = format_abstract_law(ctors[0]["type"]) if ctors else abs_name
        # Instances point to abs_name via instance_of edge (src=inst, dst=abs_name)
        inst_entries: list[dict[str, Any]] = []
        for inst_d in ginst_decls:
            inst_name = inst_d["name"]
            if g.has_edge(inst_name, abs_name):
                used_thms = [
                    dst
                    for _, dst in g.out_edges(inst_name)
                    if dst in by_name and by_name[dst]["kind"] == "theorem"
                ]
                used_ops = [
                    dst
                    for _, dst in g.out_edges(inst_name)
                    if dst in by_name and by_name[dst]["kind"] == "def" and dst.startswith("MG.D.")
                ]
                for t in used_thms:
                    clustered_thms.add(t)
                inst_entries.append(
                    {"instance": inst_name, "ops": sorted(used_ops), "theorems": sorted(used_thms)}
                )
        catalog.append(
            {
                "name": abs_name,
                "formula": formula,
                "num_instances": len(inst_entries),
                "instances": inst_entries,
            }
        )

    # Subgraph over non-helper theorems + abstractions + instances to measure cohesion
    theory_nodes = set(concrete_thms) | {d["name"] for d in gabs_decls} | {d["name"] for d in ginst_decls}
    sub = g.subgraph(theory_nodes)
    undir = sub.to_undirected()

    isolated_thms: list[str] = []
    for t in concrete_thms:
        in_cluster = t in clustered_thms
        # Connected to another non-helper theorem or abstraction?
        neighbors = set(undir.neighbors(t)) if t in undir else set()
        if not in_cluster and len(neighbors) == 0:
            isolated_thms.append(t)

    comps = [len(c) for c in nx.connected_components(undir)] if undir.number_of_nodes() > 0 else []
    largest_cc = max(comps) if comps else 0

    return {
        "num_concrete_theorems": len(concrete_thms),
        "num_clustered_theorems": len(clustered_thms),
        "num_isolated_theorems": len(isolated_thms),
        "isolated_rate": round(len(isolated_thms) / max(1, len(concrete_thms)), 4),
        "cluster_coverage": round(len(clustered_thms) / max(1, len(concrete_thms)), 4),
        "num_abstract_structures": len(gabs_decls),
        "num_abstract_instances": len(ginst_decls),
        "largest_connected_component": largest_cc,
        "num_connected_components": len(comps),
        "catalog": catalog,
        "isolated_theorem_names": isolated_thms,
        "clustered_theorem_names": sorted(clustered_thms),
    }


def _score_abstraction_only_rewards(
    db: KnowledgeDB,
    weights: dict[str, float],
    step: int,
) -> tuple[float, dict[str, float]]:
    """Compute R_abs = wG*G + wC*C + wU*U_conn - wIso*I[isolated] - wK*K for all declarations."""
    wG = float(weights.get("G", 0.45))
    wC = float(weights.get("C", 0.35))
    wU = float(weights.get("U_conn", 0.20))
    wIso = float(weights.get("isolation_penalty", 0.30))
    wK = float(weights.get("K", 0.05))

    analysis = _analyze_theory_graph(db)
    isolated_set = set(analysis["isolated_theorem_names"])
    clustered_set = set(analysis["clustered_theorem_names"])
    g = db.get_dependency_graph()
    inst_counts = {item["name"]: item["num_instances"] for item in analysis["catalog"]}

    total_r = 0.0
    per_decl: dict[str, float] = {}
    for d in db.list_declarations():
        name = d["name"]
        if name.startswith("MG.H."):
            continue
        kind = d["kind"]
        ast_sz = max(1, int(d.get("ast_size", 1)))
        k_pen = min(1.0, math.log1p(ast_sz) / 6.0)

        if kind == "inductive" and name.startswith("MG.GAbs."):
            n_inst = inst_counts.get(name, 2)
            g_val = min(1.0, 0.5 + 0.15 * n_inst)
            c_val = min(1.0, (n_inst - 1) / max(1.0, n_inst + 1.0))
            u_val = min(1.0, math.log1p(n_inst) / 2.5)
            iso = 0.0
        elif kind == "def" and name.startswith("MG.GInst."):
            g_val, c_val, u_val, iso = 0.4, 0.3, 0.4, 0.0
        elif kind == "theorem":
            in_deg = g.in_degree(name) if name in g else 0
            out_deg = sum(
                1 for _, dst in (g.out_edges(name) if name in g else []) if dst.startswith("MG.T.")
            )
            in_cluster = name in clustered_set
            g_val = 0.6 if in_cluster else 0.0
            c_val = 0.5 if in_cluster else 0.0
            u_val = min(1.0, math.log1p(in_deg + out_deg) / 2.5)
            iso = 1.0 if name in isolated_set else 0.0
        else:
            # Concrete definitions (MG.D.*)
            in_deg = g.in_degree(name) if name in g else 0
            g_val = 0.1
            c_val = 0.0
            u_val = min(1.0, math.log1p(in_deg) / 3.0)
            iso = 0.0

        r_val = wG * g_val + wC * c_val + wU * u_val - wIso * iso - wK * k_pen
        total_r += r_val
        per_decl[name] = r_val
        db.record_reward(
            d["decl_id"],
            step=step,
            N=0.0,
            C=c_val,
            U=u_val,
            G=g_val,
            F=0.0,
            K=k_pen,
            R_total=max(0.0, r_val),  # non-negative target for RWR/Value head
            metadata={"mode": "E08_alien_abs", "isolated": bool(iso), "raw_R": round(r_val, 4)},
        )
    return total_r, per_decl


def run_alien_abs_experiment(
    config: dict[str, Any],
    *,
    mode: str = "E08_neural_abs",
    run_dir: Path,
    seed_override: int | None = None,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """Run one E08 experiment ('E08_random' or 'E08_neural_abs')."""
    if mode not in ("E08_random", "E08_neural_abs"):
        raise ValueError(f"Unknown mode: {mode}")

    t0 = time.perf_counter()
    foundation = str(config.get("foundation", "F2"))
    seed = int(seed_override if seed_override is not None else config.get("seed", 42))
    r_weights = dict(config.get("reward_weights", {}))
    mg_cfg = config.get("multigen", {})
    n_cfg = config.get("neural", {})

    generations = int(mg_cfg.get("generations", 8))
    max_total_defs = int(mg_cfg.get("max_total_defs", 10))
    new_defs_per_gen = int(mg_cfg.get("new_defs_per_gen", 2))
    max_new_conjs = int(mg_cfg.get("max_new_conjectures_per_gen", 180))
    max_proof_attempts = int(mg_cfg.get("max_proof_attempts_per_gen", 6))
    eps_start = float(mg_cfg.get("epsilon_start", 0.20))
    eps_end = float(mg_cfg.get("epsilon_end", 0.05))
    alpha_reward = float(mg_cfg.get("alpha_reward", 0.80))
    max_gabs = int(mg_cfg.get("max_generic_abstractions_per_gen", 4))

    run_dir.mkdir(parents=True, exist_ok=True)
    db_path = run_dir / "knowledge.db"
    run_id = f"{mode}_seed{seed}"

    search_engine = GrammarSearchEngine()
    model: MathGenesisTransformer | None = None
    tokenizer: ASTTokenizer | None = None
    replay_buffer: ReplayBuffer | None = None

    if mode == "E08_neural_abs":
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

    trajectory: list[dict[str, Any]] = []
    total_attempts = 0
    total_hits = 0

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        db.create_run(
            run_id,
            foundation,
            classical_axioms=[],
            seed=seed,
            reward_weights=r_weights,
            lean_version="4.24.0",
        )
        init_resp = client.init(foundation, classical_axioms=[])
        if not init_resp.get("ok"):
            raise RuntimeError(f"Kernel init failed: {init_resp}")

        for gen in range(generations):
            frac = gen / max(1, generations - 1)
            epsilon = eps_start + (eps_end - eps_start) * frac

            scorer = None
            if mode == "E08_neural_abs" and model is not None and tokenizer is not None and gen > 0:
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
                step_offset=gen * 100,
                random_mode=(mode == "E08_random"),
            )
            total_attempts += int(gen_res["proof_attempts"])
            total_hits += int(gen_res["proof_hits"])

            # Schema-agnostic multi-arity anti-unification clustering
            discover_generic_abstractions(
                client, db, max_abstractions=max_gabs, min_similarity=0.70, step=gen + 1
            )

            # Recompute abstraction-only + isolation-penalty rewards on current theory graph
            total_r, _ = _score_abstraction_only_rewards(db, r_weights, step=gen + 1)
            analysis = _analyze_theory_graph(db)

            # Self-learning update in E08_neural_abs
            train_stats: dict[str, Any] | None = None
            if mode == "E08_neural_abs" and model is not None and tokenizer is not None and replay_buffer is not None:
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
                        rwr_temp=float(n_cfg.get("rwr_temp", 2.5)),
                        value_weight=float(n_cfg.get("value_weight", 0.6)),
                        seed=seed + gen * 31,
                    )

            trajectory.append(
                {
                    "generation": gen,
                    "candidate_pool": gen_res["candidate_pool_size"],
                    "surviving_pool": gen_res["surviving_pool_size"],
                    "open_remaining": gen_res["open_remaining"],
                    "attempts": gen_res["proof_attempts"],
                    "hits": gen_res["proof_hits"],
                    "cum_theorems": analysis["num_concrete_theorems"],
                    "cum_abstractions": analysis["num_abstract_structures"],
                    "cum_instances": analysis["num_abstract_instances"],
                    "cluster_coverage": analysis["cluster_coverage"],
                    "isolated_rate": analysis["isolated_rate"],
                    "largest_cc": analysis["largest_connected_component"],
                    "total_R_abs": round(total_r, 4),
                    "train_stats": train_stats,
                }
            )

        export_resp = client.export_lean()
        if not export_resp.get("ok"):
            raise RuntimeError(f"export_lean failed: {export_resp}")
        exported_lean_path = run_dir / "exported_theory.lean"
        exported_lean_path.write_text(export_resp["source"], encoding="utf-8")

        cli_verified = None
        cli_error = ""
        if verify_cli:
            cli_verified, cli_error = verify_lean_file_cli(export_resp["source"], lean_backend_dir)

        final_analysis = _analyze_theory_graph(db)

    elapsed = time.perf_counter() - t0
    summary: dict[str, Any] = {
        "run_id": run_id,
        "mode": mode,
        "seed": seed,
        "generations": generations,
        "elapsed_sec": round(elapsed, 3),
        "total_attempts": total_attempts,
        "total_hits": total_hits,
        "hit_rate": round(total_hits / max(1, total_attempts), 4),
        "final_analysis": final_analysis,
        "final_R_abs": trajectory[-1]["total_R_abs"] if trajectory else 0.0,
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


def run_e08_comparison(
    config: dict[str, Any],
    *,
    out_dir: Path,
    seed: int = 42,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """Run E08_random vs E08_neural_abs and produce alien_theory_report.md."""
    out_dir.mkdir(parents=True, exist_ok=True)
    res_rand = run_alien_abs_experiment(
        config,
        mode="E08_random",
        run_dir=out_dir / f"E08_random_seed{seed}",
        seed_override=seed,
        verify_cli=verify_cli,
        lean_backend_dir=lean_backend_dir,
    )
    res_neural = run_alien_abs_experiment(
        config,
        mode="E08_neural_abs",
        run_dir=out_dir / f"E08_neural_abs_seed{seed}",
        seed_override=seed,
        verify_cli=verify_cli,
        lean_backend_dir=lean_backend_dir,
    )

    lines = [
        "# E08 Alien / Abstraction-Only Autonomous Theory Report",
        "",
        f"- **Seed**: `{seed}`",
        f"- **Generations**: `{config.get('multigen', {}).get('generations', 8)}`",
        f"- **Grammar Candidates / Gen**: `{config.get('multigen', {}).get('max_new_conjectures_per_gen', 180)}`",
        f"- **Scarce Proof Budget / Gen**: `{config.get('multigen', {}).get('max_proof_attempts_per_gen', 6)}`",
        "",
        "## Comparative Cohesion & Abstraction Summary",
        "",
        "| Mode | Attempts | Proved Thms | Hit Rate | Abstract Structures | Instances | Clustered Thms | Isolated Rate | Largest CC | Total $R_{\\text{abs}}$ | CLI Verify |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for res in (res_rand, res_neural):
        fa = res["final_analysis"]
        lines.append(
            f"| `{res['mode']}` | {res['total_attempts']} | {fa['num_concrete_theorems']} | {res['hit_rate']*100:.1f}% "
            f"| {fa['num_abstract_structures']} | {fa['num_abstract_instances']} "
            f"| {fa['num_clustered_theorems']} ({fa['cluster_coverage']*100:.1f}%) "
            f"| {fa['isolated_rate']*100:.1f}% | {fa['largest_connected_component']} "
            f"| {res['final_R_abs']:.3f} | {'PASS' if res['cli_verified'] else 'FAIL'} |"
        )

    for res in (res_neural, res_rand):
        fa = res["final_analysis"]
        lines.extend(["", f"## Discovered Abstract Theory Catalog (`{res['mode']}`)", ""])
        if not fa["catalog"]:
            lines.append("_No abstract structures discovered._")
        else:
            lines.append("| Structure | Instances | Formal Abstract Law (Auto-Translated) | Concrete Ops |")
            lines.append("|---|---:|---|---|")
            for item in fa["catalog"]:
                ops_str = ", ".join(
                    "(" + ", ".join(inst["ops"]) + ")" for inst in item["instances"]
                )
                lines.append(
                    f"| `{item['name']}` | {item['num_instances']} | `{item['formula']}` | `{ops_str}` |"
                )

    # Add Mermaid graph for E08_neural_abs abstract structures
    neural_cat = res_neural["final_analysis"]["catalog"]
    if neural_cat:
        lines.extend(["", "## Autonomous Abstraction Hierarchy (`E08_neural_abs`)", "", "```mermaid", "flowchart LR"])
        for item in neural_cat:
            abs_id = item["name"].replace(".", "_")
            lines.append(f'    {abs_id}["{item["name"]} ({item["num_instances"]} inst)"]')
            for inst in item["instances"]:
                inst_id = inst["instance"].replace(".", "_")
                thms = ", ".join(inst["theorems"])
                lines.append(f'    {inst_id}["{inst["instance"]}: {thms}"] --> {abs_id}')
        lines.append("```")

    report_path = out_dir / "alien_theory_report.md"
    report_path.write_text("\n".join(lines), encoding="utf-8")

    payload = {"seed": seed, "E08_random": res_rand, "E08_neural_abs": res_neural}
    (out_dir / "alien_theory_report.json").write_text(
        json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Run E08 alien / abstraction-only experiment.")
    parser.add_argument(
        "--config",
        type=Path,
        default=REPO_ROOT / "experiments" / "configs" / "E08_alien_abs.yaml",
    )
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--out-dir", type=Path, default=REPO_ROOT / "runs" / "e08_alien_v0.1")
    parser.add_argument("--skip-cli-verify", action="store_true")
    args = parser.parse_args()

    cfg = load_config(args.config)
    run_e08_comparison(
        cfg,
        out_dir=args.out_dir,
        seed=args.seed,
        verify_cli=not args.skip_cli_verify,
    )
    print((args.out_dir / "alien_theory_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
