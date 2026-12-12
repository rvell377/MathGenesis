"""CLI experiment runner for Project MathGenesis (Phase 2 & 3).

Usage:
    uv run python experiments/run.py --config experiments/configs/E06_balanced.yaml
    uv run python experiments/run.py --config experiments/configs/E06_balanced.yaml --no-abstraction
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

import yaml

from engine.abstraction import AbstractionEngine
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.logic_search import LogicSearchEngine
from engine.reward import RewardEvaluator
from engine.search import SearchEngine


def load_config(config_path: Path) -> dict[str, Any]:
    with config_path.open("r", encoding="utf-8") as fh:
        data = yaml.safe_load(fh)
    if not isinstance(data, dict):
        raise ValueError(f"Invalid YAML config: {config_path}")
    return data


def run_experiment(
    config: dict[str, Any],
    *,
    run_dir: Path,
    seed_override: int | None = None,
    abstraction_override: bool | None = None,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """Execute a complete reproducible MathGenesis experiment run."""
    t0 = time.perf_counter()
    exp_id = str(config.get("experiment_id", "custom"))
    foundation = str(config.get("foundation", "F2"))
    classical_axioms = list(config.get("classical_axioms", []))
    seed = int(seed_override if seed_override is not None else config.get("seed", 42))
    enable_abstraction = (
        bool(abstraction_override)
        if abstraction_override is not None
        else bool(config.get("enable_abstraction", True))
    )
    enable_neural = bool(config.get("enable_neural_training", False))
    neural_cfg = config.get("neural", {})
    reward_preset = str(config.get("reward_preset", exp_id if exp_id.startswith("E0") else "E06"))
    weights = config.get("weights")
    search_cfg = config.get("search", {})
    max_defs = int(search_cfg.get("max_defs", 8))
    max_conjectures = int(search_cfg.get("max_conjectures", 120))
    max_proof_passes = int(search_cfg.get("max_proof_passes", 3))
    max_abstractions = int(config.get("max_abstractions", 3))

    run_dir.mkdir(parents=True, exist_ok=True)
    db_path = run_dir / "knowledge.db"
    run_id = f"{exp_id}_seed{seed}_{'abs' if enable_abstraction else 'noabs'}"

    evaluator = RewardEvaluator(preset=reward_preset, weights=weights)
    search_engine = SearchEngine()
    abstraction_engine = AbstractionEngine()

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

        # Phase 2: Non-learning search (dispatches by Foundation)
        if foundation == "F1":
            logic_engine = LogicSearchEngine()
            search_res = logic_engine.run_search(
                client,
                db,
                seed=seed,
                classical=bool(classical_axioms),
                max_conjectures=max_conjectures,
            )
            search_res.setdefault("discovered_defs", [])
        else:
            search_res = search_engine.run_search(
                client,
                db,
                seed=seed,
                max_defs=max_defs,
                max_conjectures=max_conjectures,
                max_proof_passes=max_proof_passes,
            )

        # Evaluate Phase 2 declarations
        step_counter = 0
        total_reward = 0.0
        for decl in db.list_declarations():
            step_counter += 1
            rb = evaluator.evaluate_declaration(db, decl["name"], step=step_counter, record=True)
            total_reward += rb.R_total

        # Phase 3: Concept discovery / abstraction (if enabled)
        abs_res: dict[str, Any] = {
            "abstractions": [],
            "instances": [],
            "derived_theorems": [],
            "compression_ratios": {},
        }
        if enable_abstraction:
            abs_res = abstraction_engine.discover_abstractions(
                client, db, max_abstractions=max_abstractions
            )
            for abs_item in abs_res.get("abstractions", []):
                abs_name = abs_item["name"] if isinstance(abs_item, dict) else str(abs_item)
                step_counter += 1
                comp_info = abs_res.get("compression_ratios", {}).get(abs_name, {})
                comp_ratio = float(comp_info.get("compression_ratio", 0.0)) if isinstance(comp_info, dict) else 0.0
                n_inst = len(abs_item.get("instances", [])) if isinstance(abs_item, dict) else 2
                rb = evaluator.evaluate_declaration(
                    db,
                    abs_name,
                    step=step_counter,
                    compression_override=comp_ratio,
                    num_instances=max(2, n_inst),
                    record=True,
                )
                total_reward += rb.R_total
            for dt_item in abs_res.get("derived_theorems", []):
                dt_name = dt_item["name"] if isinstance(dt_item, dict) else str(dt_item)
                step_counter += 1
                rb = evaluator.evaluate_declaration(db, dt_name, step=step_counter, record=True)
                total_reward += rb.R_total

        # Phase 4: Optional self-supervised training of randomly-initialized AST Transformer
        neural_stats: dict[str, Any] | None = None
        if enable_neural:
            from models.train import train_from_knowledge_db
            from models.transformer import TransformerConfig

            t_cfg = TransformerConfig(
                vocab_size=int(neural_cfg.get("vocab_size", 1024)),
                n_layers=int(neural_cfg.get("n_layers", 6)),
                d_model=int(neural_cfg.get("d_model", 256)),
                n_heads=int(neural_cfg.get("n_heads", 8)),
                d_ff=int(neural_cfg.get("d_ff", 1024)),
                max_seq_len=int(neural_cfg.get("max_seq_len", 512)),
            )
            _, _, t_stats = train_from_knowledge_db(
                db,
                cfg=t_cfg,
                epochs=int(neural_cfg.get("epochs", 8)),
                batch_size=int(neural_cfg.get("batch_size", 8)),
                lr=float(neural_cfg.get("lr", 3e-4)),
                seed=seed,
                checkpoint_dir=run_dir / "checkpoint",
            )
            neural_stats = t_stats.to_dict()

        # Export standalone prelude Lean file
        export_resp = client.export_lean()
        if not export_resp.get("ok"):
            raise RuntimeError(f"export_lean failed: {export_resp}")
        exported_lean_path = run_dir / "exported_theory.lean"
        exported_lean_path.write_text(export_resp["source"], encoding="utf-8")

        cli_verified = None
        cli_output = ""
        if verify_cli:
            cli_verified, cli_output = verify_lean_file_cli(export_resp["source"], lean_backend_dir)

        all_decls = db.list_declarations()
        dep_graph = db.get_dependency_graph()
        elapsed_sec = time.perf_counter() - t0

        summary = {
            "run_id": run_id,
            "experiment_id": exp_id,
            "foundation": foundation,
            "seed": seed,
            "enable_abstraction": enable_abstraction,
            "reward_preset": reward_preset,
            "elapsed_sec": round(elapsed_sec, 3),
            "total_declarations": len(all_decls),
            "discovered_defs": len(search_res.get("discovered_defs", [])),
            "proved_theorems": len(search_res.get("proved_theorems", [])),
            "refuted_conjectures": len(search_res.get("refuted_conjectures", [])),
            "abstractions": abs_res.get("abstractions", []),
            "composed_structures": abs_res.get("composed_structures", []),
            "instances": abs_res.get("instances", []),
            "derived_theorems": abs_res.get("derived_theorems", []),
            "compression_ratios": abs_res.get("compression_ratios", {}),
            "dependency_edges": dep_graph.number_of_edges(),
            "total_reward": round(total_reward, 4),
            "mean_reward": round(total_reward / max(1, step_counter), 4),
            "neural_training": neural_stats,
            "cli_verified": cli_verified,
            "exported_lean_path": str(exported_lean_path),
            "db_path": str(db_path),
        }
        if cli_verified is False:
            summary["cli_error"] = cli_output

        (run_dir / "summary.json").write_text(
            json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run a Project MathGenesis experiment.")
    parser.add_argument(
        "--config",
        type=Path,
        default=REPO_ROOT / "experiments" / "configs" / "E06_balanced.yaml",
        help="Path to YAML experiment config.",
    )
    parser.add_argument("--seed", type=int, default=None, help="Override random seed.")
    parser.add_argument(
        "--abstraction",
        dest="abstraction",
        action="store_true",
        default=None,
        help="Force-enable Phase 3 abstraction.",
    )
    parser.add_argument(
        "--no-abstraction",
        dest="abstraction",
        action="store_false",
        help="Force-disable Phase 3 abstraction (control group).",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="Output directory for SQLite DB, JSONL events, exported Lean, and summary.",
    )
    parser.add_argument("--skip-cli-verify", action="store_true", help="Skip offline `lean` CLI check.")
    args = parser.parse_args()

    cfg = load_config(args.config)
    exp_id = cfg.get("experiment_id", "custom")
    seed = args.seed if args.seed is not None else cfg.get("seed", 42)
    abs_flag = args.abstraction if args.abstraction is not None else cfg.get("enable_abstraction", True)
    out_dir = args.out_dir or (
        REPO_ROOT / "runs" / f"{exp_id}_seed{seed}_{'abs' if abs_flag else 'noabs'}"
    )

    summary = run_experiment(
        cfg,
        run_dir=out_dir,
        seed_override=args.seed,
        abstraction_override=args.abstraction,
        verify_cli=not args.skip_cli_verify,
    )
    print(json.dumps(summary, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
