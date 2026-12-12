"""Comparative offline benchmark runner across MathGenesis E00..E06 presets.

Usage:
    uv run python -m evaluator.benchmark --seeds 42 43 --out-dir runs/benchmark
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from evaluator.human_math import evaluate_run_db
from experiments.run import load_config, run_experiment

DEFAULT_EXPERIMENT_IDS: tuple[str, ...] = ("E00", "E01", "E02", "E03", "E04", "E05", "E06")


def _discover_configs(configs_dir: Path, experiment_ids: list[str] | None) -> list[tuple[str, Path, dict[str, Any]]]:
    targets = list(experiment_ids) if experiment_ids is not None else list(DEFAULT_EXPERIMENT_IDS)
    target_set = set(targets)
    found: dict[str, tuple[Path, dict[str, Any]]] = {}

    for cfg_path in sorted(configs_dir.glob("*.yaml")):
        cfg = load_config(cfg_path)
        exp_id = str(cfg.get("experiment_id", cfg_path.stem.split("_")[0]))
        if exp_id in target_set:
            found[exp_id] = (cfg_path, cfg)

    ordered: list[tuple[str, Path, dict[str, Any]]] = []
    for exp_id in targets:
        if exp_id in found:
            path, cfg = found[exp_id]
            ordered.append((exp_id, path, cfg))
    return ordered


def _mean(values: list[float]) -> float:
    return round(sum(values) / len(values), 4) if values else 0.0


def _format_cli_status(statuses: list[bool | None]) -> str:
    if all(s is None for s in statuses):
        return "SKIPPED"
    passed = sum(1 for s in statuses if s is True)
    total = sum(1 for s in statuses if s is not None)
    return f"{passed}/{total} PASS" if passed == total else f"{passed}/{total} FAIL"


def _render_markdown(report: dict[str, Any]) -> str:
    lines = [
        "# MathGenesis Comparative Benchmark Report",
        "",
        f"- **Seeds**: `{report['seeds']}`",
        f"- **Experiments**: `{', '.join(report['experiment_ids'])}`",
        "",
        "## Summary Comparison (Mean Across Seeds)",
        "",
        "| Exp | Description | Defs | Proved Thms | Abstractions | Derived Thms | Rediscovery Rate | Total Reward | CLI Verify |",
        "|---|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for row in report["by_experiment"]:
        rate_pct = f"{row['mean_rediscovery_rate'] * 100:.1f}%"
        lines.append(
            f"| `{row['experiment_id']}` | {row['description']} | "
            f"{row['mean_defs']:.2f} | {row['mean_proved_theorems']:.2f} | "
            f"{row['mean_abstractions']:.2f} | {row['mean_derived_theorems']:.2f} | "
            f"{rate_pct} ({row['mean_matched_concepts']:.1f}/{row['total_concepts']}) | "
            f"{row['mean_total_reward']:.4f} | {row['cli_verification']} |"
        )

    lines.extend([
        "",
        "## Category Rediscovery Breakdown (Mean Rate)",
        "",
        "| Exp | Arithmetic Ops | Algebraic Laws | Abstract Structures |",
        "|---|---:|---:|---:|",
    ])
    for row in report["by_experiment"]:
        cats = row["mean_category_rates"]
        lines.append(
            f"| `{row['experiment_id']}` | "
            f"{cats.get('arithmetic_ops', 0.0) * 100:.1f}% | "
            f"{cats.get('algebraic_laws', 0.0) * 100:.1f}% | "
            f"{cats.get('abstract_structures', 0.0) * 100:.1f}% |"
        )

    lines.extend(["", "## Per-Run Details", ""])
    lines.append("| Run ID | Seed | Defs | Thms | Abs | Derived | Rediscovery | Reward | CLI |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---|")
    for run in report["runs"]:
        ev = run["evaluation"]
        cli_str = "PASS" if run["cli_verified"] is True else ("FAIL" if run["cli_verified"] is False else "SKIP")
        lines.append(
            f"| `{run['run_id']}` | {run['seed']} | {run['discovered_defs']} | "
            f"{run['proved_theorems']} | {run['abstractions_count']} | "
            f"{run['derived_theorems_count']} | "
            f"{ev['overall_rediscovery_rate'] * 100:.1f}% ({ev['matched_count']}/{ev['total_concepts']}) | "
            f"{run['total_reward']:.4f} | {cli_str} |"
        )
    lines.append("")
    return "\n".join(lines)


def run_comparative_benchmark(
    configs_dir: Path,
    out_dir: Path,
    seeds: list[int],
    experiment_ids: list[str] | None = None,
    *,
    verify_cli: bool = True,
) -> dict[str, Any]:
    """Run E00..E06 across seeds, evaluate each DB read-only, and write JSON + MD reports."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    configs = _discover_configs(Path(configs_dir), experiment_ids)
    if not configs:
        raise ValueError(f"No matching experiment configs found in {configs_dir}")

    all_runs: list[dict[str, Any]] = []
    by_experiment: list[dict[str, Any]] = []

    for exp_id, cfg_path, cfg in configs:
        exp_runs: list[dict[str, Any]] = []
        for seed in seeds:
            run_dir = out_dir / f"{exp_id}_seed{seed}"
            summary = run_experiment(
                cfg,
                run_dir=run_dir,
                seed_override=seed,
                verify_cli=verify_cli,
            )
            evaluation = evaluate_run_db(Path(summary["db_path"]))
            run_record = {
                "run_id": summary["run_id"],
                "experiment_id": exp_id,
                "config_path": str(cfg_path),
                "seed": seed,
                "discovered_defs": int(summary["discovered_defs"]),
                "proved_theorems": int(summary["proved_theorems"]),
                "abstractions_count": len(summary.get("abstractions", [])),
                "derived_theorems_count": len(summary.get("derived_theorems", [])),
                "total_reward": float(summary["total_reward"]),
                "elapsed_sec": float(summary["elapsed_sec"]),
                "cli_verified": summary["cli_verified"],
                "db_path": summary["db_path"],
                "evaluation": evaluation,
            }
            exp_runs.append(run_record)
            all_runs.append(run_record)

        categories = ("arithmetic_ops", "algebraic_laws", "abstract_structures")
        mean_cat_rates = {
            cat: _mean([r["evaluation"]["category_rates"][cat]["rate"] for r in exp_runs])
            for cat in categories
        }
        total_concepts = exp_runs[0]["evaluation"]["total_concepts"] if exp_runs else 0
        by_experiment.append(
            {
                "experiment_id": exp_id,
                "description": str(cfg.get("description", "")),
                "seeds": list(seeds),
                "mean_defs": _mean([float(r["discovered_defs"]) for r in exp_runs]),
                "mean_proved_theorems": _mean([float(r["proved_theorems"]) for r in exp_runs]),
                "mean_abstractions": _mean([float(r["abstractions_count"]) for r in exp_runs]),
                "mean_derived_theorems": _mean([float(r["derived_theorems_count"]) for r in exp_runs]),
                "mean_matched_concepts": _mean([float(r["evaluation"]["matched_count"]) for r in exp_runs]),
                "total_concepts": total_concepts,
                "mean_rediscovery_rate": _mean([float(r["evaluation"]["overall_rediscovery_rate"]) for r in exp_runs]),
                "mean_category_rates": mean_cat_rates,
                "mean_total_reward": _mean([float(r["total_reward"]) for r in exp_runs]),
                "cli_verification": _format_cli_status([r["cli_verified"] for r in exp_runs]),
            }
        )

    report: dict[str, Any] = {
        "configs_dir": str(Path(configs_dir).resolve()),
        "out_dir": str(out_dir.resolve()),
        "seeds": list(seeds),
        "experiment_ids": [e for e, _, _ in configs],
        "by_experiment": by_experiment,
        "runs": all_runs,
    }

    (out_dir / "benchmark_report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    (out_dir / "benchmark_report.md").write_text(_render_markdown(report), encoding="utf-8")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="Run MathGenesis E00..E06 comparative benchmark.")
    parser.add_argument(
        "--configs-dir",
        type=Path,
        default=REPO_ROOT / "experiments" / "configs",
        help="Directory containing E00..E06 YAML configs.",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=REPO_ROOT / "runs" / "benchmark",
        help="Output directory for benchmark runs and reports.",
    )
    parser.add_argument("--seeds", type=int, nargs="+", default=[42], help="Random seeds to run.")
    parser.add_argument(
        "--experiments",
        type=str,
        nargs="+",
        default=None,
        help="Subset of experiment IDs (default: E00..E06).",
    )
    parser.add_argument("--skip-cli-verify", action="store_true", help="Skip offline Lean CLI check.")
    args = parser.parse_args()

    report = run_comparative_benchmark(
        configs_dir=args.configs_dir,
        out_dir=args.out_dir,
        seeds=args.seeds,
        experiment_ids=args.experiments,
        verify_cli=not args.skip_cli_verify,
    )
    print(f"Benchmark complete. Report written to {Path(args.out_dir) / 'benchmark_report.md'}")
    print(f"Experiments evaluated: {', '.join(report['experiment_ids'])}")


if __name__ == "__main__":
    main()
