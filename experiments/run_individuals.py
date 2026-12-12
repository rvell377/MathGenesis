"""Multi-Individual (Multi-Seed) Divergence Experiment Harness for Project MathGenesis.

Spawns K completely independent individuals from scratch (separate random weights,
separate KnowledgeDB, separate ASTTokenizer, zero cross-contamination) under identical
conditions, and measures:
  1. Pairwise Canonical Abstract-Law Jaccard Similarity Matrix (field-permutation invariant)
  2. Universal (convergent) abstractions discovered by multiple individuals
  3. Individual-unique (divergent) abstractions discovered by only a single individual
  4. Per-individual quantitative summary (proved theorems, abstractions, instances, R_abs, CLI verify)

Usage:
    uv run python experiments/run_individuals.py --config experiments/configs/E08_alien_abs.yaml --seeds 101 202 303 --out-dir runs/individuals_v0.1
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from engine.abstraction import _canonical_gabs_signature, _unpack_gabs_ctor, format_abstract_law
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR
from engine.knowledge_db import KnowledgeDB
from experiments.run import load_config
from experiments.run_alien_abs import run_alien_abs_experiment


def _extract_canonical_laws(db_path: Path) -> dict[str, dict[str, Any]]:
    """Read-only extraction of canonical (field-permutation-invariant) abstract law signatures."""
    laws: dict[str, dict[str, Any]] = {}
    with KnowledgeDB(db_path) as db:
        decls = db.list_declarations(kind="inductive")
        g = db.get_dependency_graph()
        for d in decls:
            if not d["name"].startswith("MG.GAbs."):
                continue
            ctors = (d.get("value_ast") or {}).get("ctors") or []
            if len(ctors) != 1:
                continue
            ctor_type = ctors[0]["type"]
            unpacked = _unpack_gabs_ctor(ctor_type)
            if unpacked is None:
                continue
            op_arities, law_ast = unpacked
            sig = _canonical_gabs_signature(op_arities, law_ast)
            formula = format_abstract_law(ctor_type)
            n_inst = g.in_degree(d["name"]) if d["name"] in g else 0
            laws[sig] = {
                "name": d["name"],
                "formula": formula,
                "op_arities": op_arities,
                "num_instances": n_inst,
            }
    return laws


def run_individuals_experiment(
    config: dict[str, Any],
    *,
    seeds: list[int],
    mode: str = "E08_neural_abs",
    out_dir: Path,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """Run K independent individuals from scratch and measure convergence vs divergence."""
    out_dir.mkdir(parents=True, exist_ok=True)
    individuals: list[dict[str, Any]] = []
    laws_by_ind: dict[str, dict[str, dict[str, Any]]] = {}

    for idx, seed in enumerate(seeds, 1):
        ind_id = f"Ind_{idx:02d}_seed{seed}"
        res = run_alien_abs_experiment(
            config,
            mode=mode,
            run_dir=out_dir / ind_id,
            seed_override=seed,
            verify_cli=verify_cli,
            lean_backend_dir=lean_backend_dir,
        )
        res["individual_id"] = ind_id
        individuals.append(res)
        laws_by_ind[ind_id] = _extract_canonical_laws(Path(res["db_path"]))

    # Pairwise Jaccard similarity matrix over canonical abstract law sets
    ind_ids = [r["individual_id"] for r in individuals]
    jaccard_matrix: dict[str, dict[str, float]] = {}
    pairwise_vals: list[float] = []
    for a in ind_ids:
        jaccard_matrix[a] = {}
        sa = set(laws_by_ind[a].keys())
        for b in ind_ids:
            sb = set(laws_by_ind[b].keys())
            union = sa | sb
            j = (len(sa & sb) / len(union)) if union else 1.0
            jaccard_matrix[a][b] = round(j, 4)
            if a < b:
                pairwise_vals.append(j)

    mean_jaccard = round(sum(pairwise_vals) / len(pairwise_vals), 4) if pairwise_vals else 1.0

    # Classify canonical laws into Convergent (>=2 individuals) vs Unique (1 individual)
    law_occurrences: dict[str, list[tuple[str, dict[str, Any]]]] = defaultdict(list)
    for ind_id in ind_ids:
        for sig, meta in laws_by_ind[ind_id].items():
            law_occurrences[sig].append((ind_id, meta))

    convergent: list[dict[str, Any]] = []
    unique: list[dict[str, Any]] = []
    for sig, occs in law_occurrences.items():
        entry = {
            "signature_hash": sig[:16],
            "formula": occs[0][1]["formula"],
            "num_individuals": len(occs),
            "individuals": [o[0] for o in occs],
            "total_instances": sum(o[1]["num_instances"] for o in occs),
        }
        if len(occs) >= 2:
            convergent.append(entry)
        else:
            unique.append(entry)

    convergent.sort(key=lambda x: (x["num_individuals"], x["total_instances"]), reverse=True)
    unique.sort(key=lambda x: x["total_instances"], reverse=True)

    # Render Markdown report
    lines = [
        "# MathGenesis Multi-Individual Divergence Report",
        "",
        f"- **Mode**: `{mode}`",
        f"- **Individuals (Seeds)**: `{seeds}` ({len(seeds)} independent runs from scratch)",
        f"- **Generations**: `{config.get('multigen', {}).get('generations', 8)}`",
        f"- **Mean Pairwise Abstract-Law Jaccard Similarity**: **{mean_jaccard*100:.1f}%** (0% = completely distinct, 100% = identical)",
        f"- **Total Distinct Canonical Abstract Laws**: `{len(law_occurrences)}` "
        f"(Convergent >=2 inds: `{len(convergent)}`, Unique to 1 ind: `{len(unique)}`)",
        "",
        "## Per-Individual Summary",
        "",
        "| Individual | Seed | Proved Thms | Hit Rate | Abstract Structures | Instances | Clustered % | Isolated % | Largest CC | Total $R_{\\text{abs}}$ | CLI |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for r in individuals:
        fa = r["final_analysis"]
        lines.append(
            f"| `{r['individual_id']}` | {r['seed']} | {fa['num_concrete_theorems']} | {r['hit_rate']*100:.1f}% "
            f"| {fa['num_abstract_structures']} | {fa['num_abstract_instances']} "
            f"| {fa['cluster_coverage']*100:.1f}% | {fa['isolated_rate']*100:.1f}% "
            f"| {fa['largest_connected_component']} | {r['final_R_abs']:.3f} | {'PASS' if r['cli_verified'] else 'FAIL'} |"
        )

    lines.extend(["", "## Pairwise Abstract-Law Jaccard Similarity Matrix", ""])
    header = "| Individual | " + " | ".join(f"`{i}`" for i in ind_ids) + " |"
    sep = "|---|" + "---:|" * len(ind_ids)
    lines.extend([header, sep])
    for a in ind_ids:
        row = f"| `{a}` | " + " | ".join(f"{jaccard_matrix[a][b]*100:.1f}%" for b in ind_ids) + " |"
        lines.append(row)

    lines.extend(["", "## Convergent Abstractions (Discovered Independently by >= 2 Individuals)", ""])
    if not convergent:
        lines.append("_No shared canonical abstractions across individuals (100% divergent)._")
    else:
        lines.append("| Formula | Found By (#) | Individuals | Total Instances |")
        lines.append("|---|---:|---|---:|")
        for c in convergent:
            lines.append(
                f"| `{c['formula']}` | {c['num_individuals']}/{len(seeds)} | {', '.join(c['individuals'])} | {c['total_instances']} |"
            )

    lines.extend(["", "## Individual-Unique Abstractions (Divergent Mathematical Cultures)", ""])
    if not unique:
        lines.append("_No individual-unique abstractions._")
    else:
        lines.append("| Individual | Instances | Formula |")
        lines.append("|---|---:|---|")
        for u in unique[:25]:
            lines.append(f"| `{u['individuals'][0]}` | {u['total_instances']} | `{u['formula']}` |")

    report_md = "\n".join(lines)
    (out_dir / "individuals_divergence_report.md").write_text(report_md, encoding="utf-8")

    payload = {
        "mode": mode,
        "seeds": seeds,
        "mean_pairwise_jaccard": mean_jaccard,
        "total_distinct_laws": len(law_occurrences),
        "convergent_laws": convergent,
        "unique_laws": unique,
        "jaccard_matrix": jaccard_matrix,
        "individuals": individuals,
    }
    (out_dir / "individuals_divergence_report.json").write_text(
        json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Run K independent MathGenesis individuals and compare divergence.")
    parser.add_argument(
        "--config",
        type=Path,
        default=REPO_ROOT / "experiments" / "configs" / "E08_alien_abs.yaml",
    )
    parser.add_argument("--seeds", type=int, nargs="+", default=[101, 202, 303])
    parser.add_argument("--mode", choices=("E08_random", "E08_neural_abs"), default="E08_neural_abs")
    parser.add_argument("--out-dir", type=Path, default=REPO_ROOT / "runs" / "individuals_v0.1")
    parser.add_argument("--skip-cli-verify", action="store_true")
    args = parser.parse_args()

    cfg = load_config(args.config)
    run_individuals_experiment(
        cfg,
        seeds=args.seeds,
        mode=args.mode,
        out_dir=args.out_dir,
        verify_cli=not args.skip_cli_verify,
    )
    print((args.out_dir / "individuals_divergence_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
