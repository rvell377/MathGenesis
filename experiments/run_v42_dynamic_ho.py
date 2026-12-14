"""MathGenesis v4.2 Experiment Runner: Dynamic-Signature Dependent Telescope
Anti-Unification & Generic Polymorphic Composition Synthesis on Foundation-1.

Runs across multiple infinite inductive schemas (`--smoke` for 3 schemas, or
full mode with `--max-schemas 8`), collecting a heterogeneous pool of concrete
Lean-proved theorems spanning:
  - binary-op homomorphisms
  - unary-op homomorphisms
  - single-type unary & binary endomorphisms
  - relation-preserving monotone maps (with hidden codomain carrier inferred
    purely via recursive type-level anti-unification)
  - 2-op structure homomorphisms

Feeds the entire mixed pool into `discover_dynamic_predicates` (ZERO hardcoded
role tables or fixed binder shapes), synthesizes and verifies generic
polymorphic composition theorems for every composable predicate, instantiates
composed theorems in 1 step, and verifies the exported Lean 4 file via
independent `lean` CLI with `used_axioms == []`.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from engine.dynamic_ho_predicates import (
    ConcreteTheorem,
    derive_relation_monotone_maps,
    derive_two_op_homomorphisms,
    discover_dynamic_predicates,
    discover_single_type_endomorphisms,
    discover_unary_homomorphisms,
    instantiate_dynamic_composition_all,
    synthesize_dynamic_composition_proof,
)
from engine.higher_order_predicates import (
    _homomorphism_orientation,
    discover_general_cross_homomorphisms,
    synthesize_cross_maps,
)
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers

DEFAULT_SCHEMA_SIGNATURES: tuple[tuple[int, ...], ...] = (
    (0, 1, 1, 1),
    (0, 1, 1),
    (0, 1),
    (0, 0, 1),
    (0, 1, 2),
    (0, 2),
    (0, 1, 1, 2),
    (0, 0, 1, 1),
)


def run_experiment(*, max_schemas: int, out_dir: Path) -> dict[str, Any]:
    t0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "dynamic_ho.db"
    if db_path.exists():
        db_path.unlink()

    sigs = list(DEFAULT_SCHEMA_SIGNATURES[: max(3, min(max_schemas, len(DEFAULT_SCHEMA_SIGNATURES)))])

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        init_res = client.init("F1", classical_axioms=[])
        if not init_res.get("ok"):
            raise RuntimeError(f"Failed to init F1 kernel: {init_res}")
        db.create_run(
            "v42_dynamic_ho",
            "F1",
            classical_axioms=[],
            seed=0,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)

        schemas: list[InfiniteSchema] = []
        ops_by_schema: dict[str, list[RecursiveOp]] = {}
        thms_by_schema: dict[str, list[ProvedEquation]] = {}

        op_id = 1
        thm_id = 1
        for idx, sig in enumerate(sigs, start=1):
            sc = declare_infinite_schema(client, db, name=f"MG.Type.{idx:04d}", arity_sig=sig)
            schemas.append(sc)
            ops = synthesize_grammar_ops(client, db, sc, max_unary=2, max_binary=2, start_op_id=op_id)
            op_id += max(10, len(ops) + 1)
            thms, _ = discover_infinite_theorems(client, db, sc, ops, max_rounds=2, start_thm_id=thm_id)
            thm_id += max(50, len(thms) + 1)
            ops_by_schema[sc.name] = ops
            thms_by_schema[sc.name] = thms

        # Collect concrete theorems across all shapes
        all_bin_eqs = []
        all_bin_theorems: list[ConcreteTheorem] = []
        all_uhoms: list[ConcreteTheorem] = []
        all_uendos: list[ConcreteTheorem] = []
        all_bendos: list[ConcreteTheorem] = []

        map_id = 1
        # Cross-type pairs (i -> i+1)
        for idx in range(len(schemas) - 1):
            s_src = schemas[idx]
            s_dst = schemas[idx + 1]
            cmaps = synthesize_cross_maps(
                client, db, s_src, s_dst, ops_by_schema[s_dst.name], max_maps=3, start_map_id=map_id
            )
            map_id += max(10, len(cmaps) + 1)
            if not cmaps:
                continue

            tag = f"{idx + 1}_{idx + 2}"
            bin_res = discover_general_cross_homomorphisms(
                client,
                db,
                s_src,
                s_dst,
                ops_by_schema[s_src.name],
                ops_by_schema[s_dst.name],
                thms_by_schema[s_dst.name],
                cmaps,
                tag=tag,
                start_tid=1,
            )
            for eq in bin_res["proved_equations"]:
                all_bin_eqs.append(eq)
                all_bin_theorems.append(
                    ConcreteTheorem(name=eq.theorem_name, type_ast=eq.goal_ast, category="binary_hom")
                )

            uhoms = discover_unary_homomorphisms(
                client,
                db,
                s_src,
                s_dst,
                ops_by_schema[s_src.name],
                ops_by_schema[s_dst.name],
                thms_by_schema[s_dst.name],
                cmaps,
                tag=tag,
                start_tid=1,
            )
            all_uhoms.extend(uhoms)

        # Single-type endomorphisms on each schema
        for idx, sc in enumerate(schemas):
            self_maps = synthesize_cross_maps(
                client, db, sc, sc, ops_by_schema[sc.name], max_maps=3, start_map_id=map_id
            )
            map_id += max(10, len(self_maps) + 1)
            if not self_maps:
                continue
            endo_res = discover_single_type_endomorphisms(
                client,
                db,
                sc,
                ops_by_schema[sc.name],
                thms_by_schema[sc.name],
                self_maps,
                tag=f"s{idx + 1}",
                start_tid=1,
            )
            all_uendos.extend(endo_res["unary_endos"])
            all_bendos.extend(endo_res["binary_endos"])

        # Relation-preserving monotone maps
        schemas_by_name = {s.name: s for s in schemas}
        ops_by_name = {op.name: op for ops in ops_by_schema.values() for op in ops}
        mono_res = derive_relation_monotone_maps(
            client, db, schemas_by_name, ops_by_name, all_bin_eqs, start_tid=1, max_theorems=30
        )
        all_monos = mono_res["theorems"]

        # 2-op structure homomorphisms
        true_bin_homs = [
            ConcreteTheorem(name=e.theorem_name, type_ast=e.goal_ast, category="binary_hom")
            for e in all_bin_eqs
            if _homomorphism_orientation(e.lhs_gterm, e.rhs_gterm) is not None
        ]
        all_two_op = derive_two_op_homomorphisms(
            client, db, all_uhoms, true_bin_homs, start_tid=1, max_theorems=20
        )

        # Run signature-agnostic dynamic dependent telescope anti-unification over the ENTIRE mixed pool!
        mixed_pool = all_bin_theorems + all_uhoms + all_uendos + all_bendos + all_monos + all_two_op
        preds = discover_dynamic_predicates(client, db, mixed_pool, min_instances=2, start_pred_id=1)

        # Synthesize generic polymorphic composition theorems & 1-step instantiations
        pred_reports: list[dict[str, Any]] = []
        total_comp_proved = 0
        total_comp_instantiations = 0
        for p in preds:
            comp = synthesize_dynamic_composition_proof(client, db, p, max_depth=3)
            insts: list[dict[str, Any]] = []
            if comp.get("verified"):
                total_comp_proved += 1
                insts = instantiate_dynamic_composition_all(
                    client, db, p, comp, start_cid=1, max_instantiations=10
                )
                total_comp_instantiations += len(insts)
            pred_reports.append(
                {
                    **p.to_dict(),
                    "composition_verified": bool(comp.get("verified")),
                    "composition_mode": comp.get("mode"),
                    "composition_theorem": comp.get("comp_theorem_name"),
                    "composition_proof_depth": comp.get("proof_depth"),
                    "composition_instantiations": len(insts),
                }
            )

        # Zero-axiom audit & independent Lean CLI verification
        all_decls = db.list_declarations()
        axiom_violations = [d["name"] for d in all_decls if d.get("used_axioms")]
        exp = client.export_lean()
        if not exp.get("ok"):
            raise RuntimeError(f"Failed to export Lean file: {exp}")
        lean_src = exp["source"]
        lean_path = out_dir / "dynamic_ho_exported.lean"
        lean_path.write_text(lean_src, encoding="utf-8")
        cli_ok, cli_out = verify_lean_file_cli(lean_src, DEFAULT_LEAN_BACKEND_DIR.resolve())

    elapsed = round(time.perf_counter() - t0, 2)
    distinct_arities = sorted({p["arity"] for p in pred_reports})
    summary: dict[str, Any] = {
        "foundation": "F1",
        "num_schemas": len(schemas),
        "schema_signatures": [list(s.arity_sig) for s in schemas],
        "concrete_pool": {
            "total": len(mixed_pool),
            "binary_equations": len(all_bin_theorems),
            "unary_homomorphisms": len(all_uhoms),
            "unary_endomorphisms": len(all_uendos),
            "binary_endomorphisms": len(all_bendos),
            "relation_monotone_maps": len(all_monos),
            "two_op_homomorphisms": len(all_two_op),
        },
        "discovered_predicates_count": len(pred_reports),
        "distinct_inferred_arities": distinct_arities,
        "composition_theorems_verified": total_comp_proved,
        "composition_instantiations_1step": total_comp_instantiations,
        "total_lean_declarations": len(all_decls),
        "axiom_violations": axiom_violations,
        "zero_axioms": len(axiom_violations) == 0,
        "lean_cli_verified": cli_ok,
        "lean_cli_output": cli_out,
        "elapsed_seconds": elapsed,
        "predicates": pred_reports,
    }

    (out_dir / "dynamic_ho_summary.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8"
    )

    lines = [
        "# MathGenesis v4.2 — Dynamic-Signature Dependent Telescope Anti-Unification Report",
        "",
        f"- **Foundation**: `F1` (zero classical axioms: `{summary['zero_axioms']}`)",
        f"- **Independent `lean` CLI verification**: `{cli_ok}`",
        f"- **Schemas**: `{len(schemas)}` (`{summary['schema_signatures']}`)",
        f"- **Heterogeneous Concrete Theorem Pool**: `{len(mixed_pool)}` theorems",
        f"  - Binary cross-type equations: `{len(all_bin_theorems)}`",
        f"  - Unary-op homomorphisms: `{len(all_uhoms)}`",
        f"  - Single-type unary endomorphisms: `{len(all_uendos)}`",
        f"  - Single-type binary endomorphisms: `{len(all_bendos)}`",
        f"  - Relation-preserving monotone maps: `{len(all_monos)}`",
        f"  - 2-op structure homomorphisms: `{len(all_two_op)}`",
        f"- **Autonomously Discovered Dynamic Predicates**: `{len(pred_reports)}`",
        f"- **Distinct Inferred Telescope Arities**: `{distinct_arities}`",
        f"- **Verified Generic Composition Theorems**: `{total_comp_proved}`",
        f"- **1-Step Composed Theorem Instantiations**: `{total_comp_instantiations}`",
        f"- **Total Lean Declarations**: `{len(all_decls)}` (elapsed: `{elapsed}s`)",
        "",
        "## Discovered Dynamic Predicates",
        "",
        "| Predicate | Arity | Carriers | Inferred Dependent Telescope | Instances | Comp Verified | Comp Mode | 1-Step Insts |",
        "|---|---:|---:|---|---:|---|---|---:|",
    ]
    for p in pred_reports:
        lines.append(
            f"| `{p['name']}` | {p['arity']} | {p['num_carriers']} | `{p['signature_summary']}` | "
            f"{p['num_instances']} | `{p['composition_verified']}` | `{p['composition_mode']}` | {p['composition_instantiations']} |"
        )
    lines.append("")
    (out_dir / "dynamic_ho_report.md").write_text("\n".join(lines), encoding="utf-8")

    return summary


def main() -> None:
    parser = argparse.ArgumentParser(
        description="MathGenesis v4.2 Dynamic-Signature Dependent Telescope Anti-Unification Runner"
    )
    parser.add_argument("--smoke", action="store_true", help="Run fast 3-schema smoke mode")
    parser.add_argument("--max-schemas", type=int, default=8, help="Maximum number of schemas in full mode")
    parser.add_argument("--out-dir", type=Path, default=Path("runs/v42_dynamic_ho"), help="Output directory")
    args = parser.parse_args()

    max_schemas = 3 if args.smoke else args.max_schemas
    summary = run_experiment(max_schemas=max_schemas, out_dir=args.out_dir)
    print(
        json.dumps(
            {k: v for k, v in summary.items() if k != "predicates"},
            indent=2,
        )
    )
    if not summary["lean_cli_verified"] or not summary["zero_axioms"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
