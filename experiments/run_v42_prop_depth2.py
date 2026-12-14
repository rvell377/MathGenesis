"""MathGenesis v4.2 Experiment:
Depth-1 vs Depth-2 General `Prop` Grammar Ablation & Schema-Agnostic Antisymmetry.

Compares `grammar_depth=1` vs `grammar_depth=2` across infinite inductive schemas
(controlled by `--smoke` or `--max-schemas N`), measuring:
  - Total candidates enumerated
  - Observationally distinct non-trivial survivors
  - Lean-defined & analyzed relations
  - Classifications: partial_order, non_symmetric_preorder, equivalence, etc.
  - New depth-2-only discoveries (`exists_and` relational compositions / joinability,
    `forall_imp` universal-implication specialization preorders)
  - Wall-clock cost per depth & per schema
  - Independent `lean` CLI verification with `used_axioms == []` and `false_accepted == 0`.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from engine.ast_types import arrow, const, define_decl, prove_decl
from engine.infinite_inductive import (
    InfiniteSchema,
    RecursiveOp,
    SymTerm,
    _build_recursor_op_ast,
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.prop_relations import (
    FALSE_NAME,
    discover_general_prop_relations,
)
from engine.relation_engine import ensure_f1_eq_helpers

SMOKE_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 1, 1),
    (0, 0, 1),
    (0, 2),
]

FULL_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 1, 1),
    (0, 1, 1, 1),
    (0, 0, 1),
    (0, 2),
    (0, 1, 2),
    (0, 0, 1, 1),
    (0, 0, 2),
    (0, 0, 0, 1),
    (0, 1, 1, 2),
    (0, 2, 2),
    (0, 0, 1, 2),
]


def _maybe_append_free_monoid_concat(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    op_id: int,
) -> list[RecursiveOp]:
    """For any word-like schema (1 nullary ctor + >=2 unary ctors), ensure the canonical
    free-monoid concatenation op (c0 -> y, c_k -> c_k ih0) is present alongside grammar ops."""
    nullary = [i for i, ar in enumerate(schema.arity_sig) if ar == 0]
    unary = [i for i, ar in enumerate(schema.arity_sig) if ar == 1]
    if len(nullary) != 1 or len(unary) < 2 or len(nullary) + len(unary) != len(schema.arity_sig):
        return ops
    templates: list[SymTerm] = []
    for c_idx, ar in enumerate(schema.arity_sig):
        if ar == 0:
            templates.append(("var", "y"))
        else:
            templates.append(("ctor", c_idx, (("var", "ih0"),)))
    t_tuple = tuple(templates)
    if any(o.arity == 2 and o.branch_templates == t_tuple for o in ops):
        return ops
    op_name = f"MG.Op.{op_id:04d}"
    T = const(schema.name)
    op_ty = arrow(T, arrow(T, T))
    op_val = _build_recursor_op_ast(schema, 2, t_tuple)
    res = client.check_decl(define_decl(op_name, op_ty, op_val), commit=True)
    if res.get("ok") and not res.get("used_axioms"):
        db.record_declaration(
            "def",
            op_name,
            op_ty,
            value_ast=op_val,
            used_axioms=[],
            origin="search",
            dependencies=[(schema.name, "type_uses")],
        )
        return ops + [RecursiveOp(op_name, schema.name, 2, t_tuple, op_val)]
    return ops


def _run_depth_arm(
    *,
    depth: int,
    schemas: list[tuple[int, ...]],
    out_dir: Path,
    max_term_size: int,
    max_relations: int,
) -> dict[str, Any]:
    """Run one complete arm (grammar_depth=1 or grammar_depth=2) in an isolated Lean F1 session."""
    db_path = out_dir / f"v42_prop_depth{depth}.db"
    if db_path.exists():
        db_path.unlink()

    t0 = time.time()
    schema_reports: list[dict[str, Any]] = []
    class_totals: Counter[str] = Counter()
    head_totals: Counter[str] = Counter()

    total_enumerated = 0
    total_survivors = 0
    total_defined = 0
    total_d2_enumerated = 0
    total_d2_survivors = 0
    total_d2_defined = 0
    total_refl = 0
    total_symm = 0
    total_trans = 0
    total_antisymm = 0
    total_not_symm = 0
    d2_highlights: list[dict[str, Any]] = []

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        init_res = client.init("F1", classical_axioms=[])
        assert init_res.get("ok"), f"Kernel init failed: {init_res}"
        db.create_run(
            f"v42_prop_depth{depth}",
            "F1",
            classical_axioms=[],
            seed=0,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)

        false_accepted = 0
        neg_res = client.check_decl(
            prove_decl("MG.NegControl.False", const(FALSE_NAME), const(FALSE_NAME)),
            commit=False,
        )
        if neg_res.get("ok"):
            false_accepted += 1

        for s_idx, arity_sig in enumerate(schemas, start=1):
            t_s = time.time()
            schema = declare_infinite_schema(
                client, db, name=f"MG.Type.{s_idx:04d}", arity_sig=arity_sig
            )
            ops = synthesize_grammar_ops(
                client, db, schema, max_unary=2, max_binary=2, start_op_id=s_idx * 10
            )
            ops = _maybe_append_free_monoid_concat(client, db, schema, ops, op_id=s_idx * 10 + 9)
            thms, _ = discover_infinite_theorems(
                client, db, schema, ops, max_rounds=2, start_thm_id=s_idx * 100
            )
            rels, enum_stats = discover_general_prop_relations(
                client,
                db,
                schema,
                ops,
                thms,
                max_term_size=max_term_size,
                include_not=True,
                include_and=True,
                grammar_depth=depth,
                max_relations=max_relations,
            )

            total_enumerated += enum_stats["total_candidates_enumerated"]
            total_survivors += enum_stats["non_trivial_survivors"]
            total_defined += len(rels)
            total_d2_enumerated += enum_stats.get("depth2_candidates_enumerated", 0)
            total_d2_survivors += enum_stats.get("depth2_survivors", 0)

            s_classes: Counter[str] = Counter()
            s_d2_defined = 0
            for r in rels:
                s_classes[r.classification] += 1
                class_totals[r.classification] += 1
                head_totals[r.kind] += 1
                if r.refl_thm:
                    total_refl += 1
                if r.symm_thm:
                    total_symm += 1
                if r.trans_thm:
                    total_trans += 1
                if r.antisymm_thm:
                    total_antisymm += 1
                if r.not_symm_thm:
                    total_not_symm += 1
                if r.kind in ("exists_and", "forall_imp"):
                    s_d2_defined += 1
                    total_d2_defined += 1
                    if len(d2_highlights) < 20:
                        d2_highlights.append(
                            {
                                "schema": list(arity_sig),
                                "name": r.name,
                                "kind": r.kind,
                                "classification": r.classification,
                                "formula": r.formula,
                                "refl_thm": r.refl_thm,
                                "symm_thm": r.symm_thm,
                                "trans_thm": r.trans_thm,
                                "antisymm_thm": r.antisymm_thm,
                                "not_symm_thm": r.not_symm_thm,
                            }
                        )

            schema_reports.append(
                {
                    "schema_name": schema.name,
                    "arity_sig": list(arity_sig),
                    "num_ops": len(ops),
                    "num_eq_theorems": len(thms),
                    "candidates_enumerated": enum_stats["total_candidates_enumerated"],
                    "non_trivial_survivors": enum_stats["non_trivial_survivors"],
                    "depth2_candidates_enumerated": enum_stats.get("depth2_candidates_enumerated", 0),
                    "depth2_survivors": enum_stats.get("depth2_survivors", 0),
                    "lean_defined_relations": len(rels),
                    "depth2_defined_relations": s_d2_defined,
                    "classifications": dict(s_classes),
                    "elapsed_sec": round(time.time() - t_s, 2),
                }
            )

        all_decls = db.list_declarations()
        axioms_used = sorted({ax for d in all_decls for ax in d.get("used_axioms", [])})
        exp = client.export_lean()
        assert exp.get("ok"), f"Export failed: {exp}"
        lean_src = exp["source"]
        lean_path = out_dir / f"v42_prop_depth{depth}.lean"
        lean_path.write_text(lean_src, encoding="utf-8")
        cli_ok, cli_out = verify_lean_file_cli(lean_src, DEFAULT_LEAN_BACKEND_DIR.resolve())

    elapsed = round(time.time() - t0, 2)
    return {
        "grammar_depth": depth,
        "elapsed_sec": elapsed,
        "total_candidates_enumerated": total_enumerated,
        "total_non_trivial_survivors": total_survivors,
        "total_lean_defined_relations": total_defined,
        "depth2_candidates_enumerated": total_d2_enumerated,
        "depth2_survivors": total_d2_survivors,
        "depth2_lean_defined": total_d2_defined,
        "classifications": dict(class_totals),
        "defined_by_head": dict(head_totals),
        "proved_property_theorems": {
            "reflexivity": total_refl,
            "symmetry": total_symm,
            "transitivity": total_trans,
            "antisymmetry": total_antisymm,
            "explicit_not_symm_refutations": total_not_symm,
        },
        "total_db_declarations": len(all_decls),
        "used_axioms": axioms_used,
        "false_accepted": false_accepted,
        "lean_cli_verified": cli_ok,
        "lean_cli_output": cli_out if not cli_ok else "OK (exit 0)",
        "lean_file": str(lean_path),
        "depth2_highlights": d2_highlights,
        "schema_reports": schema_reports,
    }


def run_v42_prop_depth2(
    *,
    out_dir: Path = Path("runs/v42_prop_depth2"),
    smoke: bool = False,
    max_schemas: int = 12,
    max_term_size: int = 4,
    max_relations: int | None = None,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    if smoke:
        schemas = SMOKE_SCHEMAS[:max_schemas]
        rel_cap = max_relations if max_relations is not None else 24
    else:
        schemas = FULL_SCHEMAS[:max_schemas]
        rel_cap = max_relations if max_relations is not None else 36

    t0 = time.time()
    arm_d1 = _run_depth_arm(
        depth=1, schemas=schemas, out_dir=out_dir, max_term_size=max_term_size, max_relations=rel_cap
    )
    arm_d2 = _run_depth_arm(
        depth=2, schemas=schemas, out_dir=out_dir, max_term_size=max_term_size, max_relations=rel_cap
    )
    total_elapsed = round(time.time() - t0, 2)

    delta = {
        "candidates_enumerated_delta": arm_d2["total_candidates_enumerated"] - arm_d1["total_candidates_enumerated"],
        "non_trivial_survivors_delta": arm_d2["total_non_trivial_survivors"] - arm_d1["total_non_trivial_survivors"],
        "lean_defined_delta": arm_d2["total_lean_defined_relations"] - arm_d1["total_lean_defined_relations"],
        "new_depth2_only_survivors": arm_d2["depth2_survivors"],
        "new_depth2_only_lean_defined": arm_d2["depth2_lean_defined"],
        "wall_clock_overhead_sec": round(arm_d2["elapsed_sec"] - arm_d1["elapsed_sec"], 2),
    }

    summary: dict[str, Any] = {
        "experiment": "v42_prop_depth2",
        "mode": "smoke" if smoke else "full",
        "foundation": "F1",
        "schemas": [list(s) for s in schemas],
        "max_relations_per_schema": rel_cap,
        "total_elapsed_sec": total_elapsed,
        "depth1": arm_d1,
        "depth2": arm_d2,
        "ablation_delta": delta,
        "all_lean_cli_verified": bool(arm_d1["lean_cli_verified"] and arm_d2["lean_cli_verified"]),
        "used_axioms": sorted(set(arm_d1["used_axioms"]) | set(arm_d2["used_axioms"])),
        "false_accepted": arm_d1["false_accepted"] + arm_d2["false_accepted"],
    }

    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Write concise markdown report
    lines = [
        "# MathGenesis v4.2 — Depth-1 vs Depth-2 General `Prop` Grammar Ablation",
        "",
        f"- **Mode**: `{'smoke' if smoke else 'full'}` ({len(schemas)} schemas: `{[list(s) for s in schemas]}`)",
        f"- **Independent Lean 4.24.0 CLI Verification**: "
        f"Depth-1 `{'PASS' if arm_d1['lean_cli_verified'] else 'FAIL'}` | "
        f"Depth-2 `{'PASS' if arm_d2['lean_cli_verified'] else 'FAIL'}` "
        f"(`used_axioms = {summary['used_axioms']}`, `false_accepted = {summary['false_accepted']}`)",
        f"- **Total Wall-Clock**: `{total_elapsed}s` (Depth-1 `{arm_d1['elapsed_sec']}s`, Depth-2 `{arm_d2['elapsed_sec']}s`)",
        "",
        "## Depth-1 vs Depth-2 Comparison",
        "",
        "| Metric | Depth-1 | Depth-2 | Delta |",
        "|---|---:|---:|---:|",
        f"| Candidates enumerated | {arm_d1['total_candidates_enumerated']} | {arm_d2['total_candidates_enumerated']} | +{delta['candidates_enumerated_delta']} |",
        f"| Observationally distinct survivors | {arm_d1['total_non_trivial_survivors']} | {arm_d2['total_non_trivial_survivors']} | +{delta['non_trivial_survivors_delta']} |",
        f"| Lean-defined relations | {arm_d1['total_lean_defined_relations']} | {arm_d2['total_lean_defined_relations']} | {delta['lean_defined_delta']:+d} |",
        f"| New depth-2-only survivors | 0 | {arm_d2['depth2_survivors']} | +{arm_d2['depth2_survivors']} |",
        f"| New depth-2-only Lean-defined | 0 | {arm_d2['depth2_lean_defined']} | +{arm_d2['depth2_lean_defined']} |",
        f"| Partial orders (`antisymm`) | {arm_d1['classifications'].get('partial_order', 0)} | {arm_d2['classifications'].get('partial_order', 0)} | {arm_d2['classifications'].get('partial_order', 0) - arm_d1['classifications'].get('partial_order', 0):+d} |",
        f"| Non-symmetric preorders (`NotSymm`) | {arm_d1['classifications'].get('non_symmetric_preorder', 0)} | {arm_d2['classifications'].get('non_symmetric_preorder', 0)} | {arm_d2['classifications'].get('non_symmetric_preorder', 0) - arm_d1['classifications'].get('non_symmetric_preorder', 0):+d} |",
        f"| Equivalences | {arm_d1['classifications'].get('equivalence', 0)} | {arm_d2['classifications'].get('equivalence', 0)} | {arm_d2['classifications'].get('equivalence', 0) - arm_d1['classifications'].get('equivalence', 0):+d} |",
        f"| Wall-clock (s) | {arm_d1['elapsed_sec']} | {arm_d2['elapsed_sec']} | {delta['wall_clock_overhead_sec']:+.2f} |",
        "",
        "## Sample Depth-2-Only Discoveries",
        "",
    ]
    for h in arm_d2["depth2_highlights"][:12]:
        lines.append(
            f"- `{h['schema']}` `{h['name']}` (`{h['kind']}`, **{h['classification']}**): `{h['formula']}`"
        )
    (out_dir / "report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="MathGenesis v4.2 Depth-1 vs Depth-2 Prop Grammar Ablation")
    parser.add_argument("--smoke", action="store_true", help="Run fast smoke test (4 schemas)")
    parser.add_argument("--max-schemas", type=int, default=12, help="Max schemas to evaluate (default: 12)")
    parser.add_argument("--max-relations", type=int, default=None, help="Max relations per schema to Lean-verify")
    parser.add_argument("--out-dir", type=Path, default=Path("runs/v42_prop_depth2"), help="Output directory")
    args = parser.parse_args()

    summary = run_v42_prop_depth2(
        out_dir=args.out_dir,
        smoke=args.smoke,
        max_schemas=args.max_schemas,
        max_relations=args.max_relations,
    )
    print(
        f"[v42_prop_depth2] mode={summary['mode']} schemas={len(summary['schemas'])} "
        f"d1_surv={summary['depth1']['total_non_trivial_survivors']} "
        f"d2_surv={summary['depth2']['total_non_trivial_survivors']} "
        f"d2_new_def={summary['depth2']['depth2_lean_defined']} "
        f"po_d1={summary['depth1']['classifications'].get('partial_order', 0)} "
        f"po_d2={summary['depth2']['classifications'].get('partial_order', 0)} "
        f"cli_ok={summary['all_lean_cli_verified']} axioms={summary['used_axioms']} "
        f"elapsed={summary['total_elapsed_sec']}s"
    )


if __name__ == "__main__":
    main()
