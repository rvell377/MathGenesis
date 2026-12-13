"""Reality-C Experiment Runner: Strict Infinite Inductive Discovery,
R0/R1/R2 Ablation, and Cross-Structure Transfer to Unseen Infinite Types.

Runs on Foundation-1 (ZERO Nat, ZERO axioms, ZERO law templates):
  - R0: Direct definitional equality only (no structural induction, no lemma reuse)
  - R1: Generic structural induction (T.rec.{0}), single round, no lemma reuse
  - R2: Generic structural induction + multi-round lemma reuse + cross-type
        abstract bundling (TheoryBundler) + abstract internal theorems + 1-step
        transfer to a completely UNSEEN infinite inductive schema (e.g. (0, 1, 2)).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.abstract_prover import AbstractTheoryProver, _instantiate_target_prop
from engine.ast_types import app, apps, const, define_decl, prove_decl
from engine.infinite_inductive import (
    InductionVarGuide,
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    declare_infinite_schema,
    discover_cross_type_homomorphisms,
    discover_existential_theorems,
    discover_infinite_theorems,
    discover_multi_op_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.theory_bundler import (
    BundledTheory,
    TheoryBundler,
    _lift_concrete_law,
    alpha_canonical_json,
)


DEFAULT_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 2),
    (0, 1, 1),
]

DEFAULT_UNSEEN_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1, 2),
]


def _transfer_theories_to_unseen_schema(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    thms: list[ProvedEquation],
    bundles: list[BundledTheory],
    theory_reports: list[dict[str, Any]],
    *,
    start_uinst_id: int = 1,
    start_uxfer_id: int = 1,
) -> dict[str, Any]:
    """Instantiate 1-op or 2-op exploration-phase abstract theories on an UNSEEN infinite type
    and transfer their abstract internal theorems in 1 step, verified by Lean."""
    from itertools import permutations as _perms

    unseen_instances: list[dict[str, Any]] = []
    unseen_transfers: list[dict[str, Any]] = []
    uinst_counter = start_uinst_id
    uxfer_counter = start_uxfer_id

    # Pre-index theorems by the set of op names referenced in goal_ast
    thm_ops: list[tuple[ProvedEquation, set[str]]] = [
        (t, {op.name for op in ops if op.name in str(t.goal_ast)}) for t in thms
    ]

    for theory, rep in zip(bundles, theory_reports):
        k = len(theory.field_kinds)
        if k not in (1, 2):
            continue
        req_arities: list[int] = []
        valid_kinds = True
        for fk in theory.field_kinds:
            if fk == "u1":
                req_arities.append(1)
            elif fk == "b2":
                req_arities.append(2)
            else:
                valid_kinds = False
                break
        if not valid_kinds:
            continue
        target_law_sigs = [alpha_canonical_json(la) for la in theory.law_asts]

        cand_tuples: list[tuple[RecursiveOp, ...]] = []
        if k == 1:
            cand_tuples = [(op,) for op in ops if op.arity == req_arities[0]]
        else:
            for o1, o2 in _perms(ops, 2):
                if o1.arity == req_arities[0] and o2.arity == req_arities[1]:
                    cand_tuples.append((o1, o2))

        for op_tuple in cand_tuples:
            op_names = tuple(o.name for o in op_tuple)
            op_set = set(op_names)
            sig_to_thm: dict[str, str] = {}
            for t, t_ops in thm_ops:
                if not t_ops or not t_ops <= op_set:
                    continue
                lifted = _lift_concrete_law(t.goal_ast, schema.name, op_names)
                sig = alpha_canonical_json(lifted)
                if sig not in sig_to_thm:
                    sig_to_thm[sig] = t.name

            if not all(ls in sig_to_thm for ls in target_law_sigs):
                continue

            proof_args = [const(sig_to_thm[ls]) for ls in target_law_sigs]
            uinst_name = f"MG.UInst.{uinst_counter:04d}"
            uinst_val = apps(
                const(theory.ctor_name),
                const(schema.name),
                *(const(on) for on in op_names),
                *proof_args,
            )
            res = client.check_decl(define_decl(uinst_name, const(theory.name), uinst_val), commit=True)
            if not res.get("ok") or res.get("used_axioms"):
                continue
            db.record_declaration(
                "def",
                uinst_name,
                const(theory.name),
                value_ast=uinst_val,
                used_axioms=[],
                origin="abstraction",
            )
            uinst_counter += 1
            unseen_instances.append({
                "instance": uinst_name,
                "theory": theory.name,
                "field_kinds": list(theory.field_kinds),
                "unseen_type": schema.name,
                "arity_sig": list(schema.arity_sig),
                "ops": list(op_names),
            })

            for athm in rep.get("abstract_theorems", []):
                t_prop = athm.get("target_prop")
                if t_prop is None:
                    continue
                concrete_prop = _instantiate_target_prop(t_prop, theory, schema.name, list(op_names))
                uxfer_name = f"MG.UXfer.{uxfer_counter:04d}"
                uxfer_val = app(const(athm["name"]), const(uinst_name))
                xres = client.check_decl(prove_decl(uxfer_name, concrete_prop, uxfer_val), commit=True)
                if not xres.get("ok") or xres.get("used_axioms"):
                    continue
                db.record_declaration(
                    "theorem",
                    uxfer_name,
                    concrete_prop,
                    value_ast=uxfer_val,
                    used_axioms=[],
                    origin="abstraction",
                )
                uxfer_counter += 1
                unseen_transfers.append({
                    "name": uxfer_name,
                    "from_abstract": athm["name"],
                    "theory": theory.name,
                    "instance": uinst_name,
                    "unseen_type": schema.name,
                    "ops": list(op_names),
                })

    return {
        "unseen_instances": unseen_instances,
        "unseen_transfers": unseen_transfers,
        "next_uinst_id": uinst_counter,
        "next_uxfer_id": uxfer_counter,
    }


def run_reality_c_infinite(
    *,
    schemas_sigs: list[tuple[int, ...]] | None = None,
    unseen_schemas_sigs: list[tuple[int, ...]] | None = None,
    max_unary_per_type: int = 4,
    max_binary_per_type: int = 4,
    max_bundles: int = 4,
    max_internal_theorems: int = 4,
    allow_induction: bool = True,
    allow_lemma_reuse: bool = True,
    allow_auto_lemmas: bool = True,
    allow_generalization: bool = True,
    do_abstraction: bool = True,
    use_var_guide: bool = False,
    guide_seed: int = 42,
    out_dir: Path = ROOT / "runs" / "reality_c_infinite_v1",
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    sigs = list(DEFAULT_SCHEMAS if schemas_sigs is None else schemas_sigs)
    unseen_sigs = list(DEFAULT_UNSEEN_SCHEMAS if unseen_schemas_sigs is None else unseen_schemas_sigs)
    t0 = time.perf_counter()

    schemas: list[InfiniteSchema] = []
    all_ops: list[RecursiveOp] = []
    all_theorems: list[ProvedEquation] = []
    all_multi_op_theorems: list[ProvedEquation] = []
    all_existentials: list[dict[str, Any]] = []
    all_homomorphisms: list[dict[str, Any]] = []
    ops_by_schema: list[list[RecursiveOp]] = []
    thms_by_schema: list[list[ProvedEquation]] = []
    per_schema_stats: list[dict[str, Any]] = []
    theory_reports: list[dict[str, Any]] = []
    unseen_transfer_summary: dict[str, Any] = {"unseen_instances": [], "unseen_transfers": []}

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as raw_client:
        lean_calls = [0]
        _orig_check = raw_client.check_decl

        def _counted_check(*args: Any, **kwargs: Any) -> Any:
            lean_calls[0] += 1
            return _orig_check(*args, **kwargs)

        raw_client.check_decl = _counted_check  # type: ignore[method-assign]
        client = raw_client
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("reality_c_infinite", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)
        db._conn.execute("UPDATE declarations SET origin = 'foundation' WHERE name LIKE 'MG.H.%' OR name LIKE 'MG.Helper.%'")
        db._conn.commit()

        next_op_id = 1
        next_thm_id = 1
        next_mop_id = 1
        next_ex_id = 1
        var_guide = InductionVarGuide(seed=guide_seed) if use_var_guide else None
        effort_counter = [0]
        for idx, sig in enumerate(sigs, start=1):
            t_name = f"MG.Type.{idx:04d}"
            schema = declare_infinite_schema(client, db, name=t_name, arity_sig=sig)
            schemas.append(schema)

            ops = synthesize_grammar_ops(
                client,
                db,
                schema,
                max_unary=max_unary_per_type,
                max_binary=max_binary_per_type,
                start_op_id=next_op_id,
            )
            next_op_id += len(ops)
            all_ops.extend(ops)
            ops_by_schema.append(ops)

            thms, num_props = discover_infinite_theorems(
                client,
                db,
                schema,
                ops,
                max_rounds=3,
                start_thm_id=next_thm_id,
                allow_induction=allow_induction,
                allow_lemma_reuse=allow_lemma_reuse,
                allow_auto_lemmas=allow_auto_lemmas,
                allow_generalization=allow_generalization,
                var_guide=var_guide,
                train_guide=(var_guide is not None and idx <= max(2, len(sigs) // 2)),
                effort_counter=effort_counter,
            )
            if var_guide is not None and idx <= max(2, len(sigs) // 2):
                var_guide.train_step()
            next_thm_id += len(thms)
            all_theorems.extend(thms)
            thms_by_schema.append(thms)

            mop_thms: list[ProvedEquation] = []
            if allow_induction and do_abstraction:
                mop_thms, _ = discover_multi_op_theorems(
                    client, db, schema, ops, thms, start_thm_id=next_mop_id
                )
                next_mop_id += len(mop_thms)
                all_multi_op_theorems.extend(mop_thms)

            ex_thms: list[dict[str, Any]] = []
            if do_abstraction:
                ex_thms = discover_existential_theorems(
                    client, db, schema, thms, start_ex_id=next_ex_id
                )
                next_ex_id += len(ex_thms)
                all_existentials.extend(ex_thms)

            per_schema_stats.append({
                "type_name": t_name,
                "arity_sig": list(sig),
                "num_ops": len(ops),
                "num_proposals": num_props,
                "num_proved_theorems": len(thms),
                "num_auto_lemmas": sum(1 for t in thms if t.method == "auto_subgoal_lemma"),
                "num_multi_op_theorems": len(mop_thms),
                "num_existential_theorems": len(ex_thms),
                "methods": {
                    m: sum(1 for t in thms if t.method == m)
                    for m in sorted({t.method for t in thms})
                },
            })

        # Cross-type structure-preserving maps / homomorphisms (e.g. Tree/BitStr -> Chain)
        if allow_induction and do_abstraction and len(schemas) >= 2:
            map_id = 1
            hom_id = 1
            dst_sc, dst_ops, dst_thms = schemas[0], ops_by_schema[0], thms_by_schema[0]
            for src_sc, src_ops in zip(schemas[1:], ops_by_schema[1:]):
                cmaps, homs = discover_cross_type_homomorphisms(
                    client, db, src_sc, src_ops, dst_sc, dst_ops, dst_thms,
                    max_maps=4, start_map_id=map_id, start_hom_id=hom_id,
                )
                map_id += len(cmaps)
                hom_id += len(homs)
                all_homomorphisms.extend(homs)

        # Cross-structure abstraction across distinct exploration infinite types (1-op & 2-op composite!)
        bundles: list[BundledTheory] = []
        if do_abstraction:
            bundler = TheoryBundler(structural_only=True, drop_unused_var_laws=True, include_multi_op=True)
            bundles = bundler.discover_bundles(client, db, max_bundles=max_bundles)
            prover = AbstractTheoryProver()
            for theory in bundles:
                theory_reports.append(
                    prover.explore_theory(client, db, theory, max_theorems=max_internal_theorems)
                )

            # Evaluate 1-step transfer to completely UNSEEN infinite inductive schemas!
            next_uinst_id = 1
            next_uxfer_id = 1
            for u_idx, u_sig in enumerate(unseen_sigs, start=len(sigs) + 1):
                u_name = f"MG.UType.{u_idx:04d}"
                u_schema = declare_infinite_schema(client, db, name=u_name, arity_sig=u_sig)
                u_ops = synthesize_grammar_ops(
                    client,
                    db,
                    u_schema,
                    max_unary=max_unary_per_type,
                    max_binary=max_binary_per_type,
                    start_op_id=next_op_id,
                )
                next_op_id += len(u_ops)
                u_thms, _ = discover_infinite_theorems(
                    client,
                    db,
                    u_schema,
                    u_ops,
                    max_rounds=2,
                    start_thm_id=next_thm_id,
                    allow_induction=allow_induction,
                    allow_lemma_reuse=allow_lemma_reuse,
                )
                next_thm_id += len(u_thms)
                u_mops, _ = discover_multi_op_theorems(
                    client, db, u_schema, u_ops, u_thms, start_thm_id=next_mop_id
                )
                next_mop_id += len(u_mops)
                tr = _transfer_theories_to_unseen_schema(
                    client, db, u_schema, u_ops, u_thms + u_mops, bundles, theory_reports,
                    start_uinst_id=next_uinst_id, start_uxfer_id=next_uxfer_id,
                )
                next_uinst_id = tr["next_uinst_id"]
                next_uxfer_id = tr["next_uxfer_id"]
                unseen_transfer_summary["unseen_instances"].extend(tr["unseen_instances"])
                unseen_transfer_summary["unseen_transfers"].extend(tr["unseen_transfers"])

        all_decls = db.list_declarations()
        any_axioms = any(d["used_axioms"] for d in all_decls)
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_src = exp["source"]
        (out_dir / "exported.lean").write_text(lean_src, encoding="utf-8")

    cli_ok, cli_out = verify_lean_file_cli(lean_src, lean_backend_dir.resolve()) if verify_cli else (None, "not_run")
    elapsed = round(time.perf_counter() - t0, 3)
    total_proposals = sum(s["num_proposals"] for s in per_schema_stats)
    num_ind_thms = sum(
        cnt for s in per_schema_stats for m, cnt in s["methods"].items() if m.startswith("structural_induction")
    )

    num_auto_lemmas = sum(1 for t in all_theorems if t.method == "auto_subgoal_lemma")
    num_proved_proposals = len(all_theorems) - num_auto_lemmas
    summary = {
        "foundation": "F1",
        "elapsed_sec": elapsed,
        "allow_induction": allow_induction,
        "allow_lemma_reuse": allow_lemma_reuse,
        "allow_auto_lemmas": allow_auto_lemmas,
        "allow_generalization": allow_generalization,
        "do_abstraction": do_abstraction,
        "num_infinite_types": len(schemas),
        "num_recursive_ops": len(all_ops),
        "num_proposals": total_proposals,
        "num_proved_proposals": num_proved_proposals,
        "num_infinite_theorems": len(all_theorems),
        "num_auto_lemmas": num_auto_lemmas,
        "num_multi_op_theorems": len(all_multi_op_theorems),
        "num_existential_theorems": len(all_existentials),
        "num_homomorphisms": len(all_homomorphisms),
        "num_structural_induction_theorems": num_ind_thms,
        "induction_var_attempts": effort_counter[0],
        "lean_kernel_calls": lean_calls[0],
        "num_cross_type_bundles": len(theory_reports),
        "num_multi_op_bundles": sum(1 for b in bundles if len(b.field_kinds) >= 2),
        "num_abstract_theorems": sum(len(r["abstract_theorems"]) for r in theory_reports),
        "num_transferred_theorems": sum(len(r["transferred_theorems"]) for r in theory_reports),
        "num_unseen_infinite_instances": len(unseen_transfer_summary["unseen_instances"]),
        "num_unseen_infinite_transfers": len(unseen_transfer_summary["unseen_transfers"]),
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
        "per_schema": per_schema_stats,
        "theories": [
            {
                "theory_name": r["theory_name"],
                "field_kinds": list(b.field_kinds),
                "num_instances": r["num_instances"],
                "num_abstract_theorems": len(r["abstract_theorems"]),
                "num_transferred_theorems": len(r["transferred_theorems"]),
            }
            for b, r in zip(bundles, theory_reports)
        ],
        "unseen_transfer": unseen_transfer_summary,
    }

    (out_dir / "reality_c_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    lines = [
        "# MathGenesis Reality-C Report (Strict Infinite Inductive Discovery)",
        "",
        f"- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates) | **Elapsed**: `{elapsed}s`",
        f"- **Infinite Types**: `{summary['num_infinite_types']}` | **Recursive Ops**: `{summary['num_recursive_ops']}` | **Infinite Theorems**: `{summary['num_infinite_theorems']}` (induction: `{num_ind_thms}`)",
        f"- **Cross-Type Bundles**: `{summary['num_cross_type_bundles']}` | **Abstract Internal Thms**: `{summary['num_abstract_theorems']}` | **Transfers**: `{summary['num_transferred_theorems']}`",
        f"- **Unseen Infinite Type `(0,1,2)`**: Instances=`{summary['num_unseen_infinite_instances']}`, 1-Step Transfers=`{summary['num_unseen_infinite_transfers']}`",
        f"- **Independent Lean CLI**: `{'PASS' if cli_ok else ('NOT_RUN' if cli_ok is None else 'FAIL')}`",
        "",
        "## Per-Schema Discovery",
        "",
        "| Type | Arity Sig | Ops | Proposals | Proved Infinite Thms | Methods |",
        "|---|---|---:|---:|---:|---|",
    ]
    for st in per_schema_stats:
        lines.append(
            f"| `{st['type_name']}` | `{st['arity_sig']}` | {st['num_ops']} | {st['num_proposals']} | {st['num_proved_theorems']} | `{st['methods']}` |"
        )
    (out_dir / "reality_c_report.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


def run_reality_c_ablation(
    *,
    out_dir: Path = ROOT / "runs" / "reality_c_ablation_v1",
    verify_cli: bool = True,
) -> dict[str, Any]:
    """Compare R0 (no induction) vs R1 (induction, no reuse) vs R2 (induction + reuse + abstraction + unseen transfer)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    configs = {
        "R0_no_induction": dict(allow_induction=False, allow_lemma_reuse=False, allow_auto_lemmas=False, do_abstraction=False),
        "R1_induction_only": dict(allow_induction=True, allow_lemma_reuse=False, allow_auto_lemmas=False, do_abstraction=False),
        "R2_full_abstraction": dict(allow_induction=True, allow_lemma_reuse=True, allow_auto_lemmas=True, do_abstraction=True),
    }
    results: dict[str, Any] = {}
    for cond, kw in configs.items():
        results[cond] = run_reality_c_infinite(
            out_dir=out_dir / cond,
            verify_cli=verify_cli,
            **kw,
        )

    lines = [
        "# MathGenesis Reality-C Ablation Report (`R0` vs `R1` vs `R2`)",
        "",
        "- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates)",
        "- **Exploration Infinite Schemas**: `(0,1)`, `(0,2)`, `(0,1,1)` | **Unseen Infinite Schema**: `(0,1,2)`",
        "",
        "| Condition | Proposals | Proved Infinite Thms | Auto Lemmas | Existential Thms | Cross-Type Bundles | Abstract Thms | Known Transfers | Unseen Inf Inst | Unseen Inf Transfers | Elapsed(s) | CLI |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for cond, r in results.items():
        lines.append(
            f"| `{cond}` | {r['num_proposals']} | **{r['num_infinite_theorems']}** | {r['num_auto_lemmas']} | {r['num_existential_theorems']} | "
            f"{r['num_cross_type_bundles']} | {r['num_abstract_theorems']} | {r['num_transferred_theorems']} | "
            f"{r['num_unseen_infinite_instances']} | **{r['num_unseen_infinite_transfers']}** | {r['elapsed_sec']} | "
            f"{'PASS' if r['cli_verified'] else 'FAIL'} |"
        )
    (out_dir / "reality_c_ablation_report.md").write_text("\n".join(lines), encoding="utf-8")
    (out_dir / "reality_c_ablation_summary.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    return results


def main() -> None:
    p = argparse.ArgumentParser(description="Run Reality-C strict infinite inductive discovery or ablation.")
    p.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "reality_c_ablation_v1")
    p.add_argument("--ablation", action="store_true", help="Run R0 vs R1 vs R2 ablation.")
    args = p.parse_args()
    if args.ablation:
        res = run_reality_c_ablation(out_dir=args.out_dir, verify_cli=True)
    else:
        res = run_reality_c_infinite(out_dir=args.out_dir, verify_cli=True)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
