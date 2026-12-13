"""Audit v3.2 Null Hypothesis 2: Grammar / Enumeration-Order Bias Sensitivity.

Tests how permuting the candidate enumeration order of synthesized unary and binary
recursive operations on Reality-C schemas [(0,1), (0,2), (0,1,1), (0,1,2)] affects:
  - discovered operations, proved proposals, auto-lemmas, and 1-op bundles
  - 3-state reference-variety entailment audit (`audit_db_non_reducibility`)
  - exact varieties entailed (e.g., Semilattice, CommSemigroup, Semigroup, UnaryIdempotent)
  - zero-axiom & independent Lean 4 CLI verification.

Orders compared:
  1. default_order  : canonical grammar enumeration order (as in synthesize_grammar_ops)
  2. reversed_order : reversed candidate list before selecting up to max_unary/max_binary
  3. shuffled_seed1 : random.Random(101).shuffle on candidate list
  4. shuffled_seed2 : random.Random(202).shuffle on candidate list

Outputs:
  - runs/audit_v32_grammar_sensitivity/summary.json
  - runs/audit_v32_grammar_sensitivity/report.md
"""
from __future__ import annotations

from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.abstract_prover import AbstractTheoryProver
from engine.ast_types import arrow, const, define_decl
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    SymTerm,
    _build_recursor_op_ast,
    _enumerate_branch_terms,
    _sym_reduce,
    declare_infinite_schema,
    discover_infinite_theorems,
    enumerate_closed_samples,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.theory_bundler import TheoryBundler
from evaluator.novelty_pareto import audit_db_non_reducibility

SCHEMAS_SIGS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 2),
    (0, 1, 1),
    (0, 1, 2),
]

ORDERS: list[str] = [
    "default_order",
    "reversed_order",
    "shuffled_seed1",
    "shuffled_seed2",
]


def _order_candidates(cands: list[tuple[SymTerm, ...]], order_mode: str) -> list[tuple[SymTerm, ...]]:
    out = list(cands)
    if order_mode == "default_order":
        return out
    if order_mode == "reversed_order":
        out.reverse()
        return out
    if order_mode == "shuffled_seed1":
        random.Random(101).shuffle(out)
        return out
    if order_mode == "shuffled_seed2":
        random.Random(202).shuffle(out)
        return out
    raise ValueError(f"Unknown order_mode: {order_mode}")


def synthesize_grammar_ops_ordered(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    *,
    order_mode: str,
    max_unary: int = 4,
    max_binary: int = 4,
    start_op_id: int = 1,
) -> list[RecursiveOp]:
    """Local copy of synthesize_grammar_ops candidate loop with configurable candidate ordering."""
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    T = const(schema.name)
    discovered: list[RecursiveOp] = []
    seen_unary_sigs: set[tuple[SymTerm, ...]] = {tuple(samples)}  # exclude identity
    seen_binary_sigs: set[tuple[SymTerm, ...]] = {
        tuple(x for x in samples for _ in samples),  # exclude proj1
        tuple(y for _ in samples for y in samples),  # exclude proj2
    }
    next_id = start_op_id

    # --- 1. Unary recursive ops: T -> T ---
    unary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = _enumerate_branch_terms(schema, [], max_size=2)
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            rec_opts = [t for t in opts if any(f"ih{i}" in str(t) for i in range(c_ar))]
            opts = rec_opts[:12]
        unary_branch_opts.append(opts[:8])

    unary_combos = _order_candidates(list(product(*unary_branch_opts)), order_mode)
    u_count = 0
    for combo in unary_combos:
        if u_count >= max_unary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 1, combo, const(tmp_name))
        sig = tuple(_sym_reduce(("op", tmp_name, (s,)), {tmp_name: tmp_op}) for s in samples)
        if len(set(sig)) <= 1 or sig in seen_unary_sigs:
            continue
        val_ast = _build_recursor_op_ast(schema, 1, combo)
        ty = arrow(T, T)
        res = client.check_decl(define_decl(tmp_name, ty, val_ast), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            continue
        db.record_declaration("def", tmp_name, ty, value_ast=val_ast, used_axioms=[], origin="search")
        seen_unary_sigs.add(sig)
        discovered.append(RecursiveOp(tmp_name, schema.name, 1, combo, val_ast))
        next_id += 1
        u_count += 1

    # --- 2. Binary recursive ops: T -> T -> T ---
    binary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = [("var", "y")] + _enumerate_branch_terms(schema, [], max_size=1)
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + ["y"] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            opts = [t for t in opts if any(f"ih{i}" in str(t) for i in range(c_ar))][:16]
        binary_branch_opts.append(opts[:10])

    binary_combos = _order_candidates(list(product(*binary_branch_opts)), order_mode)
    b_count = 0
    for combo in binary_combos:
        if b_count >= max_binary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 2, combo, const(tmp_name))
        sig = tuple(_sym_reduce(("op", tmp_name, (x, y)), {tmp_name: tmp_op}) for x in samples for y in samples)
        dep_x = any(
            sig[i * len(samples) + j] != sig[0 * len(samples) + j]
            for i in range(1, len(samples))
            for j in range(len(samples))
        )
        dep_y = any(
            sig[i * len(samples) + j] != sig[i * len(samples) + 0]
            for i in range(len(samples))
            for j in range(1, len(samples))
        )
        if not (dep_x and dep_y) or sig in seen_binary_sigs:
            continue
        val_ast = _build_recursor_op_ast(schema, 2, combo)
        ty = arrow(T, arrow(T, T))
        res = client.check_decl(define_decl(tmp_name, ty, val_ast), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            continue
        db.record_declaration("def", tmp_name, ty, value_ast=val_ast, used_axioms=[], origin="search")
        seen_binary_sigs.add(sig)
        discovered.append(RecursiveOp(tmp_name, schema.name, 2, combo, val_ast))
        next_id += 1
        b_count += 1

    return discovered


def run_one_order(
    order_mode: str,
    out_dir: Path,
    *,
    max_unary: int = 4,
    max_binary: int = 4,
    max_bundles: int = 6,
    max_internal_theorems: int = 4,
    verify_cli: bool = True,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    t0 = time.perf_counter()
    all_ops: list[RecursiveOp] = []
    all_theorems: list[ProvedEquation] = []
    total_proposals = 0
    theory_reports: list[dict[str, Any]] = []

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(
            f"grammar_sensitivity_{order_mode}",
            "F1",
            classical_axioms=[],
            seed=0,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)
        db._conn.execute("UPDATE declarations SET origin = 'foundation' WHERE name LIKE 'MG.H.%' OR name LIKE 'MG.Helper.%'")
        db._conn.commit()

        next_op_id = 1
        next_thm_id = 1
        for idx, sig in enumerate(SCHEMAS_SIGS, start=1):
            t_name = f"MG.Type.{idx:04d}"
            schema = declare_infinite_schema(client, db, name=t_name, arity_sig=sig)
            ops = synthesize_grammar_ops_ordered(
                client,
                db,
                schema,
                order_mode=order_mode,
                max_unary=max_unary,
                max_binary=max_binary,
                start_op_id=next_op_id,
            )
            next_op_id += len(ops)
            all_ops.extend(ops)

            thms, num_props = discover_infinite_theorems(
                client,
                db,
                schema,
                ops,
                max_rounds=3,
                start_thm_id=next_thm_id,
                allow_induction=True,
                allow_lemma_reuse=True,
                allow_auto_lemmas=True,
                allow_generalization=True,
            )
            next_thm_id += len(thms)
            total_proposals += num_props
            all_theorems.extend(thms)

        # 1-op bundling so every bundle is directly auditable by audit_db_non_reducibility
        bundler = TheoryBundler(structural_only=True, drop_unused_var_laws=True, include_multi_op=False)
        bundles = bundler.discover_bundles(client, db, max_bundles=max_bundles)
        prover = AbstractTheoryProver()
        for theory in bundles:
            theory_reports.append(
                prover.explore_theory(client, db, theory, max_theorems=max_internal_theorems)
            )

        all_decls = db.list_declarations()
        any_axioms = any(d["used_axioms"] for d in all_decls)
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_src = exp["source"]
        (out_dir / "exported.lean").write_text(lean_src, encoding="utf-8")

    cli_ok, cli_out = (
        verify_lean_file_cli(lean_src, DEFAULT_LEAN_BACKEND_DIR.resolve())
        if verify_cli
        else (None, "not_run")
    )
    elapsed = round(time.perf_counter() - t0, 3)

    # 3-state entailment audit
    audit_recs = audit_db_non_reducibility(db_path)
    provably_entailed = [r for r in audit_recs if r["entailment_status"] == "provably_entailed"]
    not_entailed = [r for r in audit_recs if r["entailment_status"] == "not_entailed_by_tested_reference_varieties"]
    undetermined = [r for r in audit_recs if r["entailment_status"] == "undetermined"]
    eval_errors = [r for r in audit_recs if r["entailment_status"] == "evaluation_error"]

    variety_counts: Counter[str] = Counter()
    for r in provably_entailed:
        for v in r["provably_entailed_by"]:
            variety_counts[v] += 1

    num_auto_lemmas = sum(1 for t in all_theorems if t.method == "auto_subgoal_lemma")
    num_proved_proposals = len(all_theorems) - num_auto_lemmas

    summary = {
        "order_mode": order_mode,
        "elapsed_sec": elapsed,
        "num_ops": len(all_ops),
        "num_unary_ops": sum(1 for o in all_ops if o.arity == 1),
        "num_binary_ops": sum(1 for o in all_ops if o.arity == 2),
        "num_proposals": total_proposals,
        "num_proved_proposals": num_proved_proposals,
        "num_auto_lemmas": num_auto_lemmas,
        "num_infinite_theorems": len(all_theorems),
        "num_bundles": len(bundles),
        "num_abstract_theorems": sum(len(r["abstract_theorems"]) for r in theory_reports),
        "num_transferred_theorems": sum(len(r["transferred_theorems"]) for r in theory_reports),
        "entailment_audit": {
            "total_theories": len(audit_recs),
            "provably_entailed_count": len(provably_entailed),
            "not_entailed_by_tested_reference_varieties_count": len(not_entailed),
            "undetermined_count": len(undetermined),
            "evaluation_error_count": len(eval_errors),
            "varieties_entailed": sorted(variety_counts.keys()),
            "varieties_entailed_counts": dict(sorted(variety_counts.items())),
            "theories": [
                {
                    "theory": r["theory"],
                    "arity": r["arity"],
                    "num_laws": r["num_laws"],
                    "matched_standard_laws": r["matched_standard_laws"],
                    "novel_laws": r["novel_laws"],
                    "entailment_status": r["entailment_status"],
                    "provably_entailed_by": r["provably_entailed_by"],
                    "undetermined_in_varieties": r["undetermined_in_varieties"],
                }
                for r in audit_recs
            ],
        },
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
    }
    (out_dir / "order_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    return summary


def main() -> None:
    out_root = ROOT / "runs" / "audit_v32_grammar_sensitivity"
    out_root.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()

    results: dict[str, Any] = {}
    for order_mode in ORDERS:
        print(f"[grammar_sensitivity] Running {order_mode} ...", flush=True)
        res = run_one_order(order_mode, out_root / order_mode)
        results[order_mode] = res
        ea = res["entailment_audit"]
        print(
            f"  -> ops={res['num_ops']} proved={res['num_proved_proposals']}/{res['num_proposals']} "
            f"auto_lem={res['num_auto_lemmas']} bundles={res['num_bundles']} "
            f"entailed={ea['provably_entailed_count']} not_ent={ea['not_entailed_by_tested_reference_varieties_count']} "
            f"undet={ea['undetermined_count']} err={ea['evaluation_error_count']} "
            f"varieties={ea['varieties_entailed']} elapsed={res['elapsed_sec']}s "
            f"axioms={res['any_axioms']} cli={res['cli_verified']}",
            flush=True,
        )
        assert res["any_axioms"] is False, f"{order_mode} used axioms!"
        assert res["cli_verified"] is True, f"{order_mode} failed CLI verification: {res.get('cli_error')}"

    total_elapsed = round(time.perf_counter() - t_start, 3)
    combined = {
        "experiment": "audit_v32_grammar_sensitivity",
        "foundation": "F1",
        "schemas_sigs": [list(s) for s in SCHEMAS_SIGS],
        "config": {
            "max_unary": 4,
            "max_binary": 4,
            "max_bundles": 6,
            "max_internal_theorems": 4,
            "include_multi_op": False,
            "verify_cli": True,
        },
        "total_elapsed_sec": total_elapsed,
        "all_zero_axioms": all(r["any_axioms"] is False for r in results.values()),
        "all_cli_verified": all(r["cli_verified"] is True for r in results.values()),
        "orders": results,
    }
    (out_root / "summary.json").write_text(json.dumps(combined, indent=2), encoding="utf-8")

    lines = [
        "# Audit v3.2 Null Hypothesis 2: Grammar / Enumeration-Order Sensitivity Report",
        "",
        "- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates)",
        f"- **Schemas (4)**: `{[list(s) for s in SCHEMAS_SIGS]}` | **Bundling**: `include_multi_op=False` (1-op auditable bundles, `max_bundles=6`)",
        f"- **Total Elapsed**: `{total_elapsed}s` | **All Zero Axioms**: `{combined['all_zero_axioms']}` | **All CLI Verified**: `{combined['all_cli_verified']}`",
        "",
        "| Order | Ops (U/B) | Proposals | Proved Proposals | Auto Lemmas | Bundles | Abstract Thms | Provably Entailed | Not Entailed (Ref) | Undetermined | Eval Err | Varieties Entailed | Elapsed(s) | Axioms | CLI |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---|---|",
    ]
    for order_mode in ORDERS:
        r = results[order_mode]
        ea = r["entailment_audit"]
        v_str = ", ".join(ea["varieties_entailed"]) if ea["varieties_entailed"] else "—"
        lines.append(
            f"| `{order_mode}` | {r['num_ops']} ({r['num_unary_ops']}/{r['num_binary_ops']}) | "
            f"{r['num_proposals']} | **{r['num_proved_proposals']}** | {r['num_auto_lemmas']} | "
            f"{r['num_bundles']} | {r['num_abstract_theorems']} | "
            f"{ea['provably_entailed_count']} | **{ea['not_entailed_by_tested_reference_varieties_count']}** | "
            f"{ea['undetermined_count']} | {ea['evaluation_error_count']} | `{v_str}` | "
            f"{r['elapsed_sec']} | {'NONE' if not r['any_axioms'] else 'YES'} | {'PASS' if r['cli_verified'] else 'FAIL'} |"
        )

    lines.append("")
    lines.append("## Per-Order Bundled Theory Entailment Details")
    lines.append("")
    for order_mode in ORDERS:
        ea = results[order_mode]["entailment_audit"]
        lines.append(f"### `{order_mode}`")
        lines.append("")
        lines.append("| Theory | Arity | Laws | Novel Laws | Status | Provably Entailed By | Matched Standard Laws |")
        lines.append("|---|---:|---:|---:|---|---|---|")
        for t in ea["theories"]:
            lines.append(
                f"| `{t['theory']}` | {t['arity']} | {t['num_laws']} | {t['novel_laws']} | "
                f"`{t['entailment_status']}` | `{t['provably_entailed_by']}` | `{t['matched_standard_laws']}` |"
            )
        lines.append("")

    (out_root / "report.md").write_text("\n".join(lines), encoding="utf-8")
    print(f"[grammar_sensitivity] Done in {total_elapsed}s. Saved to {out_root}", flush=True)


if __name__ == "__main__":
    main()
