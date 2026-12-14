r"""MathGenesis v4.2 Experiment Runner: Autonomous Quotient Algebra Discovery,
Law Elevation, Quotient-Lifted Proving, and Exact Global Unified MDL + Set-Cover Optimizer.

Usage:
  Smoke run (2 schemas, <30s):
    .\.venv\Scripts\python.exe experiments/run_v42_quotient_and_mdl.py --smoke --out-dir runs/v42_smoke_quotient

  Full run (up to 36 schemas: 6 standard + 30 fresh):
    .\.venv\Scripts\python.exe experiments/run_v42_quotient_and_mdl.py --max-schemas 36 --out-dir runs/v42_quotient_and_mdl --time-budget-sec 600
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, arrow, ast_size, const, define_decl, prove_decl
from engine.concept_invention import (
    InventedConcept,
    build_decl_lookup,
    build_shared_base_names,
    detect_behavioral_partition,
    formalize_and_prove_concept,
    generate_heldout_equations,
    prove_by_concept_rewriting,
)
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
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.quotient_algebra import (
    QuotientAlgebra,
    compute_global_unified_mdl_and_pareto,
    discover_quotient_algebra,
    generate_quotient_lifted_goals,
    prove_by_quotient_lifting,
)
from engine.relation_engine import ensure_f1_eq_helpers


STANDARD_6_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 1, 1),
    (0, 1, 1, 1),
    (0, 2),
    (0, 1, 2),
    (0, 0, 1),
]

SMOKE_2_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1, 1),
    (0, 0, 1),
]


def build_schema_bank(max_schemas: int, *, smoke: bool = False) -> list[tuple[str, tuple[int, ...]]]:
    """Return list of ``(split_tag, arity_sig)`` for smoke or full 36-schema evaluation."""
    if smoke:
        return [("standard", s) for s in SMOKE_2_SCHEMAS[:max_schemas]]

    out: list[tuple[str, tuple[int, ...]]] = [("standard", s) for s in STANDARD_6_SCHEMAS]
    if max_schemas <= len(out):
        return out[:max_schemas]

    excluded = set(STANDARD_6_SCHEMAS)
    fresh: list[tuple[int, ...]] = []
    for k in range(2, 7):
        for sig in combinations_with_replacement((0, 1, 2), k):
            if 0 in sig and any(a >= 1 for a in sig) and sig not in excluded:
                fresh.append(sig)
    fresh.sort(
        key=lambda s: (
            len(s),
            sum(s),
            hashlib.sha256(f"v42_quotient_schemas_2026:{s}".encode("utf-8")).hexdigest(),
        )
    )
    need = max_schemas - len(out)
    out.extend(("fresh", s) for s in fresh[:need])
    return out


def _synthesize_extra_grammar_ops(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    base_ops: list[RecursiveOp],
    *,
    start_op_id: int,
    max_shallow: int = 2,
    max_nested: int = 2,
) -> list[tuple[str, RecursiveOp]]:
    """Synthesize additional binary ops from shallow-case and nested-rec grammars."""
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    T = const(schema.name)
    bin_ty = arrow(T, arrow(T, T))
    existing_sigs: set[tuple[SymTerm, ...]] = set()
    ops_map = {o.name: o for o in base_ops}
    for o in base_ops:
        if o.arity == 2:
            sig = tuple(_sym_reduce(("op", o.name, (a, b)), ops_map) for a in samples[:4] for b in samples[:4])
            existing_sigs.add(sig)

    results: list[tuple[str, RecursiveOp]] = []
    op_id = start_op_id

    # Grammar 2: shallow_case (non-recursive pattern dispatch ignoring ih_i)
    shallow_opts: list[list[SymTerm]] = []
    for ar in schema.arity_sig:
        vnames = ["y"] + [f"x{i}" for i in range(ar)]
        opts = _enumerate_branch_terms(schema, vnames, max_size=2)[:6]
        shallow_opts.append(opts)

    shallow_added = 0
    for combo in product(*shallow_opts):
        if shallow_added >= max_shallow:
            break
        if all(b == ("var", "y") for b in combo):
            continue
        name = f"{schema.name}.Sh_{op_id:04d}"
        tmp = RecursiveOp(name, schema.name, 2, combo, const(name))
        sig = tuple(_sym_reduce(("op", name, (a, b)), {name: tmp}) for a in samples[:4] for b in samples[:4])
        if len(set(sig)) <= 1 or sig in existing_sigs:
            continue
        val_ast = _build_recursor_op_ast(schema, 2, combo)
        res = client.check_decl(define_decl(name, bin_ty, val_ast), commit=True)
        if res.get("ok") and not res.get("used_axioms"):
            db.record_declaration("def", name, bin_ty, value_ast=val_ast, used_axioms=[], origin="search")
            op_obj = RecursiveOp(name, schema.name, 2, combo, val_ast)
            existing_sigs.add(sig)
            results.append(("shallow_case", op_obj))
            op_id += 1
            shallow_added += 1

    # Grammar 3: nested_rec (calling a base unary op inside recursive branches)
    unary_base = [o for o in base_ops if o.arity == 1]
    if unary_base and max_nested > 0:
        uop = unary_base[0]
        nested_opts: list[list[SymTerm]] = []
        for ar in schema.arity_sig:
            if ar == 0:
                opts = [("var", "y"), ("op", uop.name, (("var", "y"),))]
            else:
                opts = [
                    ("var", "ih0"),
                    ("op", uop.name, (("var", "ih0"),)),
                    ("var", "y"),
                ]
            nested_opts.append(opts)

        nested_added = 0
        for combo in product(*nested_opts):
            if nested_added >= max_nested:
                break
            if not any(uop.name in str(b) for b in combo):
                continue
            name = f"{schema.name}.Ns_{op_id:04d}"
            tmp = RecursiveOp(name, schema.name, 2, combo, const(name))
            omap = {uop.name: uop, name: tmp}
            sig = tuple(_sym_reduce(("op", name, (a, b)), omap) for a in samples[:4] for b in samples[:4])
            if len(set(sig)) <= 1 or sig in existing_sigs:
                continue
            val_ast = _build_recursor_op_ast(schema, 2, combo)
            res = client.check_decl(define_decl(name, bin_ty, val_ast), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration("def", name, bin_ty, value_ast=val_ast, used_axioms=[], origin="search")
                op_obj = RecursiveOp(name, schema.name, 2, combo, val_ast)
                existing_sigs.add(sig)
                results.append(("nested_rec", op_obj))
                op_id += 1
                nested_added += 1

    return results


def _write_markdown_report(summary: dict[str, Any], out_path: Path) -> None:
    """Write a concise human-readable Markdown report of v4.2 quotient & MDL results."""
    qa = summary["quotient_algebra_summary"]
    mdl = summary["global_unified_mdl"]
    sg = mdl["shared_goal_closure_mdl"]
    fl = mdl["full_constructed_library_mdl"]
    pf = mdl["pareto_frontier"]

    lines: list[str] = [
        "# MathGenesis v4.2: Autonomous Quotient Algebra & Global Unified MDL Report",
        "",
        "## 1. Run Overview",
        f"- **Schemas evaluated**: {summary['schemas_completed']} / {summary['schemas_planned']} "
        f"(smoke={summary['smoke']})",
        f"- **Binary ops evaluated**: {qa['total_binary_ops']}",
        f"- **Concepts discovered**: {qa['total_concepts']}",
        f"- **Quotient algebras analyzed**: {qa['total_quotient_algebras']}",
        f"- **Independent Lean 4 CLI verification**: `{summary['lean_cli_verified']}` "
        f"(zero axioms: `used_axioms == []`)",
        f"- **Strict unresolved MDL references**: `{mdl['unresolved_refs_count']}`",
        f"- **Elapsed wall time**: {summary['elapsed_sec']:.2f}s",
        "",
        "## 2. Quotient Algebra Classification & Law Elevation",
        "| Classification | Count |",
        "| --- | ---: |",
    ]
    for cls_name, cnt in sorted(qa["classifications"].items()):
        lines.append(f"| `{cls_name}` | {cnt} |")

    # Strict classification breakdown of Law Elevations & conditional lifted goals
    elev_by_cls: Counter[str] = Counter()
    assoc_by_cls: Counter[str] = Counter()
    lifted_by_cls: Counter[str] = Counter()
    for sc in summary.get("schemas", []):
        for op_r in sc.get("ops", []):
            cls = op_r.get("quotient_classification")
            if not cls:
                continue
            els = op_r.get("elevated_laws", [])
            elev_by_cls[cls] += len(els)
            if "assoc" in els:
                assoc_by_cls[cls] += 1
            lifted_by_cls[cls] += int(op_r.get("quotient_lifted_proved", 0))

    lines.extend(
        [
            "",
            f"- **Two-sided resyntheses (`phi_bi`)**: {qa['two_sided_resynthesis_count']}",
            f"- **Total Law Elevation events** (raw `f` refuted, projected `f_bar` proved): "
            f"**{qa['total_law_elevations']}** (with {qa['raw_lean_refutations']} zero-axiom Lean raw refutations)",
            f"  - **True Two-Sided Quotient Algebra (`two_sided_quotient_algebra`)**: **{elev_by_cls['two_sided_quotient_algebra']}** "
            f"(including **{assoc_by_cls['two_sided_quotient_algebra']}/{qa['elevated_laws_by_kind'].get('assoc', 0)}** associativity elevations)",
            f"  - Left-congruence-only projected ops (`left_congruence_only`): {elev_by_cls['left_congruence_only']}",
            f"  - Non-idempotent normalizer projected ops (`non_idempotent_normalizer`): {elev_by_cls['non_idempotent_normalizer']}",
            f"- **Conditional quotient-lifted goals proved** (generated from elevated `f_bar` laws; unbiased coverage is Pareto below): "
            f"{qa['quotient_lifted_proved']} / {qa['quotient_lifted_total']} "
            f"(baseline induction solved {qa['quotient_lifted_baseline_proved']} / {qa['quotient_lifted_total']}; "
            f"true two-sided quotient: {lifted_by_cls['two_sided_quotient_algebra']}, non-idempotent: {lifted_by_cls['non_idempotent_normalizer']})",
            "",
            "### Law Elevation Breakdown by Law Kind",
            "| Law Kind | Elevation Count |",
            "| --- | ---: |",
        ]
    )
    for lk, cnt in sorted(qa["elevated_laws_by_kind"].items()):
        lines.append(f"| `{lk}` | {cnt} |")

    lines.extend(
        [
            "",
            "## 3. Exact Global Unified MDL & Set-Cover Library Optimizer",
            "### (i) Shared-Goal Global Union Closure AST (`L(⋃_i Dep*(P_i))`)",
            "| Strategy | Proofs AST | Global Dep Closure AST | Total MDL AST | Delta vs Baseline | Ratio |",
            "| --- | ---: | ---: | ---: | ---: | ---: |",
            f"| Baseline (Concrete Lemmas + Ind) | {sg['baseline']['proofs_ast']} | "
            f"{sg['baseline']['dep_closure_ast']} | {sg['baseline']['total_mdl_ast']} | 0 | 1.000 |",
            f"| Per-Proof Greedy Concept (All) | {sg['per_proof_greedy_concept']['proofs_ast']} | "
            f"{sg['per_proof_greedy_concept']['dep_closure_ast']} | "
            f"{sg['per_proof_greedy_concept']['total_mdl_ast']} | "
            f"{sg['greedy_delta_ast']:+d} | {sg['greedy_compression_ratio']:.3f} |",
            f"| **Global Set-Cover Optimized** | **{sg['global_optimized_concept']['proofs_ast']}** | "
            f"**{sg['global_optimized_concept']['dep_closure_ast']}** | "
            f"**{sg['global_optimized_concept']['total_mdl_ast']}** | "
            f"**{sg['optimized_delta_ast']:+d}** | **{sg['optimized_compression_ratio']:.3f}** |",
            "",
            f"- Selected concepts: {len(sg['selected_concepts'])} / {mdl['num_discovered_concepts']} "
            f"(dropped {len(sg['dropped_concepts'])} overhead-heavy concepts)",
            "",
            "### (ii) Full Constructed Library AST (Including All Discovery/Quotient Overhead)",
            f"- Deduplicated library declarations: {fl['num_library_decls']}",
            f"- Library-only AST: {fl['library_only_ast']}",
            f"- Library + Baseline proofs AST: {fl['library_plus_baseline_proofs_ast']}",
            f"- Library + Optimized proofs AST: {fl['library_plus_optimized_proofs_ast']}",
            "",
            "### (iii) Pareto Frontier Summary (Theorems Proved vs Global AST Budget)",
            f"- Baseline-only max theorems: {pf['max_theorems_baseline']} "
            f"(final total AST: {pf['final_ast_baseline']})",
            f"- With Concepts + Quotients max theorems: {pf['max_theorems_augmented']} "
            f"(final total AST: {pf['final_ast_augmented']})",
            "",
        ]
    )
    out_path.write_text("\n".join(lines), encoding="utf-8")


def run_experiment(
    *,
    max_schemas: int,
    out_dir: Path,
    time_budget_sec: float,
    smoke: bool,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    checkpoint_path = out_dir / "schema_checkpoints.jsonl"
    if checkpoint_path.exists():
        checkpoint_path.unlink()

    t_start = time.perf_counter()
    schema_bank = build_schema_bank(max_schemas, smoke=smoke)

    db_path = out_dir / "v42_quotient_mdl.db"
    if db_path.exists():
        db_path.unlink()

    max_bin_per_schema = 5 if smoke else 6
    max_heldout_per_op = 6 if smoke else 10

    all_op_records: list[dict[str, Any]] = []
    global_shared_base: set[str] = set()
    schema_results: list[dict[str, Any]] = []

    classification_counts: Counter[str] = Counter()
    elevated_by_kind: Counter[str] = Counter()
    grammar_counts: Counter[str] = Counter()
    total_binary_ops = 0
    total_concepts = 0
    total_quotients = 0
    two_sided_resynth_count = 0
    total_law_elevations = 0
    raw_lean_refutations = 0
    quotient_lifted_total = 0
    quotient_lifted_proved = 0
    quotient_lifted_baseline_proved = 0

    concept_id = 0
    quot_id = 0
    eval_thm_id = 1

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        init_res = client.init("F1", classical_axioms=[])
        if not init_res.get("ok"):
            raise RuntimeError(f"Failed to init F1 kernel: {init_res}")
        db.create_run("v42_quotient_mdl", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        for s_idx, (split_tag, arity_sig) in enumerate(schema_bank, start=1):
            if time.perf_counter() - t_start > time_budget_sec:
                break
            s_t0 = time.perf_counter()
            schema_name = f"MG.T{s_idx:03d}"
            schema = declare_infinite_schema(client, db, name=schema_name, arity_sig=arity_sig)

            base_ops = synthesize_grammar_ops(
                client,
                db,
                schema,
                max_unary=1,
                max_binary=max_bin_per_schema,
                start_op_id=s_idx * 100,
            )
            extra_ops = _synthesize_extra_grammar_ops(
                client,
                db,
                schema,
                base_ops,
                start_op_id=s_idx * 100 + 50,
                max_shallow=1 if smoke else 2,
                max_nested=1 if smoke else 2,
            )
            all_ops = list(base_ops) + [op for _, op in extra_ops]
            tagged_bops: list[tuple[str, RecursiveOp]] = [
                ("left_rec", o) for o in base_ops if o.arity == 2
            ] + extra_ops

            baseline_lemmas, _ = discover_infinite_theorems(
                client, db, schema, all_ops, start_thm_id=s_idx * 1000
            )

            s_concepts = 0
            s_quotients = 0
            s_elevations = 0
            s_op_summaries: list[dict[str, Any]] = []

            for g_tag, op in tagged_bops:
                if time.perf_counter() - t_start > time_budget_sec:
                    break
                total_binary_ops += 1
                grammar_counts[g_tag] += 1
                global_shared_base |= set(build_shared_base_names(schema, op, db))

                # 1. Frozen held-out equations before concept checks
                heldout = generate_heldout_equations(schema, op, max_equations=max_heldout_per_op)

                # 2. Concept discovery (check left first, then right)
                part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
                part_r = detect_behavioral_partition(schema, op, side="right", max_depth=3, max_samples=12)
                chosen_part = part_l if part_l.triggered else (part_r if part_r.triggered else None)

                concept: InventedConcept | None = None
                qa: QuotientAlgebra | None = None
                ckey: str | None = None

                if chosen_part is not None:
                    concept_id += 1
                    concept = formalize_and_prove_concept(
                        client, db, schema, op, chosen_part, concept_id=concept_id, max_candidates=4000
                    )
                    if concept is not None:
                        total_concepts += 1
                        s_concepts += 1
                        ckey = f"concept_{concept_id:04d}"

                        quot_id += 1
                        qa = discover_quotient_algebra(
                            client,
                            db,
                            concept,
                            quot_id=quot_id,
                            baseline_lemmas=baseline_lemmas,
                            max_resynth_candidates=3000,
                        )
                        total_quotients += 1
                        s_quotients += 1
                        classification_counts[qa.classification] += 1
                        if qa.used_two_sided_resynthesis:
                            two_sided_resynth_count += 1
                        for ek in qa.elevated_law_kinds:
                            elevated_by_kind[ek] += 1
                            total_law_elevations += 1
                            s_elevations += 1
                            if qa.algebraic_laws[ek].raw_refutation_thm_name is not None:
                                raw_lean_refutations += 1

                # 3. Evaluate held-out equations for Global Unified MDL
                op_lemmas = [
                    lem
                    for lem in baseline_lemmas
                    if lem.schema_name == schema.name and op.name in str(lem.goal_ast)
                ]
                goals_eval: list[dict[str, Any]] = []
                for eq in heldout:
                    pf_b, _ = prove_equation_by_induction(
                        schema,
                        {op.name: op},
                        eq.num_vars,
                        eq.lhs_sym,
                        eq.rhs_sym,
                        op_lemmas,
                        allow_induction=True,
                    )
                    if pf_b is not None:
                        res_b = client.check_decl(
                            prove_decl(f"MG.Eval.B_{eval_thm_id:06d}", eq.goal_ast, pf_b), commit=False
                        )
                        eval_thm_id += 1
                        if not (res_b.get("ok") and not res_b.get("used_axioms")):
                            pf_b = None

                    pf_c: Term | None = None
                    if concept is not None:
                        pf_c_cand, _ = prove_by_concept_rewriting(concept, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_c_cand is not None:
                            res_c = client.check_decl(
                                prove_decl(f"MG.Eval.C_{eval_thm_id:06d}", eq.goal_ast, pf_c_cand),
                                commit=False,
                            )
                            eval_thm_id += 1
                            if res_c.get("ok") and not res_c.get("used_axioms"):
                                pf_c = pf_c_cand

                    pf_q: Term | None = None
                    if qa is not None:
                        pf_q_cand, _ = prove_by_quotient_lifting(qa, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_q_cand is not None:
                            res_q = client.check_decl(
                                prove_decl(f"MG.Eval.Q_{eval_thm_id:06d}", eq.goal_ast, pf_q_cand),
                                commit=False,
                            )
                            eval_thm_id += 1
                            if res_q.get("ok") and not res_q.get("used_axioms"):
                                pf_q = pf_q_cand

                    goals_eval.append(
                        {
                            "goal_ast": eq.goal_ast,
                            "baseline_proof_ast": pf_b,
                            "concept_proof_ast": pf_c,
                            "quotient_proof_ast": pf_q,
                        }
                    )

                # 4. Evaluate quotient-lifted goals from elevated laws
                lifted_proved_here = 0
                lifted_base_here = 0
                lifted_total_here = 0
                if qa is not None and qa.elevated_law_kinds:
                    lifted_goals = generate_quotient_lifted_goals(qa)
                    lifted_total_here = len(lifted_goals)
                    quotient_lifted_total += lifted_total_here
                    ops_for_lg = {op.name: op, qa.phi.name: qa.phi}
                    for lg in lifted_goals:
                        pf_ql, _ = prove_by_quotient_lifting(qa, lg.num_vars, lg.lhs_sym, lg.rhs_sym)
                        ql_ok = False
                        if pf_ql is not None:
                            res_ql = client.check_decl(
                                prove_decl(f"MG.Eval.QL_{eval_thm_id:06d}", lg.goal_ast, pf_ql), commit=False
                            )
                            eval_thm_id += 1
                            ql_ok = bool(res_ql.get("ok") and not res_ql.get("used_axioms"))
                        if ql_ok:
                            lifted_proved_here += 1
                            quotient_lifted_proved += 1

                        pf_bl, _ = prove_equation_by_induction(
                            schema, ops_for_lg, lg.num_vars, lg.lhs_sym, lg.rhs_sym, op_lemmas, allow_induction=True
                        )
                        bl_ok = False
                        if pf_bl is not None:
                            res_bl = client.check_decl(
                                prove_decl(f"MG.Eval.QLB_{eval_thm_id:06d}", lg.goal_ast, pf_bl), commit=False
                            )
                            eval_thm_id += 1
                            bl_ok = bool(res_bl.get("ok") and not res_bl.get("used_axioms"))
                        if bl_ok:
                            lifted_base_here += 1
                            quotient_lifted_baseline_proved += 1

                        goals_eval.append(
                            {
                                "goal_ast": lg.goal_ast,
                                "baseline_proof_ast": pf_bl if bl_ok else None,
                                "concept_proof_ast": None,
                                "quotient_proof_ast": pf_ql if ql_ok else None,
                            }
                        )

                all_op_records.append(
                    {
                        "op_key": f"{schema.name}:{op.name}",
                        "concept_key": ckey,
                        "goals": goals_eval,
                    }
                )
                s_op_summaries.append(
                    {
                        "op_name": op.name,
                        "grammar": g_tag,
                        "concept_discovered": concept is not None,
                        "quotient_classification": qa.classification if qa is not None else None,
                        "elevated_laws": list(qa.elevated_law_kinds) if qa is not None else [],
                        "quotient_lifted_proved": lifted_proved_here,
                        "quotient_lifted_baseline_proved": lifted_base_here,
                        "quotient_lifted_total": lifted_total_here,
                    }
                )

            s_rec = {
                "schema_idx": s_idx,
                "schema_name": schema_name,
                "split": split_tag,
                "arity_sig": list(arity_sig),
                "num_binary_ops": len(tagged_bops),
                "concepts_discovered": s_concepts,
                "quotient_algebras": s_quotients,
                "law_elevations": s_elevations,
                "elapsed_sec": round(time.perf_counter() - s_t0, 3),
                "ops": s_op_summaries,
            }
            schema_results.append(s_rec)
            with checkpoint_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(s_rec) + "\n")
                fh.flush()

        # Global Unified MDL + Set-Cover Optimizer + Pareto Frontier (strict unresolved_refs == 0!)
        all_decls = build_decl_lookup(db)
        global_mdl = compute_global_unified_mdl_and_pareto(
            all_op_records, all_decls, global_shared_base, strict=True
        )

        # Independent Lean 4 CLI verification of all committed declarations
        exp = client.export_lean()
        lean_cli_ok = False
        lean_cli_msg = ""
        if exp.get("ok"):
            lean_file = out_dir / "v42_quotient_export.lean"
            lean_file.write_text(exp["source"], encoding="utf-8")
            lean_cli_ok, lean_cli_msg = verify_lean_file_cli(exp["source"])

    elapsed = time.perf_counter() - t_start
    summary: dict[str, Any] = {
        "smoke": smoke,
        "schemas_planned": len(schema_bank),
        "schemas_completed": len(schema_results),
        "elapsed_sec": round(elapsed, 3),
        "lean_cli_verified": lean_cli_ok,
        "lean_cli_output": lean_cli_msg[:1000] if not lean_cli_ok else "ok",
        "quotient_algebra_summary": {
            "total_binary_ops": total_binary_ops,
            "ops_by_grammar": dict(grammar_counts),
            "total_concepts": total_concepts,
            "total_quotient_algebras": total_quotients,
            "classifications": dict(classification_counts),
            "two_sided_resynthesis_count": two_sided_resynth_count,
            "total_law_elevations": total_law_elevations,
            "elevated_laws_by_kind": dict(elevated_by_kind),
            "raw_lean_refutations": raw_lean_refutations,
            "quotient_lifted_total": quotient_lifted_total,
            "quotient_lifted_proved": quotient_lifted_proved,
            "quotient_lifted_baseline_proved": quotient_lifted_baseline_proved,
        },
        "global_unified_mdl": global_mdl,
        "schemas": schema_results,
    }

    summary_path = out_dir / "quotient_mdl_summary.json"
    summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    _write_markdown_report(summary, out_dir / "quotient_mdl_report.md")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="MathGenesis v4.2 Quotient Algebra & Global MDL Runner")
    parser.add_argument("--max-schemas", type=int, default=36, help="Maximum schemas to evaluate (default 36)")
    parser.add_argument("--out-dir", type=str, default="runs/v42_quotient_and_mdl", help="Output directory")
    parser.add_argument("--time-budget-sec", type=float, default=600.0, help="Wall-clock budget in seconds")
    parser.add_argument("--smoke", action="store_true", help="Run fast 2-schema smoke test")
    args = parser.parse_args()

    max_s = 2 if args.smoke and args.max_schemas == 36 else args.max_schemas
    summary = run_experiment(
        max_schemas=max_s,
        out_dir=Path(args.out_dir),
        time_budget_sec=args.time_budget_sec,
        smoke=args.smoke,
    )
    qa = summary["quotient_algebra_summary"]
    sg = summary["global_unified_mdl"]["shared_goal_closure_mdl"]
    print(
        f"[v4.2] schemas={summary['schemas_completed']}/{summary['schemas_planned']} "
        f"ops={qa['total_binary_ops']} concepts={qa['total_concepts']} "
        f"quotients={qa['total_quotient_algebras']} elevations={qa['total_law_elevations']} "
        f"lifted={qa['quotient_lifted_proved']}/{qa['quotient_lifted_total']} "
        f"mdl_base={sg['baseline']['total_mdl_ast']} mdl_opt={sg['global_optimized_concept']['total_mdl_ast']} "
        f"unresolved={summary['global_unified_mdl']['unresolved_refs_count']} "
        f"lean_cli={summary['lean_cli_verified']} elapsed={summary['elapsed_sec']}s"
    )
    if not summary["lean_cli_verified"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
