r"""MathGenesis v4.3 Phase A Experiment Runner:
Audit-Rigorous Quotient Algebra Discovery, Zero-Axiom Non-Degeneracy & 3-State Certification,
Zero-Leakage Clean Held-Out Evaluation (Strictly Separated from Conditional Lifted Goals),
Exact Connected-Component 0-1 Global MDL + Amortization Thresholds, and 100% Lean CLI Verification
(Including All Committed Evaluation Proofs).

Usage:
  Smoke run (2 schemas, <30s):
    uv run python experiments/run_v43_quotient_and_mdl.py --smoke --out-dir runs/v43_smoke_quotient

  Full run (36 schemas: 6 standard + 30 fresh):
    uv run python experiments/run_v43_quotient_and_mdl.py --max-schemas 36 --out-dir runs/v43_quotient_and_mdl --time-budget-sec 1200
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, prove_decl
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
    ProvedEquation,
    RecursiveOp,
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
    collect_lemma_exclude_keys,
    compute_global_unified_mdl_and_pareto,
    discover_quotient_algebra,
    generate_quotient_lifted_goals,
    prove_by_quotient_lifting,
)
from engine.relation_engine import ensure_f1_eq_helpers
from experiments.run_v42_quotient_and_mdl import (
    _synthesize_extra_grammar_ops,
    build_schema_bank,
)


def _git_commit_short() -> str:
    try:
        out = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, text=True).strip()
        return out
    except Exception:
        return "unknown"


def _write_markdown_report(summary: dict[str, Any], out_path: Path) -> None:
    qa = summary["quotient_algebra_summary"]
    clean_ev = summary["clean_heldout_evaluation"]
    lifted_ev = summary["conditional_lifted_evaluation"]
    mdl = summary["exact_global_mdl_clean_heldout"]
    sg = mdl["shared_goal_closure_mdl"]
    dg = sg["dependency_graph_stats"]
    gb = summary["grammar_bias_analysis"]

    lines: list[str] = [
        "# MathGenesis v4.3: Audit-Rigorous Quotient Algebra & Exact 0-1 Global MDL Report",
        "",
        "## 1. Reproducibility Manifest & Verification Coverage",
        f"- **Git commit**: `{summary['reproducibility_manifest']['git_commit']}`",
        f"- **Schemas completed**: {summary['schemas_completed']} / {summary['schemas_planned']} (smoke={summary['smoke']})",
        f"- **Binary ops evaluated**: {qa['total_binary_ops']} (`left_rec`={qa['ops_by_grammar'].get('left_rec', 0)}, "
        f"`shallow_case`={qa['ops_by_grammar'].get('shallow_case', 0)}, `nested_rec`={qa['ops_by_grammar'].get('nested_rec', 0)})",
        f"- **Total committed declarations (library + evaluation proofs)**: {summary['cli_verification']['total_committed_decls']} "
        f"(evaluation proofs committed: {summary['cli_verification']['eval_proofs_committed']})",
        f"- **Independent Lean 4 CLI verification (`used_axioms == []`)**: `{summary['lean_cli_verified']}` "
        f"(covers 100% of library declarations AND 100% of Clean held-out & lifted evaluation proofs)",
        f"- **Elapsed wall time**: {summary['elapsed_sec']:.2f}s",
        "",
        "## 2. Logically Sound 3-State Quotient Classification (Proved / Refuted / Unknown)",
        "| Classification | Count |",
        "| --- | ---: |",
    ]
    for cls_name, cnt in sorted(qa["classifications"].items()):
        lines.append(f"| `{cls_name}` | {cnt} |")

    lines.extend(
        [
            "",
            "### Property-Level 3-State Breakdown (with Zero-Axiom Lean Refutations)",
            "| Property | Proved | Refuted (Lean Certified) | Unknown |",
            "| --- | ---: | ---: | ---: |",
        ]
    )
    for prop_k in ("idem", "cong_left", "cong_right", "cong2"):
        ps = qa["property_statuses"][prop_k]
        lines.append(
            f"| `{prop_k}` | {ps.get('proved', 0)} | {ps.get('refuted', 0)} ({ps.get('lean_refuted', 0)}) | {ps.get('unknown', 0)} |"
        )

    lines.extend(
        [
            "",
            "## 3. Zero-Axiom Non-Degeneracy Certification & Isomorphism Classes",
            f"- **Two-sided quotient algebras (`two_sided_quotient_algebra`)**: **{qa['classifications'].get('two_sided_quotient_algebra', 0)}**",
            f"  - **Formally certified non-degenerate (`certified_non_degenerate`)**: **{qa['two_sided_degeneracy'].get('certified_non_degenerate', 0)}**",
            f"  - Right-projection degenerate (`right_projection`): {qa['two_sided_degeneracy'].get('right_projection', 0)}",
            f"  - Left-projection / constant degenerate: "
            f"{qa['two_sided_degeneracy'].get('left_projection', 0) + qa['two_sided_degeneracy'].get('constant_phi', 0) + qa['two_sided_degeneracy'].get('constant_op', 0)}",
            f"- **Algebraic families among certified non-degenerate two-sided quotients**:",
        ]
    )
    for fam, cnt in sorted(qa["non_degenerate_two_sided_families"].items()):
        lines.append(f"  - `{fam}`: {cnt}")
    lines.append(
        f"- **Unique finite Cayley isomorphism classes (`|Im(phi)| <= 6`, certified non-degenerate two-sided)**: "
        f"{qa['unique_finite_cayley_iso_classes_non_deg_two_sided']}"
    )

    lines.extend(
        [
            "",
            "### Law Elevation Breakdown (Certified Non-Degenerate Two-Sided vs Degenerate/Other)",
            f"- **Certified non-degenerate two-sided quotient Law Elevations**: "
            f"**{qa['elevations_certified_non_deg_two_sided']}** "
            f"(associativity elevations: **{qa['assoc_elevations_certified_non_deg_two_sided']}**)",
            f"- Right-projection two-sided Law Elevations: {qa['elevations_right_proj_two_sided']} "
            f"(associativity: {qa['assoc_elevations_right_proj_two_sided']})",
            f"- All other (non-two-sided) Law Elevations: {qa['elevations_other']}",
            f"- Total Law Elevations: {qa['total_law_elevations']} (raw Lean refutations: {qa['raw_lean_refutations']})",
            "",
            "## 4. Strictly Separated Clean Held-Out Evaluation (Zero Data Leakage)",
            f"- **Clean held-out equations evaluated (zero overlap with `baseline_lemmas`)**: {clean_ev['total_clean_heldout']}",
            f"- **Baseline induction proved**: {clean_ev['baseline_proved']} / {clean_ev['total_clean_heldout']} "
            f"({100.0 * clean_ev['baseline_proved'] / max(1, clean_ev['total_clean_heldout']):.2f}%)",
            f"- **Augmented (baseline ∪ concept ∪ quotient) proved**: {clean_ev['augmented_proved']} / {clean_ev['total_clean_heldout']} "
            f"({100.0 * clean_ev['augmented_proved'] / max(1, clean_ev['total_clean_heldout']):.2f}%)",
            f"- **Net concept/quotient-only gains on Clean held-out**: **+{clean_ev['cq_only_proved']}** "
            f"(from certified non-degenerate two-sided quotients: **+{clean_ev['cq_only_non_deg_two_sided']}**; "
            f"from right-projection quotients: +{clean_ev['cq_only_right_proj']})",
            "",
            "## 5. Conditional Quotient-Lifted Goals (Reported Separately, Excluded from Clean MDL)",
            f"- **Quotient-lifted goals proved**: {lifted_ev['quotient_lifted_proved']} / {lifted_ev['quotient_lifted_total']} "
            f"vs baseline induction {lifted_ev['quotient_lifted_baseline_proved']} / {lifted_ev['quotient_lifted_total']}",
            "",
            "## 6. Exact Connected-Component 0-1 Global MDL (Clean Held-Out Only)",
            f"- **Optimizer method**: `{sg['optimizer_method']}` (`is_exact_global_opt={sg['is_exact_global_opt']}`)",
            f"- **Dependency coupling graph**: max concept component size = `{dg['max_concept_component_size']}`, "
            f"max goal component size = `{dg['max_goal_component_size']}`",
            f"- **Shared Clean held-out goals**: {mdl['num_shared_goals']} (unresolved refs: `{mdl['unresolved_refs_count']}`)",
            f"- **Baseline MDL AST**: {sg['baseline']['total_mdl_ast']:,} "
            f"(proofs={sg['baseline']['proofs_ast']:,}, deps={sg['baseline']['dep_closure_ast']:,})",
            f"- **Per-proof greedy MDL AST**: {sg['per_proof_greedy_concept']['total_mdl_ast']:,} "
            f"(delta={sg['greedy_delta_ast']:+,})",
            f"- **Exact Global Optimal MDL AST**: {sg['global_optimized_concept']['total_mdl_ast']:,} "
            f"(delta={sg['optimized_delta_ast']:+,}, selected concepts={len(sg['selected_concepts'])})",
            f"- **Amortization analysis** (concepts with >=1 shorter shared Clean proof): {len(sg['amortization_analysis'])} concepts",
        ]
    )
    for ar in sg["amortization_analysis"][:10]:
        lines.append(
            f"  - `{ar['concept_key']}`: {ar['num_shorter_shared_goals']} goals, "
            f"saving=-{ar['total_proof_saving_ast']} AST (avg -{ar['avg_proof_saving_ast']}/goal), "
            f"overhead=+{ar['new_dep_overhead_ast']} AST, min_goals_to_amortize={ar['min_shared_goals_to_amortize']}"
        )

    lines.extend(
        [
            "",
            "## 7. Generator Grammar Bias Analysis",
            f"- Ops with a sample left-identity base constructor `f(c_i, y) = y`: "
            f"{gb['ops_with_left_identity']} / {gb['total_ops']} ({100.0 * gb['ops_with_left_identity'] / max(1, gb['total_ops']):.1f}%)",
            f"- Ops with a sample left-absorbing base constructor `f(c_i, y) = c_i`: "
            f"{gb['ops_with_left_absorber']} / {gb['total_ops']} ({100.0 * gb['ops_with_left_absorber'] / max(1, gb['total_ops']):.1f}%)",
        ]
    )
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_experiment(
    *,
    max_schemas: int = 36,
    out_dir: Path = Path("runs/v43_quotient_and_mdl"),
    time_budget_sec: float = 1200.0,
    max_heldout_per_op: int = 10,
    smoke: bool = False,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "v43_quotient_mdl.db"
    if db_path.exists():
        db_path.unlink()
    checkpoint_path = out_dir / "schema_checkpoints.jsonl"
    if checkpoint_path.exists():
        checkpoint_path.unlink()

    schema_bank = build_schema_bank(max_schemas, smoke=smoke)
    t_start = time.perf_counter()

    # Global accumulators
    clean_op_records: list[dict[str, Any]] = []
    global_shared_base: set[str] = set()
    schema_results: list[dict[str, Any]] = []

    concept_id = 0
    quot_id = 0
    eval_thm_id = 1
    eval_proofs_committed = 0

    total_binary_ops = 0
    grammar_counts: Counter[str] = Counter()
    total_concepts = 0
    total_quotients = 0
    classification_counts: Counter[str] = Counter()
    prop_status_counts: dict[str, Counter[str]] = {
        k: Counter() for k in ("idem", "cong_left", "cong_right", "cong2")
    }
    two_sided_deg_counts: Counter[str] = Counter()
    all_deg_counts: Counter[str] = Counter()
    non_deg_two_sided_families: Counter[str] = Counter()
    unique_finite_cayley_keys: set[str] = set()

    two_sided_resynth_count = 0
    total_law_elevations = 0
    elevated_by_kind: Counter[str] = Counter()
    elev_non_deg_ts = 0
    assoc_elev_non_deg_ts = 0
    elev_right_proj_ts = 0
    assoc_elev_right_proj_ts = 0
    elev_other = 0
    raw_lean_refutations = 0

    # Clean held-out counters (strictly separated!)
    clean_total = 0
    clean_base_proved = 0
    clean_aug_proved = 0
    clean_cq_only = 0
    clean_cq_only_non_deg_ts = 0
    clean_cq_only_right_proj = 0
    clean_cq_only_details: list[dict[str, Any]] = []

    # Conditional lifted counters (strictly separated!)
    quotient_lifted_total = 0
    quotient_lifted_proved = 0
    quotient_lifted_baseline_proved = 0

    # Grammar bias counters
    ops_with_left_id = 0
    ops_with_left_abs = 0

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        init_res = client.init("F1", classical_axioms=[])
        if not init_res.get("ok"):
            raise RuntimeError(f"Kernel init failed: {init_res}")
        db.create_run(
            f"v43_quotient_mdl_{'smoke' if smoke else 'full'}",
            "F1",
            classical_axioms=[],
            seed=43,
            reward_weights={},
            lean_version="4.24.0",
        )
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
                max_binary=6,
                start_op_id=s_idx * 100,
            )
            extra_tagged = _synthesize_extra_grammar_ops(
                client,
                db,
                schema,
                base_ops,
                start_op_id=s_idx * 100 + 50,
                max_shallow=2,
                max_nested=2,
            )

            all_ops_for_schema = list(base_ops) + [op for _, op in extra_tagged]
            all_ops_map_schema = {o.name: o for o in all_ops_for_schema}
            baseline_lemmas, _ = discover_infinite_theorems(
                client,
                db,
                schema,
                all_ops_for_schema,
                start_thm_id=s_idx * 1000,
            )
            # Build ZERO-LEAKAGE exclude keys from ALL discovered baseline lemmas on this schema
            excl_keys = collect_lemma_exclude_keys(baseline_lemmas)

            tagged_bops: list[tuple[str, RecursiveOp]] = [
                ("left_rec", o) for o in base_ops if o.arity == 2
            ] + extra_tagged

            samples_bias = tuple(enumerate_closed_samples(schema, max_depth=2, max_samples=6))
            base_ctor_syms = [("ctor", i, ()) for i, a in enumerate(schema.arity_sig) if a == 0]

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
                # Also ensure extra_ops (e.g. unary base op used by nested_rec) are in shared base
                for uo in base_ops:
                    if uo.arity == 1:
                        global_shared_base.add(uo.name)

                # Grammar bias measurement (left identity / left absorber)
                has_lid = any(
                    all(_sym_reduce(("op", op.name, (c, y)), all_ops_map_schema) == y for y in samples_bias)
                    for c in base_ctor_syms
                )
                has_labs = any(
                    all(_sym_reduce(("op", op.name, (c, y)), all_ops_map_schema) == c for y in samples_bias)
                    for c in base_ctor_syms
                )
                if has_lid:
                    ops_with_left_id += 1
                if has_labs:
                    ops_with_left_abs += 1

                # 1. ZERO-LEAKAGE Clean held-out equations (passing exclude_keys!)
                heldout_clean = generate_heldout_equations(
                    schema,
                    op,
                    exclude_keys=excl_keys,
                    max_equations=max_heldout_per_op,
                )

                # 2. Concept & Quotient discovery (with extra_ops fix + 3-state + Lean non-degeneracy cert!)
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
                            extra_ops=all_ops_map_schema,
                            max_resynth_candidates=3000,
                            certify_refutations=True,
                            certify_degeneracy=True,
                        )
                        total_quotients += 1
                        s_quotients += 1
                        classification_counts[qa.classification] += 1
                        for pk, pv in qa.property_statuses.items():
                            prop_status_counts[pk][pv] += 1
                            if pv == "refuted" and qa.property_refutation_thms.get(pk) is not None:
                                prop_status_counts[pk]["lean_refuted"] += 1

                        deg_cls = qa.degeneracy_certification.get("degeneracy_class", "unknown")
                        all_deg_counts[deg_cls] += 1
                        if qa.classification == "two_sided_quotient_algebra":
                            two_sided_deg_counts[deg_cls] += 1
                            if deg_cls == "certified_non_degenerate":
                                fam = qa.structure_signature.get("algebraic_family", "unknown")
                                non_deg_two_sided_families[fam] += 1
                                ckey_iso = qa.structure_signature.get("cayley_iso_key")
                                if ckey_iso is not None:
                                    unique_finite_cayley_keys.add(ckey_iso)

                        if qa.used_two_sided_resynthesis:
                            two_sided_resynth_count += 1
                        for ek in qa.elevated_law_kinds:
                            elevated_by_kind[ek] += 1
                            total_law_elevations += 1
                            s_elevations += 1
                            if qa.algebraic_laws[ek].raw_refutation_thm_name is not None:
                                raw_lean_refutations += 1
                            if qa.classification == "two_sided_quotient_algebra" and deg_cls == "certified_non_degenerate":
                                elev_non_deg_ts += 1
                                if ek == "assoc":
                                    assoc_elev_non_deg_ts += 1
                            elif qa.classification == "two_sided_quotient_algebra" and deg_cls == "right_projection":
                                elev_right_proj_ts += 1
                                if ek == "assoc":
                                    assoc_elev_right_proj_ts += 1
                            else:
                                elev_other += 1

                # 3. Evaluate Clean held-out equations (commit=True so independent CLI verifies 100%!)
                op_lemmas = [
                    lem
                    for lem in baseline_lemmas
                    if lem.schema_name == schema.name and op.name in str(lem.goal_ast)
                ]
                goals_clean_eval: list[dict[str, Any]] = []
                for eq in heldout_clean:
                    clean_total += 1
                    pf_b, _ = prove_equation_by_induction(
                        schema,
                        all_ops_map_schema,
                        eq.num_vars,
                        eq.lhs_sym,
                        eq.rhs_sym,
                        op_lemmas,
                        allow_induction=True,
                    )
                    if pf_b is not None:
                        res_b = client.check_decl(
                            prove_decl(f"MG.EvalClean.B_{eval_thm_id:06d}", eq.goal_ast, pf_b), commit=True
                        )
                        eval_thm_id += 1
                        if res_b.get("ok") and not res_b.get("used_axioms"):
                            eval_proofs_committed += 1
                        else:
                            pf_b = None

                    pf_c: Term | None = None
                    if concept is not None:
                        pf_c_cand, _ = prove_by_concept_rewriting(concept, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_c_cand is not None:
                            res_c = client.check_decl(
                                prove_decl(f"MG.EvalClean.C_{eval_thm_id:06d}", eq.goal_ast, pf_c_cand),
                                commit=True,
                            )
                            eval_thm_id += 1
                            if res_c.get("ok") and not res_c.get("used_axioms"):
                                pf_c = pf_c_cand
                                eval_proofs_committed += 1

                    pf_q: Term | None = None
                    if qa is not None:
                        pf_q_cand, _ = prove_by_quotient_lifting(qa, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_q_cand is not None:
                            res_q = client.check_decl(
                                prove_decl(f"MG.EvalClean.Q_{eval_thm_id:06d}", eq.goal_ast, pf_q_cand),
                                commit=True,
                            )
                            eval_thm_id += 1
                            if res_q.get("ok") and not res_q.get("used_axioms"):
                                pf_q = pf_q_cand
                                eval_proofs_committed += 1

                    if pf_b is not None:
                        clean_base_proved += 1
                    if pf_b is not None or pf_c is not None or pf_q is not None:
                        clean_aug_proved += 1
                    if pf_b is None and (pf_c is not None or pf_q is not None):
                        clean_cq_only += 1
                        deg_c = qa.degeneracy_certification.get("degeneracy_class") if qa is not None else None
                        if qa is not None and qa.classification == "two_sided_quotient_algebra":
                            if deg_c == "certified_non_degenerate":
                                clean_cq_only_non_deg_ts += 1
                            elif deg_c == "right_projection":
                                clean_cq_only_right_proj += 1
                        clean_cq_only_details.append(
                            {
                                "schema": schema.name,
                                "op": op.name,
                                "grammar": g_tag,
                                "concept_key": ckey,
                                "classification": qa.classification if qa else None,
                                "degeneracy_class": deg_c,
                                "concept_proved": pf_c is not None,
                                "quotient_proved": pf_q is not None,
                                "lhs": str(eq.lhs_sym),
                                "rhs": str(eq.rhs_sym),
                            }
                        )

                    goals_clean_eval.append(
                        {
                            "goal_ast": eq.goal_ast,
                            "baseline_proof_ast": pf_b,
                            "concept_proof_ast": pf_c,
                            "quotient_proof_ast": pf_q,
                        }
                    )

                # 4. Conditional quotient-lifted goals (STRICTLY SEPARATED from goals_clean_eval!)
                lifted_proved_here = 0
                lifted_base_here = 0
                lifted_total_here = 0
                if qa is not None and qa.elevated_law_kinds:
                    lifted_goals = generate_quotient_lifted_goals(qa)
                    lifted_total_here = len(lifted_goals)
                    quotient_lifted_total += lifted_total_here
                    ops_for_lg = {**all_ops_map_schema, qa.phi.name: qa.phi}
                    for lg in lifted_goals:
                        pf_ql, _ = prove_by_quotient_lifting(qa, lg.num_vars, lg.lhs_sym, lg.rhs_sym)
                        ql_ok = False
                        if pf_ql is not None:
                            res_ql = client.check_decl(
                                prove_decl(f"MG.EvalLifted.QL_{eval_thm_id:06d}", lg.goal_ast, pf_ql), commit=True
                            )
                            eval_thm_id += 1
                            ql_ok = bool(res_ql.get("ok") and not res_ql.get("used_axioms"))
                            if ql_ok:
                                eval_proofs_committed += 1
                        if ql_ok:
                            lifted_proved_here += 1
                            quotient_lifted_proved += 1

                        pf_bl, _ = prove_equation_by_induction(
                            schema, ops_for_lg, lg.num_vars, lg.lhs_sym, lg.rhs_sym, op_lemmas, allow_induction=True
                        )
                        bl_ok = False
                        if pf_bl is not None:
                            res_bl = client.check_decl(
                                prove_decl(f"MG.EvalLifted.QLB_{eval_thm_id:06d}", lg.goal_ast, pf_bl), commit=True
                            )
                            eval_thm_id += 1
                            bl_ok = bool(res_bl.get("ok") and not res_bl.get("used_axioms"))
                            if bl_ok:
                                eval_proofs_committed += 1
                        if bl_ok:
                            lifted_base_here += 1
                            quotient_lifted_baseline_proved += 1

                clean_op_records.append(
                    {
                        "op_key": f"{schema.name}:{op.name}",
                        "concept_key": ckey,
                        "goals": goals_clean_eval,
                    }
                )
                s_op_summaries.append(
                    {
                        "op_name": op.name,
                        "grammar": g_tag,
                        "concept_discovered": concept is not None,
                        "quotient_classification": qa.classification if qa is not None else None,
                        "property_statuses": qa.property_statuses if qa is not None else None,
                        "degeneracy_class": qa.degeneracy_certification.get("degeneracy_class") if qa is not None else None,
                        "is_certified_non_degenerate": qa.degeneracy_certification.get("is_certified_non_degenerate") if qa is not None else False,
                        "structure_signature": qa.structure_signature if qa is not None else None,
                        "elevated_laws": list(qa.elevated_law_kinds) if qa is not None else [],
                        "clean_heldout_count": len(heldout_clean),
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

        # Exact Connected-Component 0-1 Global MDL on CLEAN HELD-OUT ONLY!
        all_decls = build_decl_lookup(db)
        exact_global_mdl = compute_global_unified_mdl_and_pareto(
            clean_op_records, all_decls, global_shared_base, strict=True
        )

        # Independent Lean 4 CLI verification of ALL committed declarations (library + evaluation proofs!)
        exp = client.export_lean()
        lean_cli_ok = False
        lean_cli_msg = ""
        total_committed = len(all_decls) + eval_proofs_committed
        if exp.get("ok"):
            lean_file = out_dir / "v43_quotient_export.lean"
            lean_file.write_text(exp["source"], encoding="utf-8")
            lean_cli_ok, lean_cli_msg = verify_lean_file_cli(exp["source"])

    elapsed = time.perf_counter() - t_start
    summary: dict[str, Any] = {
        "version": "v4.3",
        "smoke": smoke,
        "schemas_planned": len(schema_bank),
        "schemas_completed": len(schema_results),
        "elapsed_sec": round(elapsed, 3),
        "lean_cli_verified": lean_cli_ok,
        "lean_cli_output": lean_cli_msg[:1000] if not lean_cli_ok else "ok",
        "reproducibility_manifest": {
            "git_commit": _git_commit_short(),
            "lean_version": "4.24.0",
            "foundation": "F1",
            "classical_axioms": [],
            "seed": 43,
            "max_schemas": max_schemas,
            "max_heldout_per_op": max_heldout_per_op,
            "time_budget_sec": time_budget_sec,
        },
        "cli_verification": {
            "library_decls_committed": len(all_decls),
            "eval_proofs_committed": eval_proofs_committed,
            "total_committed_decls": total_committed,
            "eval_proofs_included_in_cli_export": True,
        },
        "quotient_algebra_summary": {
            "total_binary_ops": total_binary_ops,
            "ops_by_grammar": dict(grammar_counts),
            "total_concepts": total_concepts,
            "total_quotient_algebras": total_quotients,
            "classifications": dict(classification_counts),
            "property_statuses": {k: dict(v) for k, v in prop_status_counts.items()},
            "all_degeneracy_counts": dict(all_deg_counts),
            "two_sided_degeneracy": dict(two_sided_deg_counts),
            "non_degenerate_two_sided_families": dict(non_deg_two_sided_families),
            "unique_finite_cayley_iso_classes_non_deg_two_sided": len(unique_finite_cayley_keys),
            "unique_finite_cayley_iso_keys": sorted(unique_finite_cayley_keys),
            "two_sided_resynthesis_count": two_sided_resynth_count,
            "total_law_elevations": total_law_elevations,
            "elevations_certified_non_deg_two_sided": elev_non_deg_ts,
            "assoc_elevations_certified_non_deg_two_sided": assoc_elev_non_deg_ts,
            "elevations_right_proj_two_sided": elev_right_proj_ts,
            "assoc_elevations_right_proj_two_sided": assoc_elev_right_proj_ts,
            "elevations_other": elev_other,
            "elevated_laws_by_kind": dict(elevated_by_kind),
            "raw_lean_refutations": raw_lean_refutations,
        },
        "clean_heldout_evaluation": {
            "total_clean_heldout": clean_total,
            "baseline_proved": clean_base_proved,
            "augmented_proved": clean_aug_proved,
            "cq_only_proved": clean_cq_only,
            "cq_only_non_deg_two_sided": clean_cq_only_non_deg_ts,
            "cq_only_right_proj": clean_cq_only_right_proj,
            "cq_only_details": clean_cq_only_details,
        },
        "conditional_lifted_evaluation": {
            "quotient_lifted_total": quotient_lifted_total,
            "quotient_lifted_proved": quotient_lifted_proved,
            "quotient_lifted_baseline_proved": quotient_lifted_baseline_proved,
        },
        "exact_global_mdl_clean_heldout": exact_global_mdl,
        "grammar_bias_analysis": {
            "total_ops": total_binary_ops,
            "ops_with_left_identity": ops_with_left_id,
            "ops_with_left_absorber": ops_with_left_abs,
        },
        "schemas": schema_results,
    }

    summary_path = out_dir / "quotient_mdl_v43_summary.json"
    summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    _write_markdown_report(summary, out_dir / "quotient_mdl_v43_report.md")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="MathGenesis v4.3 Audit-Rigorous Quotient & Exact MDL Runner")
    parser.add_argument("--max-schemas", type=int, default=36)
    parser.add_argument("--out-dir", type=str, default="runs/v43_quotient_and_mdl")
    parser.add_argument("--time-budget-sec", type=float, default=1200.0)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    max_s = 2 if args.smoke and args.max_schemas == 36 else args.max_schemas
    summary = run_experiment(
        max_schemas=max_s,
        out_dir=Path(args.out_dir),
        time_budget_sec=args.time_budget_sec,
        smoke=args.smoke,
    )
    qa = summary["quotient_algebra_summary"]
    ce = summary["clean_heldout_evaluation"]
    sg = summary["exact_global_mdl_clean_heldout"]["shared_goal_closure_mdl"]
    print(
        f"[v4.3] schemas={summary['schemas_completed']}/{summary['schemas_planned']} "
        f"ops={qa['total_binary_ops']} two_sided={qa['classifications'].get('two_sided_quotient_algebra', 0)} "
        f"cert_non_deg={qa['two_sided_degeneracy'].get('certified_non_degenerate', 0)} "
        f"clean_ho={ce['baseline_proved']}->{ce['augmented_proved']}/{ce['total_clean_heldout']} (+{ce['cq_only_proved']}) "
        f"exact_mdl={sg['global_optimized_concept']['total_mdl_ast']} (exact={sg['is_exact_global_opt']}) "
        f"cli={summary['lean_cli_verified']} eval_committed={summary['cli_verification']['eval_proofs_committed']} "
        f"elapsed={summary['elapsed_sec']}s"
    )
    if not summary["lean_cli_verified"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
