"""MathGenesis v4.1 Fix 1: Rigorous All-Ops Concept Invention Evaluation.

Addresses v4.0 External Review §2.4, §3.2, and §4.1:
  1. Exact Transitive Dependency-Closure MDL (§2.4):
     Computes Dep*(P) \\ shared_base_names recursively for every proof set.
     Enforces sanity invariant: if ConceptOnly proves 0 equations on an op,
     Concept+Fallback CANNOT beat baseline MDL.
  2. Unbiased All-Ops Evaluation Across 12 Schemas (§4.1):
     - Standard 6 Reality-C schemas: (0,1), (0,1,1), (0,1,1,1), (0,2), (0,1,2), (0,0,1)
     - Fresh 6 developer-isolated schemas deterministically sampled from
       sha256("v41_heldout_schemas_2026"), disjoint from the standard 6.
     - Frozen, pre-registered held-out bank (size 6-12, up to 20 eqs/op) generated
       for EVERY synthesized binary op BEFORE checking concept triggers.
     - Matched wall-clock budget (default 0.5s/equation) across all 4 strategies,
       recording exact wall time and Lean kernel call counts.
  3. Reverse-Direction Observational Equivalence Proofs in Zero-Axiom F1 (§3.2):
     Proves ∀ a b, (∀ y, f a y = f b y) -> phi a = phi b using T.rec.{1}
     constructor injectivity/disjointness + double induction (used_axioms == []).
  4. Independent Lean 4.24.0 CLI verification of all exported declarations.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, ast_size, prove_decl
from engine.concept_invention import (
    HeldOutEquation,
    InventedConcept,
    build_decl_lookup,
    build_shared_base_names,
    compute_transitive_dep_closure_mdl,
    detect_behavioral_partition,
    formalize_and_prove_concept,
    generate_heldout_equations,
    prove_by_concept_rewriting,
)
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    _build_eq_goal_ast,
    declare_infinite_schema,
    discover_infinite_theorems,
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers


STANDARD_6_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 1, 1),
    (0, 1, 1, 1),
    (0, 2),
    (0, 1, 2),
    (0, 0, 1),
]


def generate_fresh_heldout_schemas(
    *,
    seed_str: str = "v41_heldout_schemas_2026",
    count: int = 6,
    exclude: set[tuple[int, ...]] | None = None,
) -> list[tuple[int, ...]]:
    """Deterministically generate ``count`` fresh canonical inductive schemas from ``seed_str``.

    Arities in {0, 1, 2}, 2-4 constructors, at least one nullary (0) and at least one
    recursive (>= 1), strictly disjoint from ``exclude`` (defaults to ``STANDARD_6_SCHEMAS``).
    """
    excluded = set(STANDARD_6_SCHEMAS) if exclude is None else set(exclude)
    candidates: list[tuple[int, ...]] = []
    for k in range(2, 5):
        for sig in combinations_with_replacement((0, 1, 2), k):
            if 0 in sig and any(a >= 1 for a in sig) and sig not in excluded:
                candidates.append(sig)
    candidates.sort(
        key=lambda s: hashlib.sha256(f"{seed_str}:{s}".encode("utf-8")).hexdigest()
    )
    return candidates[:count]


def _evaluate_op_all_strategies(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    concept: InventedConcept | None,
    baseline_lemmas: list[ProvedEquation],
    heldout_eqs: list[HeldOutEquation],
    *,
    per_eq_budget_sec: float = 0.5,
    start_eval_thm_id: int = 1,
) -> dict[str, Any]:
    """Evaluate all 4 strategies on a single binary op under matched wall-clock budgets
    and compute exact transitive dependency-closure MDL.
    """
    ops_base = {op.name: op}
    ops_with_phi = (
        {op.name: op, concept.phi.name: concept.phi} if concept is not None else ops_base
    )
    op_baseline_lemmas = [
        lem
        for lem in baseline_lemmas
        if lem.schema_name == schema.name and op.name in str(lem.goal_ast)
    ]

    next_id = start_eval_thm_id
    solve_ind = 0
    solve_lem = 0
    solve_con = 0
    solve_cplus = 0

    wall_ind = 0.0
    wall_lem = 0.0
    wall_con = 0.0
    wall_cplus = 0.0

    calls_ind = 0
    calls_lem = 0
    calls_con = 0
    calls_cplus = 0

    timeouts = {"ind": 0, "lem": 0, "con": 0, "cplus": 0}

    baseline_proof_decls: list[tuple[Term, Term]] = []
    concept_fallback_proof_decls: list[tuple[Term, Term]] = []
    ind_shared_proof_decls: list[tuple[Term, Term]] = []
    concept_shared_ind_proof_decls: list[tuple[Term, Term]] = []
    ind_proof_ast_shared = 0
    con_proof_ast_shared = 0

    for eq in heldout_eqs:
        # A. Structural Induction Only
        t0 = time.perf_counter()
        pf_a, _ = prove_equation_by_induction(
            schema, ops_base, eq.num_vars, eq.lhs_sym, eq.rhs_sym, [], allow_induction=True
        )
        ok_a = False
        sz_a: int | None = None
        if pf_a is not None:
            calls_ind += 1
            res_a = client.check_decl(
                prove_decl(f"MG.Eval.Ind_{next_id:05d}", eq.goal_ast, pf_a), commit=False
            )
            dt_a = time.perf_counter() - t0
            if dt_a <= per_eq_budget_sec and res_a.get("ok") and not res_a.get("used_axioms"):
                ok_a = True
                sz_a = ast_size(pf_a)
                solve_ind += 1
            elif dt_a > per_eq_budget_sec:
                timeouts["ind"] += 1
        else:
            dt_a = time.perf_counter() - t0
            if dt_a > per_eq_budget_sec:
                timeouts["ind"] += 1
        wall_ind += dt_a

        # B. Concrete Lemmas + Induction
        t0 = time.perf_counter()
        pf_b, _ = prove_equation_by_induction(
            schema,
            ops_base,
            eq.num_vars,
            eq.lhs_sym,
            eq.rhs_sym,
            op_baseline_lemmas,
            allow_induction=True,
        )
        ok_b = False
        sz_b: int | None = None
        if pf_b is not None:
            calls_lem += 1
            res_b = client.check_decl(
                prove_decl(f"MG.Eval.Lem_{next_id:05d}", eq.goal_ast, pf_b), commit=False
            )
            dt_b = time.perf_counter() - t0
            if dt_b <= per_eq_budget_sec and res_b.get("ok") and not res_b.get("used_axioms"):
                ok_b = True
                sz_b = ast_size(pf_b)
                solve_lem += 1
            elif dt_b > per_eq_budget_sec:
                timeouts["lem"] += 1
        else:
            dt_b = time.perf_counter() - t0
            if dt_b > per_eq_budget_sec:
                timeouts["lem"] += 1
        wall_lem += dt_b

        # C. Invented Concept (Induction-Free Rewriting)
        ok_c = False
        sz_c: int | None = None
        pf_c: Term | None = None
        t0 = time.perf_counter()
        if concept is not None:
            pf_c, _ = prove_by_concept_rewriting(concept, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
            if pf_c is not None:
                calls_con += 1
                thm_c_name = f"MG.ConceptEval.{concept.concept_id:03d}_{next_id:05d}"
                res_c = client.check_decl(
                    prove_decl(thm_c_name, eq.goal_ast, pf_c), commit=True
                )
                dt_c = time.perf_counter() - t0
                if dt_c <= per_eq_budget_sec and res_c.get("ok") and not res_c.get("used_axioms"):
                    db.record_declaration(
                        "theorem",
                        thm_c_name,
                        eq.goal_ast,
                        value_ast=pf_c,
                        used_axioms=[],
                        origin="abstraction",
                    )
                    ok_c = True
                    sz_c = ast_size(pf_c)
                    solve_con += 1
                    next_id += 1
                elif dt_c > per_eq_budget_sec:
                    timeouts["con"] += 1
            else:
                dt_c = time.perf_counter() - t0
                if dt_c > per_eq_budget_sec:
                    timeouts["con"] += 1
        else:
            dt_c = time.perf_counter() - t0
        wall_con += dt_c

        # D. Concept + Fallback Induction (matched budget including C's attempt)
        t0_cp = time.perf_counter()
        ok_cp = ok_c
        dt_cp = dt_c
        if not ok_cp:
            rem_budget = per_eq_budget_sec - dt_c
            if rem_budget > 0.0:
                if concept is not None:
                    pf_cp, _ = prove_equation_by_induction(
                        schema,
                        ops_with_phi,
                        eq.num_vars,
                        eq.lhs_sym,
                        eq.rhs_sym,
                        list(concept.proved_equations) + op_baseline_lemmas,
                        allow_induction=True,
                    )
                    if pf_cp is not None:
                        calls_cplus += 1
                        res_cp = client.check_decl(
                            prove_decl(f"MG.Eval.CPlus_{next_id:05d}", eq.goal_ast, pf_cp),
                            commit=False,
                        )
                        dt_cp = dt_c + (time.perf_counter() - t0_cp)
                        if dt_cp <= per_eq_budget_sec and res_cp.get("ok") and not res_cp.get("used_axioms"):
                            ok_cp = True
                        elif dt_cp > per_eq_budget_sec:
                            timeouts["cplus"] += 1
                    else:
                        dt_cp = dt_c + (time.perf_counter() - t0_cp)
                else:
                    # No concept formalized: Concept+Fallback reduces to ConcreteLemmas
                    ok_cp = ok_b
                    dt_cp = dt_b
                    calls_cplus += 1 if pf_b is not None else 0
            else:
                timeouts["cplus"] += 1
        else:
            calls_cplus += 1
        wall_cplus += dt_cp
        if ok_cp:
            solve_cplus += 1

        # Proof declaration accounting for exact transitive dependency-closure MDL
        if ok_a and sz_a is not None and pf_a is not None and ok_c and sz_c is not None and pf_c is not None:
            ind_proof_ast_shared += sz_a
            con_proof_ast_shared += sz_c
            ind_shared_proof_decls.append((eq.goal_ast, pf_a))
            concept_shared_ind_proof_decls.append((eq.goal_ast, pf_c))

        if ok_b and sz_b is not None and pf_b is not None:
            baseline_proof_decls.append((eq.goal_ast, pf_b))
            if ok_c and sz_c is not None and pf_c is not None and sz_c <= sz_b:
                concept_fallback_proof_decls.append((eq.goal_ast, pf_c))
            else:
                concept_fallback_proof_decls.append((eq.goal_ast, pf_b))

    # Exact Transitive Dependency-Closure MDL
    all_decls_lookup = build_decl_lookup(db)
    shared_base = build_shared_base_names(schema, op, db)
    dep_baseline = compute_transitive_dep_closure_mdl(
        baseline_proof_decls, all_decls_lookup, shared_base
    )
    dep_concept_fallback = compute_transitive_dep_closure_mdl(
        concept_fallback_proof_decls, all_decls_lookup, shared_base
    )
    dep_ind_shared = compute_transitive_dep_closure_mdl(
        ind_shared_proof_decls, all_decls_lookup, shared_base
    )
    dep_con_shared = compute_transitive_dep_closure_mdl(
        concept_shared_ind_proof_decls, all_decls_lookup, shared_base
    )

    # Sanity invariant: 0 concept proofs => Concept+Fallback CANNOT beat baseline MDL
    if solve_con == 0:
        assert dep_concept_fallback["total_mdl_ast"] >= dep_baseline["total_mdl_ast"], (
            f"MDL sanity invariant violated on {op.name}: "
            f"concept_fallback={dep_concept_fallback['total_mdl_ast']} < baseline={dep_baseline['total_mdl_ast']}"
        )

    n_eqs = len(heldout_eqs)
    net_mdl_delta = dep_baseline["total_mdl_ast"] - dep_concept_fallback["total_mdl_ast"]
    net_mdl_vs_ind_shared = dep_ind_shared["total_mdl_ast"] - dep_con_shared["total_mdl_ast"]

    return {
        "schema": schema.name,
        "arity_sig": list(schema.arity_sig),
        "op_name": op.name,
        "op_branches": [str(b) for b in op.branch_templates],
        "has_concept_with_congruence": concept is not None,
        "concept_id": concept.concept_id if concept is not None else None,
        "concept_side": concept.side if concept is not None else None,
        "phi_name": concept.phi.name if concept is not None else None,
        "phi_branches": [str(b) for b in concept.phi.branch_templates] if concept is not None else None,
        "proved_laws": sorted(concept.laws.keys()) if concept is not None else [],
        "has_rev_equiv": ("rev_equiv" in concept.laws) if concept is not None else False,
        "heldout_total": n_eqs,
        "solve_ind_only": solve_ind,
        "solve_concrete_lemmas": solve_lem,
        "solve_concept_only": solve_con,
        "solve_concept_plus_fallback": solve_cplus,
        "wall_sec": {
            "ind_only": round(wall_ind, 4),
            "concrete_lemmas": round(wall_lem, 4),
            "concept_only": round(wall_con, 4),
            "concept_plus_fallback": round(wall_cplus, 4),
        },
        "lean_calls": {
            "ind_only": calls_ind,
            "concrete_lemmas": calls_lem,
            "concept_only": calls_con,
            "concept_plus_fallback": calls_cplus,
        },
        "timeouts": timeouts,
        "shared_vs_ind_count": len(ind_shared_proof_decls),
        "gross_proof_ast_ind_shared": ind_proof_ast_shared,
        "gross_proof_ast_concept_shared_ind": con_proof_ast_shared,
        "gross_savings_vs_ind_only_ast": ind_proof_ast_shared - con_proof_ast_shared,
        "dep_closure_baseline": dep_baseline,
        "dep_closure_concept_fallback": dep_concept_fallback,
        "dep_closure_ind_shared": dep_ind_shared,
        "dep_closure_concept_shared_ind": dep_con_shared,
        "net_mdl_delta_ast": net_mdl_delta,
        "net_mdl_vs_ind_shared_ast": net_mdl_vs_ind_shared,
        "next_eval_thm_id": next_id,
    }


def _aggregate_op_slice(rows: list[dict[str, Any]]) -> dict[str, Any]:
    n_ops = len(rows)
    h_tot = sum(r["heldout_total"] for r in rows)
    s_ind = sum(r["solve_ind_only"] for r in rows)
    s_lem = sum(r["solve_concrete_lemmas"] for r in rows)
    s_con = sum(r["solve_concept_only"] for r in rows)
    s_cp = sum(r["solve_concept_plus_fallback"] for r in rows)

    base_mdl = sum(r["dep_closure_baseline"]["total_mdl_ast"] for r in rows)
    cf_mdl = sum(r["dep_closure_concept_fallback"]["total_mdl_ast"] for r in rows)
    base_dep = sum(r["dep_closure_baseline"]["dep_closure_ast"] for r in rows)
    cf_dep = sum(r["dep_closure_concept_fallback"]["dep_closure_ast"] for r in rows)

    ind_sh_mdl = sum(r["dep_closure_ind_shared"]["total_mdl_ast"] for r in rows)
    con_sh_mdl = sum(r["dep_closure_concept_shared_ind"]["total_mdl_ast"] for r in rows)

    return {
        "num_ops": n_ops,
        "heldout_total": h_tot,
        "solve_ind_only": s_ind,
        "solve_concrete_lemmas": s_lem,
        "solve_concept_only": s_con,
        "solve_concept_plus_fallback": s_cp,
        "solve_rate_ind_only": round(s_ind / h_tot, 4) if h_tot else 0.0,
        "solve_rate_concrete_lemmas": round(s_lem / h_tot, 4) if h_tot else 0.0,
        "solve_rate_concept_only": round(s_con / h_tot, 4) if h_tot else 0.0,
        "solve_rate_concept_plus_fallback": round(s_cp / h_tot, 4) if h_tot else 0.0,
        "wall_sec": {
            k: round(sum(r["wall_sec"][k] for r in rows), 4)
            for k in ("ind_only", "concrete_lemmas", "concept_only", "concept_plus_fallback")
        },
        "lean_calls": {
            k: sum(r["lean_calls"][k] for r in rows)
            for k in ("ind_only", "concrete_lemmas", "concept_only", "concept_plus_fallback")
        },
        "dep_closure_baseline_total_ast": base_mdl,
        "dep_closure_baseline_deps_ast": base_dep,
        "dep_closure_concept_fallback_total_ast": cf_mdl,
        "dep_closure_concept_fallback_deps_ast": cf_dep,
        "net_mdl_delta_ast": base_mdl - cf_mdl,
        "ops_positive_net_mdl": sum(1 for r in rows if r["net_mdl_delta_ast"] > 0),
        "ops_zero_net_mdl": sum(1 for r in rows if r["net_mdl_delta_ast"] == 0),
        "ops_negative_net_mdl": sum(1 for r in rows if r["net_mdl_delta_ast"] < 0),
        "shared_vs_ind_equations": sum(r["shared_vs_ind_count"] for r in rows),
        "dep_closure_ind_shared_total_ast": ind_sh_mdl,
        "dep_closure_concept_shared_ind_total_ast": con_sh_mdl,
        "net_mdl_vs_ind_shared_ast": ind_sh_mdl - con_sh_mdl,
    }


def _render_report(summary: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("# MathGenesis v4.1 Fix 1: Concept Invention Rigor & Honest MDL Report\n")
    lines.append(f"- **Foundation**: `F1` (zero classical axioms, `any_axioms = {summary['any_axioms']}`)")
    lines.append(f"- **Independent Lean 4.24.0 CLI Verification**: `cli_verified = {summary['cli_verified']}`")
    lines.append(f"- **Falsification Check**: `false_tested = {summary['false_tested']}`, `false_accepted = {summary['false_accepted']}`")
    lines.append(f"- **Per-Equation Wall-Clock Budget**: `{summary['per_eq_budget_sec']}s` (matched across all 4 strategies)")
    lines.append(f"- **Elapsed Time**: `{summary['elapsed_sec']:.2f}s`")
    lines.append(f"- **Standard 6 Schemas**: `{summary['standard_6_schemas']}`")
    lines.append(f"- **Fresh 6 Schemas** (`sha256('v41_heldout_schemas_2026')`): `{summary['fresh_6_schemas']}`")
    lines.append(f"- **Total Binary Ops Evaluated (100% unbiased)**: `{summary['total_binary_ops']}`")
    lines.append(
        f"- **Concepts Formalized (with Congruence)**: `{summary['total_concepts_with_congruence']}` "
        f"(Full Bidirectional `RevEquiv`: `{summary['total_concepts_bidirectional']}`, "
        f"Forward-Only: `{summary['total_concepts_forward_only']}`)\n"
    )

    lines.append("## Unbiased All-Ops vs Triggered-Ops Solve Rates & Exact Dep-Closure MDL\n")
    lines.append(
        "| Slice | Ops | HeldOut | IndOnly | ConcreteLemmas | ConceptOnly | Concept+Fallback | Base DepMDL | C+FB DepMDL | Net MDL Delta (+=win) | +/0/- Ops |"
    )
    lines.append("|---|---|---|---|---|---|---|---|---|---|---|")
    for label, key in [
        ("ALL 12 Schemas (All Ops)", "all_12_all_ops"),
        ("ALL 12 Schemas (Triggered Ops)", "all_12_triggered_ops"),
        ("Standard 6 (All Ops)", "standard_6_all_ops"),
        ("Standard 6 (Triggered Ops)", "standard_6_triggered_ops"),
        ("Fresh 6 (All Ops)", "fresh_6_all_ops"),
        ("Fresh 6 (Triggered Ops)", "fresh_6_triggered_ops"),
    ]:
        s = summary["slices"][key]
        lines.append(
            f"| {label} | {s['num_ops']} | {s['heldout_total']} | "
            f"{s['solve_ind_only']} ({s['solve_rate_ind_only']*100:.1f}%) | "
            f"{s['solve_concrete_lemmas']} ({s['solve_rate_concrete_lemmas']*100:.1f}%) | "
            f"{s['solve_concept_only']} ({s['solve_rate_concept_only']*100:.1f}%) | "
            f"{s['solve_concept_plus_fallback']} ({s['solve_rate_concept_plus_fallback']*100:.1f}%) | "
            f"{s['dep_closure_baseline_total_ast']} | {s['dep_closure_concept_fallback_total_ast']} | "
            f"{s['net_mdl_delta_ast']} | "
            f"{s['ops_positive_net_mdl']}/{s['ops_zero_net_mdl']}/{s['ops_negative_net_mdl']} |"
        )
    lines.append("")

    lines.append("## Matched Budget Efficiency (ALL 12 Schemas, All Ops)\n")
    a = summary["slices"]["all_12_all_ops"]
    lines.append("| Strategy | Solved / Total | Total Wall Time (s) | Lean Kernel Calls |")
    lines.append("|---|---|---|---|")
    for name, k, sk in [
        ("Structural Induction Only", "ind_only", "solve_ind_only"),
        ("Concrete Lemmas + Induction", "concrete_lemmas", "solve_concrete_lemmas"),
        ("Invented Concept Only (Induction-Free)", "concept_only", "solve_concept_only"),
        ("Invented Concept + Fallback", "concept_plus_fallback", "solve_concept_plus_fallback"),
    ]:
        lines.append(f"| {name} | {a[sk]} / {a['heldout_total']} | {a['wall_sec'][k]:.3f} | {a['lean_calls'][k]} |")
    lines.append("")

    lines.append("## Reverse-Direction Observational Equivalence (`RevEquiv`) in Zero-Axiom F1\n")
    rv = summary["reverse_equivalence"]
    lines.append(f"- **Total Concepts with Congruence**: `{rv['total_with_congruence']}`")
    lines.append(f"- **Full Bidirectional (`Cong` + `RevEquiv`, zero axioms)**: `{rv['total_bidirectional']}` (Standard 6: `{rv['standard_6_bidirectional']}/{rv['standard_6_with_congruence']}`, Fresh 6: `{rv['fresh_6_bidirectional']}/{rv['fresh_6_with_congruence']}`)")
    lines.append(f"- **Forward-Only (`Cong` without `RevEquiv`)**: `{rv['total_forward_only']}`")
    cs = summary.get("case_study_011")
    if cs is not None:
        lines.append(
            f"- **Spotlight `(0, 1, 1)` `N_2` (`{cs['op_name']}`)**: "
            f"`has_rev_equiv = {cs['has_rev_equiv']}`, laws = `{cs['proved_laws']}`, "
            f"IndOnly = `{cs['solve_ind_only']}/{cs['heldout_total']}`, "
            f"Lemmas = `{cs['solve_concrete_lemmas']}/{cs['heldout_total']}`, "
            f"ConceptOnly = `{cs['solve_concept_only']}/{cs['heldout_total']}`, "
            f"Base DepMDL = `{cs['dep_closure_baseline']['total_mdl_ast']}`, "
            f"C+FB DepMDL = `{cs['dep_closure_concept_fallback']['total_mdl_ast']}`, "
            f"Net MDL Delta = `{cs['net_mdl_delta_ast']}`.\n"
        )

    return "\n".join(lines) + "\n"


def run_v41_concept_rigor(
    *,
    max_binary_per_schema: int = 8,
    max_heldout_per_op: int = 20,
    per_eq_budget_sec: float = 0.5,
    out_dir: Path | None = None,
    verify_cli: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    fresh_6 = generate_fresh_heldout_schemas()
    all_schemas: list[tuple[str, tuple[int, ...]]] = [
        ("standard_6", s) for s in STANDARD_6_SCHEMAS
    ] + [("fresh_6", s) for s in fresh_6]

    out_path = out_dir if out_dir is not None else (ROOT / "runs" / "v41_concept_rigor")
    out_path.mkdir(parents=True, exist_ok=True)
    db_path = out_path / "v41_concept_rigor.db"
    if db_path.exists():
        db_path.unlink()

    all_op_evals: list[dict[str, Any]] = []
    all_concepts_meta: list[dict[str, Any]] = []
    case_study_011: dict[str, Any] | None = None
    false_tested = 0
    false_accepted = 0

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        init_res = client.init("F1", classical_axioms=[])
        assert init_res.get("ok"), init_res
        db.create_run(
            "v41_concept_rigor",
            "F1",
            classical_axioms=[],
            seed=42,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)

        next_op_id = 1
        next_thm_id = 1
        next_concept_id = 1
        next_eval_thm_id = 1

        for s_idx, (split_name, sig) in enumerate(all_schemas, 1):
            schema = declare_infinite_schema(
                client, db, name=f"MG.Type.{s_idx:04d}", arity_sig=sig
            )
            ops = synthesize_grammar_ops(
                client,
                db,
                schema,
                max_unary=2,
                max_binary=max_binary_per_schema,
                start_op_id=next_op_id,
            )
            next_op_id += len(ops) + 1
            bops = [o for o in ops if o.arity == 2]

            baseline_proved, _ = discover_infinite_theorems(
                client,
                db,
                schema,
                bops,
                max_rounds=2,
                start_thm_id=next_thm_id,
                allow_induction=True,
                allow_lemma_reuse=True,
                allow_auto_lemmas=True,
                max_auto_lemmas=8,
            )
            next_thm_id += len(baseline_proved) + 1
            baseline_keys = {(eq.num_vars, eq.lhs_sym, eq.rhs_sym) for eq in baseline_proved}

            # 1. Pre-register frozen held-out bank for EVERY binary op BEFORE trigger check
            frozen_banks: dict[str, list[HeldOutEquation]] = {}
            for op in bops:
                frozen_banks[op.name] = generate_heldout_equations(
                    schema,
                    op,
                    exclude_keys=baseline_keys,
                    min_total_size=6,
                    max_total_size=12,
                    max_term_size=7,
                    max_equations=max_heldout_per_op,
                )

            # 2. Run concept invention + unbiased all-ops evaluation
            for op in bops:
                part_l = detect_behavioral_partition(
                    schema, op, side="left", max_depth=3, max_samples=12
                )
                part_r = detect_behavioral_partition(
                    schema, op, side="right", max_depth=3, max_samples=12
                )

                selected_concept: InventedConcept | None = None
                for part in (part_l, part_r):
                    if not part.triggered:
                        continue
                    concept = formalize_and_prove_concept(
                        client, db, schema, op, part, concept_id=next_concept_id
                    )
                    if concept is None:
                        continue
                    next_concept_id += 1
                    has_cong = ("cong_left" in concept.laws) or ("cong_right" in concept.laws)
                    has_rev = "rev_equiv" in concept.laws
                    all_concepts_meta.append(
                        {
                            "concept_id": concept.concept_id,
                            "split": split_name,
                            "schema": schema.name,
                            "arity_sig": list(sig),
                            "op_name": op.name,
                            "side": part.side,
                            "has_congruence": has_cong,
                            "has_rev_equiv": has_rev,
                            "laws": sorted(concept.laws.keys()),
                        }
                    )
                    if has_cong and selected_concept is None:
                        selected_concept = concept

                ev = _evaluate_op_all_strategies(
                    client,
                    db,
                    schema,
                    op,
                    selected_concept,
                    baseline_proved,
                    frozen_banks[op.name],
                    per_eq_budget_sec=per_eq_budget_sec,
                    start_eval_thm_id=next_eval_thm_id,
                )
                ev["split"] = split_name
                next_eval_thm_id = ev["next_eval_thm_id"]
                all_op_evals.append(ev)

                if sig == (0, 1, 1) and op.branch_templates == (
                    ("var", "y"),
                    ("var", "ih0"),
                    ("ctor", 1, (("var", "ih0"),)),
                ):
                    case_study_011 = ev

                # Falsification check on formalized concepts
                if selected_concept is not None:
                    v0, v1 = ("var", "v0"), ("var", "v1")
                    for f_lhs, f_rhs in [
                        (("op", op.name, (v0, v1)), ("op", op.name, (v1, v0))),
                        (("op", op.name, (v0, v1)), v0),
                    ]:
                        false_tested += 1
                        f_pf, _ = prove_by_concept_rewriting(selected_concept, 2, f_lhs, f_rhs)
                        if f_pf is not None:
                            f_goal = _build_eq_goal_ast(schema, 2, f_lhs, f_rhs)
                            f_res = client.check_decl(
                                prove_decl(f"MG.FalseCheck.{false_tested:05d}", f_goal, f_pf),
                                commit=False,
                            )
                            if f_res.get("ok"):
                                false_accepted += 1

        decls = db.list_declarations()
        any_axioms = any(bool(d.get("used_axioms")) for d in decls)
        total_decls = len(decls)

        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_source = exp["source"]
        (out_path / "exported.lean").write_text(lean_source, encoding="utf-8")
        cli_ok = False
        cli_output = ""
        if verify_cli:
            cli_ok, cli_output = verify_lean_file_cli(lean_source, timeout=180.0)

    std_all = [r for r in all_op_evals if r["split"] == "standard_6"]
    std_trig = [r for r in std_all if r["has_concept_with_congruence"]]
    fr_all = [r for r in all_op_evals if r["split"] == "fresh_6"]
    fr_trig = [r for r in fr_all if r["has_concept_with_congruence"]]
    all_trig = [r for r in all_op_evals if r["has_concept_with_congruence"]]

    cong_concepts = [c for c in all_concepts_meta if c["has_congruence"]]
    bidir_concepts = [c for c in cong_concepts if c["has_rev_equiv"]]
    std_cong = [c for c in cong_concepts if c["split"] == "standard_6"]
    std_bidir = [c for c in std_cong if c["has_rev_equiv"]]
    fr_cong = [c for c in cong_concepts if c["split"] == "fresh_6"]
    fr_bidir = [c for c in fr_cong if c["has_rev_equiv"]]

    summary: dict[str, Any] = {
        "experiment": "v41_concept_rigor",
        "foundation": "F1",
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_output": cli_output[:2000],
        "total_declarations_in_db": total_decls,
        "false_tested": false_tested,
        "false_accepted": false_accepted,
        "per_eq_budget_sec": per_eq_budget_sec,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "standard_6_schemas": [list(s) for s in STANDARD_6_SCHEMAS],
        "fresh_6_schemas": [list(s) for s in fresh_6],
        "total_binary_ops": len(all_op_evals),
        "total_concepts_formalized": len(all_concepts_meta),
        "total_concepts_with_congruence": len(cong_concepts),
        "total_concepts_bidirectional": len(bidir_concepts),
        "total_concepts_forward_only": len(cong_concepts) - len(bidir_concepts),
        "reverse_equivalence": {
            "total_with_congruence": len(cong_concepts),
            "total_bidirectional": len(bidir_concepts),
            "total_forward_only": len(cong_concepts) - len(bidir_concepts),
            "standard_6_with_congruence": len(std_cong),
            "standard_6_bidirectional": len(std_bidir),
            "fresh_6_with_congruence": len(fr_cong),
            "fresh_6_bidirectional": len(fr_bidir),
        },
        "slices": {
            "all_12_all_ops": _aggregate_op_slice(all_op_evals),
            "all_12_triggered_ops": _aggregate_op_slice(all_trig),
            "standard_6_all_ops": _aggregate_op_slice(std_all),
            "standard_6_triggered_ops": _aggregate_op_slice(std_trig),
            "fresh_6_all_ops": _aggregate_op_slice(fr_all),
            "fresh_6_triggered_ops": _aggregate_op_slice(fr_trig),
        },
        "case_study_011": case_study_011,
        "concepts": all_concepts_meta,
        "op_evaluations": all_op_evals,
    }

    (out_path / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (out_path / "report.md").write_text(_render_report(summary), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="MathGenesis v4.1 Fix 1 Concept Rigor Runner")
    parser.add_argument("--max-binary", type=int, default=8)
    parser.add_argument("--max-heldout", type=int, default=20)
    parser.add_argument("--budget-sec", type=float, default=0.5)
    parser.add_argument("--no-cli", action="store_true")
    args = parser.parse_args()

    summary = run_v41_concept_rigor(
        max_binary_per_schema=args.max_binary,
        max_heldout_per_op=args.max_heldout,
        per_eq_budget_sec=args.budget_sec,
        verify_cli=not args.no_cli,
    )
    print(json.dumps({
        "elapsed_sec": summary["elapsed_sec"],
        "any_axioms": summary["any_axioms"],
        "cli_verified": summary["cli_verified"],
        "false_accepted": summary["false_accepted"],
        "fresh_6_schemas": summary["fresh_6_schemas"],
        "total_binary_ops": summary["total_binary_ops"],
        "reverse_equivalence": summary["reverse_equivalence"],
        "slices": summary["slices"],
    }, indent=2))


if __name__ == "__main__":
    main()
