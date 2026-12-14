r"""MathGenesis v4.3 Phase B: Fair Q0–Q4 Quotient Discovery Ablation Study.

Compares 5 concept/quotient generation strategies under IDENTICAL:
  - Inductive schemas & binary ops (standard 6 + fresh 12 = 18 schemas)
  - Candidate normalizer syntax space (`_candidate_phi_branch_options`)
  - Per-op candidate evaluation budget (`max_candidates = 1000`)
  - Zero-leakage Clean held-out equation bank (`exclude_keys = collect_lemma_exclude_keys(baseline_lemmas)`)
  - Downstream zero-axiom Lean 4 certification (`discover_quotient_algebra`) & Exact 0-1 Global MDL

Conditions:
  Q0: No quotient / baseline induction only
  Q1: Trivial normalizers (constant `phi(x) = c0` or identity `phi(x) = x`)
  Q2: Random normalizer sampling from the exact same recursor syntax space (seeded)
  Q3: Direct idempotent + congruence enumeration (strong baseline WITHOUT behavioral partition)
  Q4: MathGenesis observational behavioral partition-guided normalizer synthesis

3 Evaluation Axes:
  Axis 1: Formally certified non-degenerate two-sided quotient algebras, algebraic families, & search cost
  Axis 2: Law Elevations on certified non-degenerate two-sided quotients (vs degenerate)
  Axis 3: Clean zero-leakage held-out provability & Exact Connected-Component 0-1 Global MDL

Usage:
  Smoke (2 schemas):
    uv run python experiments/run_v43_q0_q4_ablation.py --smoke --out-dir runs/v43_smoke_q0_q4
  Full (18 schemas):
    uv run python experiments/run_v43_q0_q4_ablation.py --max-schemas 18 --out-dir runs/v43_q0_q4_ablation
"""
from __future__ import annotations

import argparse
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

from engine.ast_types import Term, arrow, ast_size, const, define_decl, prove_decl
from engine.concept_invention import (
    BehavioralPartition,
    ConceptLaw,
    InventedConcept,
    _candidate_phi_branch_options,
    _sample_check_eq,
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
    _build_eq_goal_ast,
    _build_recursor_op_ast,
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
    prove_by_quotient_lifting,
)
from engine.relation_engine import ensure_f1_eq_helpers
from experiments.run_v42_quotient_and_mdl import (
    _synthesize_extra_grammar_ops,
    build_schema_bank,
)


def _passes_non_id_idem_and_cong(
    schema: InfiniteSchema,
    op: RecursiveOp,
    branches: tuple[SymTerm, ...],
    samples: tuple[SymTerm, ...],
    extra_ops: dict[str, RecursiveOp],
    *,
    require_non_identity: bool = True,
    require_non_constant: bool = True,
) -> tuple[bool, str]:
    """Check if candidate phi branches are (optionally non-identity & non-constant),
    sample-idempotent, and sample-congruent (two-sided). Returns (ok, kind).
    """
    tmp_name = f"__cand_phi_{schema.name}"
    tmp_phi = RecursiveOp(tmp_name, schema.name, 1, branches, const(tmp_name))
    omap = {**extra_ops, op.name: op, tmp_name: tmp_phi}
    probe = samples[: min(len(samples), 8)]

    phi_vals = {s: _sym_reduce(("op", tmp_name, (s,)), omap) for s in probe}
    if require_non_identity and all(phi_vals[s] == s for s in probe):
        return False, "identity"
    if require_non_constant and len(set(phi_vals.values())) < 2:
        return False, "constant"

    # Idempotence on probe
    for s in probe:
        if _sym_reduce(("op", tmp_name, (phi_vals[s],)), omap) != phi_vals[s]:
            return False, "not_idem"

    # Two-sided congruence on probe[:6]
    p6 = probe[: min(len(probe), 6)]
    cong2 = True
    for x in p6:
        px = phi_vals[x]
        for y in p6:
            py = phi_vals[y]
            lhs = _sym_reduce(("op", tmp_name, (("op", op.name, (px, py)),)), omap)
            rhs = _sym_reduce(("op", tmp_name, (("op", op.name, (x, y)),)), omap)
            if lhs != rhs:
                cong2 = False
                break
        if not cong2:
            break
    if cong2:
        return True, "cong2"

    return False, "no_cong2"


def _select_phi_for_condition(
    cond: str,
    schema: InfiniteSchema,
    op: RecursiveOp,
    samples: tuple[SymTerm, ...],
    extra_ops: dict[str, RecursiveOp],
    *,
    max_candidates: int = 1000,
    rng: random.Random,
) -> tuple[tuple[SymTerm, ...] | None, int]:
    """Select candidate phi branches for Q1 / Q2 / Q3 under the same candidate budget.
    Returns (branches_or_None, candidates_tested).
    """
    if cond == "Q1":
        # Trivial normalizers: constant c0 (always idempotent & two-sided congruent!)
        base_idx = next((i for i, a in enumerate(schema.arity_sig) if a == 0), 0)
        const_branches = tuple(("ctor", base_idx, ()) for _ in schema.arity_sig)
        return const_branches, 1

    opts = _candidate_phi_branch_options(schema)
    if cond == "Q3":
        # Strong baseline: direct deterministic enumeration over the EXACT same syntax space
        tested = 0
        for combo in product(*opts):
            if tested >= max_candidates:
                break
            tested += 1
            ok, _ = _passes_non_id_idem_and_cong(schema, op, combo, samples, extra_ops, require_non_identity=True)
            if ok:
                return combo, tested
        return None, tested

    if cond == "Q2":
        # Random sampling from the EXACT same syntax space with the same candidate budget
        tested = 0
        for _ in range(max_candidates):
            combo = tuple(rng.choice(o_list) for o_list in opts)
            tested += 1
            ok, _ = _passes_non_id_idem_and_cong(schema, op, combo, samples, extra_ops, require_non_identity=True)
            if ok:
                return combo, tested
        return None, tested

    return None, 0


def _formalize_direct_phi_as_concept(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    branches: tuple[SymTerm, ...],
    samples: tuple[SymTerm, ...],
    extra_ops: dict[str, RecursiveOp],
    *,
    concept_id: int,
) -> InventedConcept | None:
    """Formalize an arbitrary candidate phi (for Q1/Q2/Q3) into an InventedConcept
    using the exact same Lean 4 declaration and law-proving machinery as Q4.
    """
    T = const(schema.name)
    phi_name = f"MG.Concept.Phi_{concept_id:04d}"
    phi_ty = arrow(T, T)
    phi_ast = _build_recursor_op_ast(schema, 1, branches)
    res_def = client.check_decl(define_decl(phi_name, phi_ty, phi_ast), commit=True)
    if not res_def.get("ok") or res_def.get("used_axioms"):
        return None
    db.record_declaration("def", phi_name, phi_ty, value_ast=phi_ast, used_axioms=[], origin="abstraction")
    phi_op = RecursiveOp(phi_name, schema.name, 1, branches, phi_ast)
    ops_map = {**extra_ops, op.name: op, phi_name: phi_op}

    v0: SymTerm = ("var", "v0")
    v1: SymTerm = ("var", "v1")
    phi_v0: SymTerm = ("op", phi_name, (v0,))
    phi_v1: SymTerm = ("op", phi_name, (v1,))
    f_v0_v1: SymTerm = ("op", op.name, (v0, v1))

    laws: dict[str, ConceptLaw] = {}
    proved_eqs: list[ProvedEquation] = []
    decl_names: list[str] = [phi_name]
    overhead = ast_size(phi_ty) + ast_size(phi_ast)

    specs = [
        ("idem", f"MG.Concept.Idem_{concept_id:04d}", 1, ("op", phi_name, (phi_v0,)), phi_v0),
        ("factor_left", f"MG.Concept.FactorL_{concept_id:04d}", 2, ("op", op.name, (phi_v0, v1)), f_v0_v1),
        ("factor_right", f"MG.Concept.FactorR_{concept_id:04d}", 2, ("op", op.name, (v0, phi_v1)), f_v0_v1),
        ("img_right", f"MG.Concept.ImgR_{concept_id:04d}", 2, ("op", phi_name, (f_v0_v1,)), phi_v1),
        ("img_left", f"MG.Concept.ImgL_{concept_id:04d}", 2, ("op", phi_name, (f_v0_v1,)), phi_v0),
    ]
    for kind, tname, nv, lhs, rhs in specs:
        if not _sample_check_eq(nv, lhs, rhs, ops_map, samples):
            continue
        pf, meth = prove_equation_by_induction(schema, ops_map, nv, lhs, rhs, proved_eqs, allow_induction=True)
        if pf is None:
            continue
        g_ast = _build_eq_goal_ast(schema, nv, lhs, rhs)
        r = client.check_decl(prove_decl(tname, g_ast, pf), commit=True)
        if r.get("ok") and not r.get("used_axioms"):
            db.record_declaration("theorem", tname, g_ast, value_ast=pf, used_axioms=[], origin="abstraction")
            decl_names.append(tname)
            sz = ast_size(g_ast) + ast_size(pf)
            overhead += sz
            laws[kind] = ConceptLaw(kind, tname, nv, g_ast, pf, lhs, rhs, meth, sz)
            proved_eqs.append(ProvedEquation(tname, schema.name, nv, lhs, rhs, g_ast, meth))

    dummy_part = BehavioralPartition(
        schema_name=schema.name,
        op_name=op.name,
        side="left",
        sample_size=len(samples),
        num_classes=len(samples),
        compression_ratio=1.0,
        triggered=True,
        samples=samples,
        probe=samples[: min(len(samples), 6)],
        class_ids=tuple(range(len(samples))),
    )
    return InventedConcept(
        concept_id=concept_id,
        schema=schema,
        op=op,
        side="left",
        partition=dummy_part,
        phi=phi_op,
        phi_decl_size=ast_size(phi_ty) + ast_size(phi_ast),
        ker_name="",
        ker_decl_size=0,
        laws=laws,
        proved_equations=tuple(proved_eqs),
        overhead_ast_size=overhead,
    )


def _run_single_condition(
    cond: str,
    schema_bank: list[tuple[str, tuple[int, ...]]],
    out_dir: Path,
    *,
    max_candidates: int = 1000,
    max_heldout_per_op: int = 10,
) -> dict[str, Any]:
    db_path = out_dir / f"ablation_{cond}.db"
    if db_path.exists():
        db_path.unlink()

    rng = random.Random(4302)
    t_start = time.perf_counter()
    t_search_total = 0.0
    total_candidates_tested = 0

    clean_op_records: list[dict[str, Any]] = []
    global_shared_base: set[str] = set()

    concept_id = 0
    quot_id = 0
    eval_thm_id = 1
    eval_proofs_committed = 0

    total_ops = 0
    concepts_found = 0
    two_sided_total = 0
    cert_non_deg_two_sided = 0
    right_proj_two_sided = 0
    const_two_sided = 0
    non_deg_families: Counter[str] = Counter()
    unique_finite_iso: set[str] = set()
    elev_non_deg_ts = 0
    assoc_elev_non_deg_ts = 0
    elev_total = 0

    clean_total = 0
    clean_base_proved = 0
    clean_aug_proved = 0
    clean_cq_only = 0

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(f"v43_ablation_{cond}", "F1", classical_axioms=[], seed=4302, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        for s_idx, (_, arity_sig) in enumerate(schema_bank, start=1):
            schema_name = f"MG.T{s_idx:03d}"
            schema = declare_infinite_schema(client, db, name=schema_name, arity_sig=arity_sig)
            base_ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=6, start_op_id=s_idx * 100)
            extra_tagged = _synthesize_extra_grammar_ops(
                client, db, schema, base_ops, start_op_id=s_idx * 100 + 50, max_shallow=2, max_nested=2
            )
            all_ops = list(base_ops) + [op for _, op in extra_tagged]
            all_ops_map = {o.name: o for o in all_ops}
            baseline_lemmas, _ = discover_infinite_theorems(client, db, schema, all_ops, start_thm_id=s_idx * 1000)
            excl_keys = collect_lemma_exclude_keys(baseline_lemmas)
            samples = tuple(enumerate_closed_samples(schema, max_depth=3, max_samples=12))

            tagged_bops = [("left_rec", o) for o in base_ops if o.arity == 2] + extra_tagged
            for _, op in tagged_bops:
                total_ops += 1
                global_shared_base |= set(build_shared_base_names(schema, op, db))
                for uo in base_ops:
                    if uo.arity == 1:
                        global_shared_base.add(uo.name)

                heldout_clean = generate_heldout_equations(
                    schema, op, exclude_keys=excl_keys, max_equations=max_heldout_per_op
                )

                concept: InventedConcept | None = None
                qa: QuotientAlgebra | None = None
                ckey: str | None = None

                ts0 = time.perf_counter()
                if cond == "Q4":
                    part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
                    part_r = detect_behavioral_partition(schema, op, side="right", max_depth=3, max_samples=12)
                    chosen_part = part_l if part_l.triggered else (part_r if part_r.triggered else None)
                    if chosen_part is not None:
                        concept_id += 1
                        concept = formalize_and_prove_concept(
                            client, db, schema, op, chosen_part, concept_id=concept_id, max_candidates=max_candidates
                        )
                elif cond in ("Q1", "Q2", "Q3"):
                    branches, tested = _select_phi_for_condition(
                        cond, schema, op, samples, all_ops_map, max_candidates=max_candidates, rng=rng
                    )
                    total_candidates_tested += tested
                    if branches is not None:
                        concept_id += 1
                        concept = _formalize_direct_phi_as_concept(
                            client, db, schema, op, branches, samples, all_ops_map, concept_id=concept_id
                        )

                if concept is not None:
                    concepts_found += 1
                    ckey = f"concept_{concept_id:04d}"
                    quot_id += 1
                    qa = discover_quotient_algebra(
                        client,
                        db,
                        concept,
                        quot_id=quot_id,
                        baseline_lemmas=baseline_lemmas,
                        extra_ops=all_ops_map,
                        try_two_sided_resynthesis=False,
                        certify_refutations=True,
                        certify_degeneracy=True,
                    )
                    if qa.classification == "two_sided_quotient_algebra":
                        two_sided_total += 1
                        deg_c = qa.degeneracy_certification.get("degeneracy_class")
                        if deg_c == "certified_non_degenerate":
                            cert_non_deg_two_sided += 1
                            non_deg_families[qa.structure_signature.get("algebraic_family", "unknown")] += 1
                            ck_iso = qa.structure_signature.get("cayley_iso_key")
                            if ck_iso is not None:
                                unique_finite_iso.add(ck_iso)
                        elif deg_c == "right_projection":
                            right_proj_two_sided += 1
                        elif deg_c in ("constant_phi", "constant_op"):
                            const_two_sided += 1
                    for ek in qa.elevated_law_kinds:
                        elev_total += 1
                        if (
                            qa.classification == "two_sided_quotient_algebra"
                            and qa.degeneracy_certification.get("degeneracy_class") == "certified_non_degenerate"
                        ):
                            elev_non_deg_ts += 1
                            if ek == "assoc":
                                assoc_elev_non_deg_ts += 1
                t_search_total += time.perf_counter() - ts0

                # Clean held-out evaluation
                op_lemmas = [
                    lem for lem in baseline_lemmas if lem.schema_name == schema.name and op.name in str(lem.goal_ast)
                ]
                goals_eval: list[dict[str, Any]] = []
                for eq in heldout_clean:
                    clean_total += 1
                    pf_b, _ = prove_equation_by_induction(
                        schema, all_ops_map, eq.num_vars, eq.lhs_sym, eq.rhs_sym, op_lemmas, allow_induction=True
                    )
                    if pf_b is not None:
                        rb = client.check_decl(prove_decl(f"MG.AblB_{eval_thm_id:06d}", eq.goal_ast, pf_b), commit=True)
                        eval_thm_id += 1
                        if rb.get("ok") and not rb.get("used_axioms"):
                            eval_proofs_committed += 1
                        else:
                            pf_b = None

                    pf_c: Term | None = None
                    if concept is not None:
                        pf_cc, _ = prove_by_concept_rewriting(concept, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_cc is not None:
                            rc = client.check_decl(prove_decl(f"MG.AblC_{eval_thm_id:06d}", eq.goal_ast, pf_cc), commit=True)
                            eval_thm_id += 1
                            if rc.get("ok") and not rc.get("used_axioms"):
                                pf_c = pf_cc
                                eval_proofs_committed += 1

                    pf_q: Term | None = None
                    if qa is not None:
                        pf_qc, _ = prove_by_quotient_lifting(qa, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_qc is not None:
                            rq = client.check_decl(prove_decl(f"MG.AblQ_{eval_thm_id:06d}", eq.goal_ast, pf_qc), commit=True)
                            eval_thm_id += 1
                            if rq.get("ok") and not rq.get("used_axioms"):
                                pf_q = pf_qc
                                eval_proofs_committed += 1

                    if pf_b is not None:
                        clean_base_proved += 1
                    if pf_b is not None or pf_c is not None or pf_q is not None:
                        clean_aug_proved += 1
                    if pf_b is None and (pf_c is not None or pf_q is not None):
                        clean_cq_only += 1

                    goals_eval.append(
                        {
                            "goal_ast": eq.goal_ast,
                            "baseline_proof_ast": pf_b,
                            "concept_proof_ast": pf_c,
                            "quotient_proof_ast": pf_q,
                        }
                    )
                clean_op_records.append({"op_key": f"{schema.name}:{op.name}", "concept_key": ckey, "goals": goals_eval})

        all_decls = build_decl_lookup(db)
        exact_mdl = compute_global_unified_mdl_and_pareto(clean_op_records, all_decls, global_shared_base, strict=True)
        exp = client.export_lean()
        cli_ok = False
        cli_msg = ""
        if exp.get("ok"):
            lean_file = out_dir / f"v43_ablation_{cond}.lean"
            lean_file.write_text(exp["source"], encoding="utf-8")
            cli_ok, cli_msg = verify_lean_file_cli(exp["source"])

    sg = exact_mdl["shared_goal_closure_mdl"]
    return {
        "condition": cond,
        "total_ops": total_ops,
        "concepts_formalized": concepts_found,
        "two_sided_quotients": two_sided_total,
        "certified_non_degenerate_two_sided": cert_non_deg_two_sided,
        "right_projection_two_sided": right_proj_two_sided,
        "constant_two_sided": const_two_sided,
        "non_deg_two_sided_families": dict(non_deg_families),
        "unique_finite_cayley_iso_classes": len(unique_finite_iso),
        "elevations_certified_non_deg_two_sided": elev_non_deg_ts,
        "assoc_elevations_certified_non_deg_two_sided": assoc_elev_non_deg_ts,
        "elevations_total": elev_total,
        "clean_heldout_total": clean_total,
        "clean_baseline_proved": clean_base_proved,
        "clean_augmented_proved": clean_aug_proved,
        "clean_cq_only_gains": clean_cq_only,
        "exact_mdl_baseline_ast": sg["baseline"]["total_mdl_ast"],
        "exact_mdl_opt_ast": sg["global_optimized_concept"]["total_mdl_ast"],
        "exact_mdl_is_global_opt": sg["is_exact_global_opt"],
        "exact_mdl_selected_concepts": len(sg["selected_concepts"]),
        "search_time_sec": round(t_search_total, 3),
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
        "candidates_tested_explicit": total_candidates_tested,
        "eval_proofs_committed": eval_proofs_committed,
        "lean_cli_verified": cli_ok,
        "lean_cli_output": "ok" if cli_ok else cli_msg[:500],
    }


def _write_ablation_report(results: list[dict[str, Any]], out_path: Path, max_schemas: int, max_candidates: int) -> None:
    lines = [
        "# MathGenesis v4.3: Fair Q0–Q4 Quotient Discovery Ablation Report",
        "",
        f"- **Schemas**: {max_schemas} (6 standard + {max(0, max_schemas - 6)} fresh), **Candidate budget/op**: {max_candidates}",
        "- **Identical syntax space** (`_candidate_phi_branch_options`), **Identical Clean zero-leakage held-out**, **Independent Lean 4 CLI verification**",
        "",
        "| Cond | Description | Two-Sided | **Cert. Non-Deg** | Const/RProj | Families | Non-Deg Elev (Assoc) | Clean Held-Out (+Gain) | Exact MDL (GlobalOpt) | Search Time | CLI |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: | :---: |",
    ]
    descs = {
        "Q0": "No quotient (baseline)",
        "Q1": "Trivial constant `c0`",
        "Q2": "Random normalizer",
        "Q3": "Direct idem+cong2 enum",
        "Q4": "MG behavioral partition",
    }
    for r in results:
        c = r["condition"]
        deg_other = r["constant_two_sided"] + r["right_projection_two_sided"]
        lines.append(
            f"| `{c}` | {descs[c]} | {r['two_sided_quotients']} | **{r['certified_non_degenerate_two_sided']}** | "
            f"{deg_other} | {len(r['non_deg_two_sided_families'])} | "
            f"{r['elevations_certified_non_deg_two_sided']} ({r['assoc_elevations_certified_non_deg_two_sided']}) | "
            f"{r['clean_augmented_proved']}/{r['clean_heldout_total']} (+{r['clean_cq_only_gains']}) | "
            f"{r['exact_mdl_opt_ast']:,} (`{r['exact_mdl_is_global_opt']}`) | "
            f"{r['search_time_sec']:.1f}s | `{'PASS' if r['lean_cli_verified'] else 'FAIL'}` |"
        )
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description="MathGenesis v4.3 Q0–Q4 Quotient Discovery Ablation")
    parser.add_argument("--max-schemas", type=int, default=18)
    parser.add_argument("--max-candidates", type=int, default=1000)
    parser.add_argument("--out-dir", type=str, default="runs/v43_q0_q4_ablation")
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    max_s = 2 if args.smoke and args.max_schemas == 18 else args.max_schemas
    schema_bank = build_schema_bank(max_s, smoke=args.smoke)

    results: list[dict[str, Any]] = []
    for cond in ("Q0", "Q1", "Q2", "Q3", "Q4"):
        res = _run_single_condition(cond, schema_bank, out_dir, max_candidates=args.max_candidates)
        results.append(res)
        print(
            f"[{cond}] ops={res['total_ops']} two_sided={res['two_sided_quotients']} "
            f"cert_non_deg={res['certified_non_degenerate_two_sided']} "
            f"non_deg_elev={res['elevations_certified_non_deg_two_sided']} "
            f"clean_ho={res['clean_augmented_proved']}/{res['clean_heldout_total']} (+{res['clean_cq_only_gains']}) "
            f"search={res['search_time_sec']}s cli={res['lean_cli_verified']}",
            flush=True,
        )

    summary = {
        "version": "v4.3",
        "max_schemas": max_s,
        "max_candidates": args.max_candidates,
        "all_cli_verified": all(r["lean_cli_verified"] for r in results),
        "conditions": results,
    }
    (out_dir / "q0_q4_ablation_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    _write_ablation_report(results, out_dir / "q0_q4_ablation_report.md", max_s, args.max_candidates)
    if not summary["all_cli_verified"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
