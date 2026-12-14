"""Unit and integration tests for MathGenesis v4.2:
Autonomous Quotient Algebra Discovery, Law Elevation, Quotient-Lifted Proving,
Strict Unresolved-Ref MDL Tracking, and Global Unified MDL + Set-Cover Optimizer.
"""
from __future__ import annotations

from pathlib import Path

import pytest

from engine.ast_types import PROP, app, apps, ast_size, const, prove_decl
from engine.concept_invention import (
    build_decl_lookup,
    build_shared_base_names,
    compute_transitive_dep_closure_mdl,
    detect_behavioral_partition,
    formalize_and_prove_concept,
    generate_heldout_equations,
    prove_by_concept_rewriting,
)
from engine.infinite_inductive import (
    _build_eq_goal_ast,
    declare_infinite_schema,
    discover_infinite_theorems,
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.quotient_algebra import (
    compute_global_unified_mdl_and_pareto,
    detect_two_sided_behavioral_partition,
    discover_quotient_algebra,
    generate_quotient_lifted_goals,
    prove_by_quotient_lifting,
    synthesize_two_sided_normalizer,
)
from engine.relation_engine import ensure_f1_eq_helpers


def test_strict_unresolved_refs_tracking_in_mdl() -> None:
    """Verify compute_transitive_dep_closure_mdl tracks unresolved refs and raises under strict=True."""
    goal = const("MG.Goal.Dummy")
    pf_ok = app(const("MG.KnownLem"), const("MG.Base.x"))
    pf_missing = app(const("MG.MissingLem"), const("MG.KnownLem"))
    decls = {
        "MG.KnownLem": (PROP, const("MG.Base.x")),
    }
    shared = frozenset({"MG.Base.x", "MG.Goal.Dummy"})

    res_ok = compute_transitive_dep_closure_mdl([(goal, pf_ok)], decls, shared, strict=True)
    assert res_ok["unresolved_refs"] == []
    assert res_ok["num_unresolved"] == 0
    assert res_ok["dep_closure_names"] == ["MG.KnownLem"]

    res_non_strict = compute_transitive_dep_closure_mdl([(goal, pf_missing)], decls, shared, strict=False)
    assert res_non_strict["unresolved_refs"] == ["MG.MissingLem"]
    assert res_non_strict["num_unresolved"] == 1

    with pytest.raises(ValueError, match="MG.MissingLem"):
        compute_transitive_dep_closure_mdl([(goal, pf_missing)], decls, shared, strict=True)

    with pytest.raises(ValueError, match="MG.MissingLem"):
        compute_transitive_dep_closure_mdl([(goal, pf_missing)], decls, shared, assert_zero_unresolved=True)


def test_quotient_algebra_law_elevation_and_lifting_on_011(tmp_path: Path) -> None:
    """Verify autonomous quotient algebra discovery, zero-axiom Law Elevation (assoc, idem_op),
    raw-f Lean refutations, quotient-lifted proving, and Lean 4 CLI verification on (0,1,1).
    """
    db_path = tmp_path / "quot_011.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_quot_011", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        schema = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=8)
        bops = [o for o in ops if o.arity == 2]
        target_branches = (("var", "y"), ("var", "ih0"), ("ctor", 1, (("var", "ih0"),)))
        op = next(o for o in bops if o.branch_templates == target_branches)

        part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
        assert part_l.triggered is True
        concept = formalize_and_prove_concept(client, db, schema, op, part_l, concept_id=1)
        assert concept is not None

        qa = discover_quotient_algebra(client, db, concept, quot_id=1)
        assert qa.classification == "two_sided_quotient_algebra"
        assert qa.idem_law is not None
        assert qa.cong2_law is not None
        assert qa.f_bar_name == "MG.Quot.Op_0001"

        # Associativity & Idempotence must be Law Elevations: raw f fails, f_bar proves!
        assert "assoc" in qa.elevated_law_kinds
        assert "idem_op" in qa.elevated_law_kinds
        assert qa.algebraic_laws["assoc"].quot_proved is True
        assert qa.algebraic_laws["assoc"].raw_status == "refuted_finite_counterexample"
        assert qa.algebraic_laws["assoc"].raw_counterexample is not None
        assert qa.algebraic_laws["assoc"].raw_refutation_thm_name is not None
        assert qa.algebraic_laws["idem_op"].quot_proved is True
        assert qa.algebraic_laws["idem_op"].raw_status == "refuted_finite_counterexample"

        # Quotient-lifted proving on generated lifted goals
        lifted_goals = generate_quotient_lifted_goals(qa)
        assert len(lifted_goals) >= 2
        proved_lifted = 0
        for idx, lg in enumerate(lifted_goals, start=1):
            pf, meth = prove_by_quotient_lifting(qa, lg.num_vars, lg.lhs_sym, lg.rhs_sym)
            assert pf is not None, f"Expected quotient-lifted proof for {lg.kind} ({lg.law_source})"
            assert f"{schema.name}.rec" not in str(pf)  # 0-induction!
            res = client.check_decl(prove_decl(f"MG.Test.QLift_{idx:02d}", lg.goal_ast, pf), commit=True)
            assert res.get("ok") is True, res
            assert res.get("used_axioms") == []
            proved_lifted += 1
        assert proved_lifted == len(lifted_goals)

        # Independent Lean 4 CLI verification of every committed declaration
        exp = client.export_lean()
        assert exp.get("ok") is True
        cli_ok, cli_out = verify_lean_file_cli(exp["source"])
        assert cli_ok is True, cli_out


def test_two_sided_partition_and_normalizer_synthesis(tmp_path: Path) -> None:
    """Verify two-sided behavioral partition detection and normalizer synthesis on (0, 0, 1)."""
    db_path = tmp_path / "quot_001.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_001", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        schema = declare_infinite_schema(client, db, name="MG.Type.0002", arity_sig=(0, 0, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=8)
        bops = [o for o in ops if o.arity == 2]

        found_quot = False
        for idx, op in enumerate(bops, start=1):
            bi_part = detect_two_sided_behavioral_partition(schema, op, max_depth=3, max_samples=10)
            if bi_part.triggered:
                synth = synthesize_two_sided_normalizer(schema, op, bi_part, max_candidates=2000)
                if synth is not None:
                    found_quot = True
            part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=10)
            if part_l.triggered:
                c = formalize_and_prove_concept(client, db, schema, op, part_l, concept_id=idx)
                if c is not None:
                    qa = discover_quotient_algebra(client, db, c, quot_id=idx)
                    assert qa.classification in (
                        "two_sided_quotient_algebra",
                        "left_congruence_only",
                        "right_congruence_only",
                        "one_sided_proved_other_unknown",
                        "refuted_non_idempotent",
                        "unproved_unknown",
                    )
                    found_quot = True
                    break
        assert found_quot is True


def test_global_unified_mdl_optimizer_and_pareto(tmp_path: Path) -> None:
    """Verify global union deduplication, set-cover subset selection (dropping overhead-heavy
    concepts while keeping compressive ones), strict zero unresolved_refs, and Pareto frontier.
    """
    db_path = tmp_path / "global_mdl.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_mdl", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        schema = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=6)
        bops = [o for o in ops if o.arity == 2]
        baseline_lemmas, _ = discover_infinite_theorems(client, db, schema, ops)

        op_records = []
        shared_base: set[str] = set()
        cid = 0
        for op in bops[:3]:
            shared_base |= set(build_shared_base_names(schema, op, db))
            heldout = generate_heldout_equations(schema, op, max_equations=6)
            part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
            concept = None
            ckey = None
            if part_l.triggered:
                cid += 1
                concept = formalize_and_prove_concept(client, db, schema, op, part_l, concept_id=cid)
                if concept is not None:
                    ckey = f"concept_{cid}"

            op_lemmas = [l for l in baseline_lemmas if l.schema_name == schema.name and op.name in str(l.goal_ast)]
            goals = []
            for eq in heldout:
                pf_b, _ = prove_equation_by_induction(
                    schema, {op.name: op}, eq.num_vars, eq.lhs_sym, eq.rhs_sym, op_lemmas, allow_induction=True
                )
                if pf_b is not None:
                    res_b = client.check_decl(prove_decl("MG.Tmp.B", eq.goal_ast, pf_b), commit=False)
                    if not (res_b.get("ok") and not res_b.get("used_axioms")):
                        pf_b = None
                pf_c = None
                if concept is not None:
                    pf_c_cand, _ = prove_by_concept_rewriting(concept, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                    if pf_c_cand is not None:
                        res_c = client.check_decl(prove_decl("MG.Tmp.C", eq.goal_ast, pf_c_cand), commit=False)
                        if res_c.get("ok") and not res_c.get("used_axioms"):
                            pf_c = pf_c_cand
                goals.append(
                    {
                        "goal_ast": eq.goal_ast,
                        "baseline_proof_ast": pf_b,
                        "concept_proof_ast": pf_c,
                    }
                )
            op_records.append({"op_key": f"{schema.name}:{op.name}", "concept_key": ckey, "goals": goals})

        all_decls = build_decl_lookup(db)
        report = compute_global_unified_mdl_and_pareto(op_records, all_decls, shared_base, strict=True)

        assert report["unresolved_refs_count"] == 0
        sg = report["shared_goal_closure_mdl"]
        assert sg["global_optimized_concept"]["total_mdl_ast"] <= sg["baseline"]["total_mdl_ast"]
        assert sg["global_optimized_concept"]["total_mdl_ast"] <= sg["per_proof_greedy_concept"]["total_mdl_ast"]
        assert sg["global_optimized_concept"]["num_unresolved"] == 0

        fl = report["full_constructed_library_mdl"]
        assert fl["unresolved_refs_count"] == 0
        assert fl["library_only_ast"] >= 0

        pf_base = report["pareto_frontier"]["baseline_only"]
        pf_aug = report["pareto_frontier"]["with_concepts_and_quotients"]
        assert len(pf_base) >= 1
        assert len(pf_aug) >= len(pf_base)
        for i in range(1, len(pf_aug)):
            assert pf_aug[i]["theorems_proved"] == pf_aug[i - 1]["theorems_proved"] + 1
            assert pf_aug[i]["total_ast"] >= pf_aug[i - 1]["total_ast"]


def test_global_mdl_optimizer_deduplication_and_subset_selection() -> None:
    """Verify exact deduplication of shared lemmas across ops and optimal concept subset selection."""
    shared = frozenset({"MG.Base.T", "MG.Base.x"})
    g1 = const("MG.Base.T")
    g2 = const("MG.Base.T")

    # Shared baseline lemma (size = 1 + 1 = 2)
    # Concept A: huge overhead (size 20), saves only 2 AST on proof -> MUST BE DROPPED
    # Concept B: tiny overhead (size 2), saves 10 AST on proof -> MUST BE SELECTED
    big_val = apps(const("MG.Base.x"), *(const("MG.Base.x") for _ in range(9)))  # ast_size = 19
    small_val = const("MG.Base.x")  # ast_size = 1

    decls = {
        "MG.SharedLem": (PROP, small_val),  # size = 2
        "MG.ConceptA.Law": (PROP, big_val),  # size = 20
        "MG.ConceptB.Law": (PROP, small_val),  # size = 2
    }

    # Op 1 (Concept A): baseline proof uses SharedLem (size 5), concept proof uses ConceptA.Law (size 3)
    pf_b1 = apps(const("MG.SharedLem"), const("MG.Base.x"), const("MG.Base.x"))  # size = 5
    pf_c1 = app(const("MG.ConceptA.Law"), const("MG.Base.x"))  # size = 3

    # Op 2 (Concept B): baseline proof uses SharedLem (size 15), concept proof uses ConceptB.Law (size 3)
    pf_b2 = apps(const("MG.SharedLem"), *(const("MG.Base.x") for _ in range(7)))  # size = 15
    pf_c2 = app(const("MG.ConceptB.Law"), const("MG.Base.x"))  # size = 3

    op_records = [
        {
            "op_key": "op1",
            "concept_key": "concept_A",
            "goals": [{"goal_ast": g1, "baseline_proof_ast": pf_b1, "concept_proof_ast": pf_c1}],
        },
        {
            "op_key": "op2",
            "concept_key": "concept_B",
            "goals": [{"goal_ast": g2, "baseline_proof_ast": pf_b2, "concept_proof_ast": pf_c2}],
        },
    ]

    rep = compute_global_unified_mdl_and_pareto(op_records, decls, shared, strict=True)
    sg = rep["shared_goal_closure_mdl"]

    # Baseline: proofs = (1+5) + (1+15) = 22; dep_closure = {MG.SharedLem} (size 2, NOT doubled!) => 24
    assert sg["baseline"]["proofs_ast"] == 22
    assert sg["baseline"]["dep_closure_ast"] == 2
    assert sg["baseline"]["total_mdl_ast"] == 24

    # Per-proof greedy (uses both A and B): proofs = (1+3)+(1+3)=8; deps = {A(20), B(2)} = 22 => 30 (WORSE than 24!)
    assert sg["per_proof_greedy_concept"]["total_mdl_ast"] == 30

    # Global optimized: drops A, keeps B!
    # Proofs = (1+5) + (1+3) = 10; deps = {SharedLem(2), ConceptB.Law(2)} = 4 => 14 (BEATS both 24 and 30!)
    assert sg["selected_concepts"] == ["concept_B"]
    assert sg["dropped_concepts"] == ["concept_A"]
    assert sg["global_optimized_concept"]["total_mdl_ast"] == 14
    assert rep["unresolved_refs_count"] == 0

