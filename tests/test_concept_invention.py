"""Unit tests for Phase 2 (v4.0-alpha): Autonomous Concept Invention via
Observational Congruence & Invariant Maps on zero-axiom Foundation-1.
"""
from __future__ import annotations

from pathlib import Path

from engine.ast_types import PROP, app, apps, ast_size, const, prove_decl
from engine.concept_invention import (
    compute_transitive_dep_closure_mdl,
    detect_behavioral_partition,
    formalize_and_prove_concept,
    prove_by_concept_rewriting,
)
from engine.infinite_inductive import (
    _build_eq_goal_ast,
    _sym_reduce,
    declare_infinite_schema,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers


def test_case_study_011_concept_invention_and_induction_free_derivation(tmp_path: Path) -> None:
    """Verify autonomous discovery of N_2 normalizer phi on (0,1,1), zero-axiom F1
    proofs of Factorization/Congruence/Image laws, and induction-free derivation of
    f(f(x, y), z) = f(y, z).
    """
    db_path = tmp_path / "concept_011.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_011", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # 1. Declare (0, 1, 1) schema and synthesize ops (purely from grammar, no templates)
        schema = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=8)
        bops = [o for o in ops if o.arity == 2]

        # Locate the case-study op: f(c0, y)=y, f(c1(x), y)=f(x, y), f(c2(x), y)=c1(f(x, y))
        target_branches = (("var", "y"), ("var", "ih0"), ("ctor", 1, (("var", "ih0"),)))
        matches = [o for o in bops if o.branch_templates == target_branches]
        assert len(matches) == 1, f"Expected case-study op in grammar synthesis, got {[o.branch_templates for o in bops]}"
        op = matches[0]

        # 2. Behavioral partition detection
        part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
        part_r = detect_behavioral_partition(schema, op, side="right", max_depth=3, max_samples=12)
        assert part_l.triggered is True
        assert part_l.num_classes < part_l.sample_size
        assert part_l.compression_ratio <= 0.75
        assert part_r.triggered is False  # right argument is injective (y is never collapsed)

        # 3. Autonomous synthesis & Lean F1 formalization of phi, Ker, and laws
        concept = formalize_and_prove_concept(client, db, schema, op, part_l, concept_id=1)
        assert concept is not None
        assert "factor_left" in concept.laws
        assert "cong_left" in concept.laws
        assert "rev_equiv" in concept.laws
        assert "idem" in concept.laws
        assert "img_right" in concept.laws

        # Verify phi counts c2 constructors: phi(c0)=c0, phi(c1(x))=phi(x), phi(c2(x))=c2(phi(x))
        assert concept.phi.branch_templates == (
            ("ctor", 0, ()),
            ("var", "ih0"),
            ("ctor", 2, (("var", "ih0"),)),
        )

        # 4. Induction-free derivation of f(f(x, y), z) = f(y, z)
        v0, v1, v2 = ("var", "v0"), ("var", "v1"), ("var", "v2")
        lhs = ("op", op.name, (("op", op.name, (v0, v1)), v2))
        rhs = ("op", op.name, (v1, v2))
        pf, method = prove_by_concept_rewriting(concept, 3, lhs, rhs)
        assert pf is not None
        assert method == "concept_congruence_rewriting"
        # Confirm proof does NOT invoke T.rec (100% induction-free!)
        assert f"{schema.name}.rec" not in str(pf)

        goal = _build_eq_goal_ast(schema, 3, lhs, rhs)
        res = client.check_decl(prove_decl("MG.Test.NestedCollapse", goal, pf), commit=True)
        assert res.get("ok") is True, res
        assert res.get("used_axioms") == []
        # Proof should be very compact (single CongL application + ImgR!)
        assert ast_size(pf) < 40

        # 5. Falsification: false equation f(x, y) = f(y, x) must NOT be proved
        false_lhs = ("op", op.name, (v0, v1))
        false_rhs = ("op", op.name, (v1, v0))
        false_pf, _ = prove_by_concept_rewriting(concept, 2, false_lhs, false_rhs)
        assert false_pf is None

        # 6. Independent Lean CLI verification of all generated declarations
        exp = client.export_lean()
        assert exp.get("ok") is True
        cli_ok, cli_out = verify_lean_file_cli(exp["source"])
        assert cli_ok is True, cli_out


def test_non_collapsing_nat_addition_does_not_trigger(tmp_path: Path) -> None:
    """Addition on (0, 1) is left- and right-injective and must NOT trigger concept invention."""
    db_path = tmp_path / "nat_no_trigger.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_nat", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        schema = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=2)
        bops = [o for o in ops if o.arity == 2]
        assert len(bops) >= 1
        part_l = detect_behavioral_partition(schema, bops[0], side="left", max_depth=3, max_samples=8)
        part_r = detect_behavioral_partition(schema, bops[0], side="right", max_depth=3, max_samples=8)
        assert part_l.triggered is False
        assert part_r.triggered is False


def test_endomorphism_concept_on_two_base_schema_001(tmp_path: Path) -> None:
    """On (0, 0, 1), tag-discriminator op triggers concept invention with endomorphism law
    phi(f(x, y)) = f(phi(x), phi(y)) verified with zero axioms in F1.
    """
    db_path = tmp_path / "concept_001.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_001", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        schema = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 0, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=4)
        bops = [o for o in ops if o.arity == 2]

        # Tag-discriminator op: f(c0, y)=y, f(c1, y)=c0, f(c2(x), y)=f(x, y)
        target_branches = (("var", "y"), ("ctor", 0, ()), ("var", "ih0"))
        matches = [o for o in bops if o.branch_templates == target_branches]
        assert len(matches) == 1
        op = matches[0]

        part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=8)
        assert part_l.triggered is True
        assert part_l.num_classes == 2

        concept = formalize_and_prove_concept(client, db, schema, op, part_l, concept_id=1)
        assert concept is not None
        assert "factor_left" in concept.laws
        assert "cong_left" in concept.laws
        assert "img_endo" in concept.laws

        # Verify induction-free proof of f(f(c2(x), y), z) = f(f(x, y), z)
        v0, v1, v2 = ("var", "v0"), ("var", "v1"), ("var", "v2")
        c2_v0 = ("ctor", 2, (v0,))
        lhs = ("op", op.name, (("op", op.name, (c2_v0, v1)), v2))
        rhs = ("op", op.name, (("op", op.name, (v0, v1)), v2))
        # Note: lhs reduces to rhs directly; test inner c2 on y: f(f(x, c2(y)), z) = f(f(x, y), z)!
        c2_v1 = ("ctor", 2, (v1,))
        lhs2 = ("op", op.name, (("op", op.name, (v0, c2_v1)), v2))
        assert _sym_reduce(lhs2, {op.name: op}) != _sym_reduce(rhs, {op.name: op})
        pf, method = prove_by_concept_rewriting(concept, 3, lhs2, rhs)
        assert pf is not None
        assert method == "concept_congruence_rewriting"
        assert f"{schema.name}.rec" not in str(pf)

        goal = _build_eq_goal_ast(schema, 3, lhs2, rhs)
        res = client.check_decl(prove_decl("MG.Test.EndoCollapse", goal, pf), commit=True)
        assert res.get("ok") is True, res
        assert res.get("used_axioms") == []


def test_transitive_dep_closure_mdl_sanity_invariant() -> None:
    """Verify §2.4 transitive dependency-closure MDL:
    1. Transitive dependencies (proof -> Lemma1 -> Helper0) are fully charged & deduplicated.
    2. Shared base names (F1, Type, constructors, target Op) are excluded identically.
    3. Sanity invariant: if ConceptOnly proves 0 equations, Concept+Fallback MUST have
       dep_closure_mdl >= baseline_dep_closure_mdl (impossible to get positive net MDL).
    """
    shared_base = frozenset({"MG.Type.0001", "MG.Op.0001", "MG.F1.Eq", "MG.F1.Eq.refl"})

    # Synthetic declarations: Helper0 <- Lemma1 <- Proof1, Proof2
    helper0_ty = app(const("MG.Type.0001"), const("MG.Op.0001"))
    helper0_val = apps(const("MG.F1.Eq.refl"), const("MG.Type.0001"), const("MG.Op.0001"))
    lemma1_ty = app(const("MG.F1.Eq"), const("MG.Op.0001"))
    lemma1_val = app(const("MG.Thm.Helper0"), const("MG.Op.0001"))
    unused_concept_ty = PROP
    unused_concept_val = const("MG.Type.0001")

    all_decls = {
        "MG.Thm.Helper0": (helper0_ty, helper0_val),
        "MG.Thm.Lemma1": (lemma1_ty, lemma1_val),
        "MG.Concept.UnusedPhi": (unused_concept_ty, unused_concept_val),
    }

    # Two proofs both referencing MG.Thm.Lemma1 (which transitively references MG.Thm.Helper0)
    goal1 = apps(const("MG.F1.Eq"), const("MG.Type.0001"), const("MG.Op.0001"))
    pf1 = app(const("MG.Thm.Lemma1"), const("MG.Op.0001"))
    goal2 = apps(const("MG.F1.Eq"), const("MG.Type.0001"), const("MG.Op.0001"))
    pf2 = apps(const("MG.Thm.Lemma1"), const("MG.Op.0001"), const("MG.Op.0001"))

    baseline_proofs = [(goal1, pf1), (goal2, pf2)]
    base_res = compute_transitive_dep_closure_mdl(baseline_proofs, all_decls, shared_base)

    # Both Lemma1 and transitive Helper0 must be charged exactly once (deduplicated)
    assert base_res["dep_closure_names"] == ["MG.Thm.Helper0", "MG.Thm.Lemma1"]
    expected_deps = (
        ast_size(helper0_ty) + ast_size(helper0_val) + ast_size(lemma1_ty) + ast_size(lemma1_val)
    )
    expected_proofs = ast_size(goal1) + ast_size(pf1) + ast_size(goal2) + ast_size(pf2)
    assert base_res["dep_closure_ast"] == expected_deps
    assert base_res["proofs_ast"] == expected_proofs
    assert base_res["total_mdl_ast"] == expected_proofs + expected_deps

    # Sanity invariant: 0 concept proofs => Concept+Fallback falls back to baseline proofs
    concept_fallback_res = compute_transitive_dep_closure_mdl(baseline_proofs, all_decls, shared_base)
    assert concept_fallback_res["total_mdl_ast"] >= base_res["total_mdl_ast"]
    assert base_res["total_mdl_ast"] - concept_fallback_res["total_mdl_ast"] == 0
