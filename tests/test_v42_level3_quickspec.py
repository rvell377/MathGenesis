"""Pytest suite for MathGenesis v4.2 Level-3 Cross-Grammar Synthesis (G1/G2/G3)
and Faithful QuickSpec-2 Background-Theory Normalizer.
"""
from __future__ import annotations

import pytest

from engine.ast_types import apps, arrow, const, define_decl, prove_decl
from engine.infinite_inductive import (
    _build_eq_goal_ast,
    declare_infinite_schema,
    enumerate_closed_samples,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.level3_grammars import (
    ALL_GRAMMARS,
    GRAMMAR_G1,
    GRAMMAR_G2,
    GRAMMAR_G3,
    BackgroundTheoryNormalizer,
    Level3Op,
    build_level3_op_ast,
    generate_heldout_bank_l3,
    generate_level3_schema_suite,
    prove_equation_l3,
    quickspec2_faithful_generate,
    sym_reduce_l3,
    synthesize_level3_ops,
)
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import EQ_NAME, EQ_REFL_NAME


def _setup_schema(client: KernelClient, arities: tuple[int, ...], name: str = "T0"):
    client.init(foundation="F1")
    db = KnowledgeDB(":memory:")
    ensure_f1_eq_helpers(client, db)
    schema = declare_infinite_schema(client, db, name=name, arity_sig=arities)
    return db, schema


@pytest.mark.parametrize("grammar", ALL_GRAMMARS)
def test_synthesize_and_verify_all_three_grammars(grammar: str) -> None:
    """Each of G1_left_rec, G2_right_rec, G3_nested_accum produces zero-axiom Lean 4 ops
    whose symbolic reduction matches Lean 4's kernel Eq.refl on ground terms."""
    with KernelClient() as client:
        db, schema = _setup_schema(client, (0, 1, 1), name="T_g")
        ops = synthesize_level3_ops(client, db, schema, grammar=grammar, max_unary=1, max_binary=3)
        bops = [o for o in ops if o.arity == 2]
        assert len(bops) >= 1, f"Expected >=1 binary op for {grammar}"
        assert all(o.grammar == grammar for o in bops)

        # Verify sym_reduce_l3 matches Lean 4 kernel definitional equality (Eq.refl)
        samples = enumerate_closed_samples(schema, max_depth=2, max_samples=4)
        ops_map = {o.name: o for o in ops}
        op = bops[0]
        checked = 0
        for a in samples[:3]:
            for b in samples[:3]:
                lhs = ("op", op.name, (a, b))
                rhs = sym_reduce_l3(lhs, ops_map)
                goal = _build_eq_goal_ast(schema, 0, lhs, rhs)
                pf = apps(const(EQ_REFL_NAME, [1]), const(schema.name), goal["arg"])
                res = client.check_decl(prove_decl(f"T.chk.{checked}", goal, pf), commit=False)
                assert res.get("ok") and not res.get("used_axioms"), f"Kernel mismatch for {grammar}: {res}"
                checked += 1
        assert checked == 9


def test_g2_right_rec_proves_right_identity_zero_axiom() -> None:
    """G2_right_rec recurses on 2nd arg: f(x, c0) = x, f(x, c1(y)) = c1(f(x, y)).
    Prove ∀ x, f(c0, x) = x by structural induction on x (2nd arg!) with used_axioms == []."""
    with KernelClient() as client:
        db, schema = _setup_schema(client, (0, 1), name="T_r")
        T = const(schema.name)
        templates = (("var", "x"), ("ctor", 1, (("var", "ih0"),)))
        ast_val = build_level3_op_ast(schema, 2, GRAMMAR_G2, templates)
        op = Level3Op("MG.G2.add", schema.name, 2, GRAMMAR_G2, templates, ast_val)
        res = client.check_decl(define_decl(op.name, arrow(T, arrow(T, T)), ast_val), commit=True)
        assert res.get("ok") and not res.get("used_axioms")

        # ∀ v0, add(c0, v0) = v0 (requires induction on v0 because G2 recurses on arg 1!)
        lhs = ("op", op.name, (("ctor", 0, ()), ("var", "v0")))
        rhs = ("var", "v0")
        pf, method = prove_equation_l3(schema, {op.name: op}, 1, lhs, rhs, [], allow_induction=True)
        assert pf is not None
        assert "induction" in method
        goal = _build_eq_goal_ast(schema, 1, lhs, rhs)
        chk = client.check_decl(prove_decl("MG.G2.left_id", goal, pf), commit=True)
        assert chk.get("ok") and not chk.get("used_axioms")


def test_g3_nested_accum_generalized_induction_zero_axiom() -> None:
    """G3_nested_accum tail-recursive accumulator: f(c0, y) = y, f(c1(x), y) = f(x, c1(y)).
    Proving ∀ x y, f(x, c1(y)) = c1(f(x, y)) requires generalized-motive induction on x!"""
    with KernelClient() as client:
        db, schema = _setup_schema(client, (0, 1), name="T_acc")
        T = const(schema.name)
        templates = (("var", "y"), ("ih_app", 0, ("ctor", 1, (("var", "y"),))))
        ast_val = build_level3_op_ast(schema, 2, GRAMMAR_G3, templates)
        op = Level3Op("MG.G3.acc", schema.name, 2, GRAMMAR_G3, templates, ast_val)
        res = client.check_decl(define_decl(op.name, arrow(T, arrow(T, T)), ast_val), commit=True)
        assert res.get("ok") and not res.get("used_axioms")

        lhs = ("op", op.name, (("var", "v0"), ("ctor", 1, (("var", "v1"),))))
        rhs = ("ctor", 1, (("op", op.name, (("var", "v0"), ("var", "v1"))),))
        pf, method = prove_equation_l3(schema, {op.name: op}, 2, lhs, rhs, [], allow_induction=True)
        assert pf is not None
        assert method == "generalized_induction_v0"
        goal = _build_eq_goal_ast(schema, 2, lhs, rhs)
        chk = client.check_decl(prove_decl("MG.G3.shift", goal, pf), commit=True)
        assert chk.get("ok") and not chk.get("used_axioms")


def test_background_theory_normalizer_prunes_redundant_equations() -> None:
    """QuickSpec-2-faithful BackgroundTheoryNormalizer orients laws and prunes consequences."""
    norm = BackgroundTheoryNormalizer(ops={})
    # Add right-identity: f(v0, c0) = v0
    lhs1 = ("op", "f", (("var", "v0"), ("ctor", 0, ())))
    rhs1 = ("var", "v0")
    assert norm.add_equation(lhs1, rhs1) is True

    # Consequence by congruence: f(f(v0, c0), c0) = v0 must be redundant!
    nested = ("op", "f", (("op", "f", (("var", "v0"), ("ctor", 0, ()))), ("ctor", 0, ())))
    assert norm.normalize(nested) == ("var", "v0")
    assert norm.is_redundant(nested, ("var", "v0")) is True

    # Commutativity (size-preserving ordered rule)
    c_l = ("op", "f", (("var", "v0"), ("var", "v1")))
    c_r = ("op", "f", (("var", "v1"), ("var", "v0")))
    assert norm.add_equation(c_l, c_r) is True
    # Now f(c0, v0) should normalize to v0 via commutativity + right-identity!
    left_id = ("op", "f", (("ctor", 0, ()), ("var", "v0")))
    assert norm.is_redundant(left_id, ("var", "v0")) is True


def test_quickspec2_faithful_generate_and_heldout_bank() -> None:
    """QuickSpec-2-faithful generator emits valid candidates and respects background normalizer."""
    with KernelClient() as client:
        db, schema = _setup_schema(client, (0, 1), name="T_qs")
        ops = synthesize_level3_ops(client, db, schema, grammar=GRAMMAR_G1, max_unary=1, max_binary=2)
        samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
        norm = BackgroundTheoryNormalizer({o.name: o for o in ops})
        cands = quickspec2_faithful_generate(
            schema, ops, target_ops=ops, max_size=4, nv=2, samples=samples, normalizer=norm
        )
        assert len(cands) >= 1
        # Adding first candidate to normalizer makes it redundant on subsequent generation
        nv, l0, r0, _ = cands[0]
        norm.add_equation(l0, r0)
        assert norm.is_redundant(l0, r0) is True

        bank = generate_heldout_bank_l3(schema, ops, max_equations=10)
        assert len(bank) >= 1


def test_level3_schema_suite_composition() -> None:
    """Default Level-3 schema suite has n=60: 12 standard + 16 G1 + 16 G2 + 16 G3, disjoint fresh."""
    suite = generate_level3_schema_suite()
    assert len(suite) == 60
    std = [s for s in suite if s["split"] == "standard"]
    fresh = [s for s in suite if s["split"] == "fresh"]
    assert len(std) == 12
    assert len(fresh) == 48
    assert sum(1 for s in fresh if s["grammar"] == GRAMMAR_G1) == 16
    assert sum(1 for s in fresh if s["grammar"] == GRAMMAR_G2) == 16
    assert sum(1 for s in fresh if s["grammar"] == GRAMMAR_G3) == 16
    # All fresh arity signatures are mutually distinct
    fresh_sigs = [s["arity_sig"] for s in fresh]
    assert len(set(fresh_sigs)) == 48
