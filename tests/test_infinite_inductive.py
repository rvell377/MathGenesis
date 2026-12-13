"""Tests for Step 2 & Step 3: Strict Infinite Inductive Discovery & Cross-Type Abstraction."""
from __future__ import annotations

from pathlib import Path

from engine.ast_types import apps, bvar, const, forall_, prove_decl
from engine.infinite_inductive import (
    declare_infinite_schema,
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import EQ_NAME
from experiments.run_reality_c_infinite import run_reality_c_ablation, run_reality_c_infinite


def test_reality_c_ablation_r0_r1_r2_and_unseen_infinite_transfer(tmp_path: Path) -> None:
    res = run_reality_c_ablation(out_dir=tmp_path / "reality_c_ablation", verify_cli=True)
    r0 = res["R0_no_induction"]
    r1 = res["R1_induction_only"]
    r2 = res["R2_full_abstraction"]

    for r in (r0, r1, r2):
        assert r["any_axioms"] is False
        assert r["cli_verified"] is True

    assert r0["num_infinite_theorems"] == 0
    assert r1["num_infinite_theorems"] > 0
    assert r2["num_infinite_theorems"] > r1["num_infinite_theorems"]
    assert r2["num_auto_lemmas"] >= 1
    assert r2["num_multi_op_theorems"] >= 1
    assert r2["num_existential_theorems"] >= 1
    assert r2["num_homomorphisms"] >= 1
    assert r2["num_cross_type_bundles"] >= 1
    assert r2["num_multi_op_bundles"] >= 1
    # Item 1 verification: binary-op or multi-op abstract theory must yield internal theorems!
    b2_or_multi = [
        t for t in r2["theories"]
        if ("b2" in t["field_kinds"] or len(t["field_kinds"]) >= 2) and t["num_abstract_theorems"] >= 1
    ]
    assert len(b2_or_multi) >= 1
    assert r2["num_unseen_infinite_instances"] >= 1
    assert r2["num_unseen_infinite_transfers"] >= 1


def test_reality_c_infinite_discovery_and_cross_type_abstraction(tmp_path: Path) -> None:
    summary = run_reality_c_infinite(
        schemas_sigs=[(0, 1), (0, 2), (0, 1, 1)],
        max_unary_per_type=4,
        max_binary_per_type=4,
        max_bundles=4,
        max_internal_theorems=4,
        out_dir=tmp_path / "reality_c_test",
        verify_cli=True,
    )
    assert summary["any_axioms"] is False
    assert summary["cli_verified"] is True
    assert summary["num_infinite_types"] == 3
    assert summary["num_recursive_ops"] >= 6
    assert summary["num_infinite_theorems"] >= 3
    # Must actually use structural induction (not just definitional refl)
    all_methods = {
        m
        for st in summary["per_schema"]
        for m in st["methods"].keys()
    }
    assert any(m.startswith("structural_induction") for m in all_methods)


def test_false_infinite_equation_is_rejected_by_prover_and_kernel(tmp_path: Path) -> None:
    """Falsification test: false universal equations on infinite types must never pass."""
    db_path = tmp_path / "falsify.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("falsify", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)
        schema = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=2, max_binary=1)
        ops_map = {o.name: o for o in ops}

        # False claim: ∀ x : T, c1 x = x
        lhs = ("ctor", 1, (("var", "v0"),))
        rhs = ("var", "v0")
        pf, _ = prove_equation_by_induction(schema, ops_map, 1, lhs, rhs, [])
        assert pf is None

        # Even if we force a bogus refl proof to Lean, the kernel MUST reject it
        T = const(schema.name)
        c1 = const(schema.ctor_names[1])
        bogus_goal = forall_(T, apps(const(EQ_NAME, [1]), T, apps(c1, bvar(0)), bvar(0)))
        bogus_pf = apps(const("MG.F1.Eq.refl", [1]), T, bvar(0))
        res = client.check_decl(prove_decl("MG.VT.9999", bogus_goal, bogus_pf), commit=True)
        assert not res.get("ok")
