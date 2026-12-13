"""Unit tests for MathGenesis v4.1 Fix 3:
  (a) True template-free general `Prop` formula enumerator (`enumerate_general_prop_relations`
      & `discover_general_prop_relations`) organically discovering `<=`-like partial orders,
      non-symmetric preorders, congruence-like universal equivalences, unary kernel equivalences,
      and additional non-template relations (`f x y = y`, `f x y = f y x`, `Not`, `And`).
  (b) Explicit Lean `F1` `MG.Rel.NotSymm_*` counterexample proofs verified via independent
      `lean` CLI with zero axioms (`used_axioms == []`), and strict §8 classification
      (never calling a reflexive relation a "strict preorder" or inferring non-symmetry from
      proof failure).
"""

from __future__ import annotations

from pathlib import Path

from engine.infinite_inductive import (
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.prop_relations import (
    discover_general_prop_relations,
    enumerate_general_prop_relations,
)
from engine.relation_engine import ensure_f1_eq_helpers


def test_template_free_enumerator_discovers_classic_and_novel_relations(tmp_path: Path) -> None:
    """Verify template-free enumerator organically discovers <=-like, congruence-like,
    and non-template relations (absorption, commutativity, Not, And) with 0-axiom Lean proofs."""
    db_path = tmp_path / "test_v41_general.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v41_general", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # 1. Schema (0, 1): Nat-like
        s_nat = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))
        ops_nat = synthesize_grammar_ops(client, db, s_nat, max_unary=1, max_binary=2, start_op_id=1)
        thms_nat, _ = discover_infinite_theorems(client, db, s_nat, ops_nat, max_rounds=2, start_thm_id=1)

        rels_nat, stats_nat = discover_general_prop_relations(
            client, db, s_nat, ops_nat, thms_nat, max_relations=36
        )
        assert stats_nat["total_candidates_enumerated"] >= 100
        assert stats_nat["non_trivial_survivors"] >= 15

        # Organically discovers <=-like partial order (refl + trans + antisymm + explicit NotSymm)
        po_rels = [r for r in rels_nat if r.classification == "partial_order"]
        assert len(po_rels) >= 1
        assert any(
            r.kind == "exists" and r.refl_thm and r.trans_thm and r.antisymm_thm and r.not_symm_thm
            for r in po_rels
        )

        # Organically discovers non-template relations: absorption (y = f x y), Not, And
        assert any(r.kind == "eq" and r.trans_thm and not r.refl_thm for r in rels_nat)
        assert any(r.kind == "not" for r in rels_nat)
        assert any(r.kind == "and" for r in rels_nat)

        # 2. Schema (0, 1, 1): binary strings -> non-symmetric preorder + congruence + commutativity relation
        s_str = declare_infinite_schema(client, db, name="MG.Type.0002", arity_sig=(0, 1, 1))
        ops_str = synthesize_grammar_ops(client, db, s_str, max_unary=2, max_binary=2, start_op_id=20)
        thms_str, _ = discover_infinite_theorems(client, db, s_str, ops_str, max_rounds=2, start_thm_id=100)

        rels_str, _ = discover_general_prop_relations(
            client, db, s_str, ops_str, thms_str, max_relations=36
        )
        # Non-symmetric preorder with explicit Lean NotSymm proof
        nsp_rels = [r for r in rels_str if r.classification == "non_symmetric_preorder"]
        assert len(nsp_rels) >= 1
        assert all(r.refl_thm and r.trans_thm and r.not_symm_thm for r in nsp_rels)

        # Equivalence relation
        eq_rels = [r for r in rels_str if r.classification == "equivalence"]
        assert len(eq_rels) >= 1

        # Non-template commutativity relation (f x y = f y x) -> symmetric_non_transitive
        assert any(r.classification == "symmetric_non_transitive" and r.kind == "eq" for r in rels_str)

        # 3. Verify congruence-like equivalence emerges organically on binary op alone,
        #    and verify generic `forall` congruence proof dispatch (refl + symm + trans) in F1
        bin_ops = [o for o in ops_str if o.arity == 2]
        assert len(bin_ops) >= 1
        rels_bin, _ = discover_general_prop_relations(
            client,
            db,
            s_str,
            [bin_ops[0]],
            thms_str,
            include_base_ctors=False,
            include_not=False,
            include_and=False,
            max_relations=24,
        )
        assert any(
            r.sample_stats["empirical_refl"]
            and r.sample_stats["empirical_symm"]
            and r.sample_stats["empirical_trans"]
            for r in rels_bin
        )

        # Also verify universal `forall` quantifier formula emerges organically on (0, 0, 1)
        s_two = declare_infinite_schema(client, db, name="MG.Type.0003", arity_sig=(0, 0, 1))
        ops_two = synthesize_grammar_ops(client, db, s_two, max_unary=2, max_binary=2, start_op_id=40)
        thms_two, _ = discover_infinite_theorems(client, db, s_two, ops_two, max_rounds=2, start_thm_id=200)
        rels_two, _ = discover_general_prop_relations(
            client, db, s_two, ops_two, thms_two, max_relations=36
        )
        assert any(r.kind == "forall" for r in rels_two)
        assert any(r.classification == "equivalence" for r in rels_two)
        assert any(r.classification == "non_symmetric_preorder" and r.not_symm_thm for r in rels_two)

        # Strict §8 invariant: never "strict preorder", every non_symmetric_preorder has Lean NotSymm
        for r in rels_nat + rels_str + rels_bin + rels_two:
            assert "strict" not in r.classification
            if r.classification == "non_symmetric_preorder":
                assert r.not_symm_thm is not None

        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out


def test_explicit_f1_not_symm_refutation_proof_and_cli(tmp_path: Path) -> None:
    """Verify MG.Rel.NotSymm_* theorems have exact F1 existential-conjunctive-negation shape
    and pass independent Lean 4.24.0 CLI verification with zero axioms."""
    db_path = tmp_path / "test_notsymm.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_notsymm", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        s_tree = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 2))
        ops_tree = synthesize_grammar_ops(client, db, s_tree, max_unary=1, max_binary=2, start_op_id=1)
        thms_tree, _ = discover_infinite_theorems(client, db, s_tree, ops_tree, max_rounds=2, start_thm_id=1)

        rels, _ = discover_general_prop_relations(
            client, db, s_tree, ops_tree, thms_tree, max_relations=20
        )
        not_symm_rels = [r for r in rels if r.not_symm_thm is not None]
        assert len(not_symm_rels) >= 3

        for r in not_symm_rels:
            decl = db.get_declaration(r.not_symm_thm)
            assert decl is not None
            assert decl["name"].startswith("MG.Rel.NotSymm_")
            assert decl["used_axioms"] == []
            assert r.not_symm_witness is not None

        # Verify observational deduplication discards trivial True/False/Eq
        survivors, estats = enumerate_general_prop_relations(s_tree, ops_tree)
        assert estats["trivial_discarded"] > 0
        assert estats["non_trivial_survivors"] == len(survivors)

        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out
