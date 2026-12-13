"""Unit tests for Phase 3 (v4.0-beta):
  (a) R_ex preorder (reflexivity + transitivity) on (0,1) in zero-axiom F1
  (b) R_cong equivalence (refl + symm + trans + compat) in zero-axiom F1
  (c) MG.Pred.IsHom + MG.Pred.IsHom_comp polymorphic composition theorem & 1-step instantiation in F1
  (d) ['b2', 'b2'] distributivity/interaction proof in F1
"""

from __future__ import annotations

from pathlib import Path

from engine.higher_order_predicates import (
    ISHOM_COMP_NAME,
    ISHOM_NAME,
    discover_general_cross_homomorphisms,
    ensure_ishom_predicate_and_comp,
    instantiate_ishom_comp_all,
    synthesize_cross_maps,
)
from engine.infinite_inductive import (
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.prop_relations import discover_prop_relations
from engine.relation_engine import ensure_f1_eq_helpers
from experiments.run_v40_prop_and_ishom import (
    discover_b2_b2_interactions,
    synthesize_derived_binary_ops,
)


def test_prop_relations_preorder_and_equivalence(tmp_path: Path) -> None:
    """Verify R_ex preorder (refl + trans) and R_cong equivalence (refl + symm + trans + compat) on (0,1) in F1."""
    db_path = tmp_path / "test_rels.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_rels", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        s_nat = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))
        ops = synthesize_grammar_ops(client, db, s_nat, max_unary=1, max_binary=2, start_op_id=1)
        thms, _ = discover_infinite_theorems(client, db, s_nat, ops, max_rounds=3, start_thm_id=1)

        rels = discover_prop_relations(client, db, s_nat, ops, thms)
        r_ex_list = [r for r in rels if r.kind == "R_ex"]
        r_cong_list = [r for r in rels if r.kind == "R_cong"]

        assert len(r_ex_list) >= 1
        assert any(r.is_preorder and r.refl_thm and r.trans_thm and not r.is_equivalence for r in r_ex_list)

        assert len(r_cong_list) >= 1
        assert any(
            r.is_equivalence and r.refl_thm and r.symm_thm and r.trans_thm and r.compat_thm
            for r in r_cong_list
        )

        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out


def test_ishom_predicate_and_polymorphic_comp_instantiation(tmp_path: Path) -> None:
    """Verify MG.Pred.IsHom, MG.Pred.IsHom_comp, deduplicated hom discovery, and 1-step instantiation in F1."""
    db_path = tmp_path / "test_ishom.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_ishom", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        info = ensure_ishom_predicate_and_comp(client, db)
        assert info["ishom_ok"] and info["ishom_comp_ok"]
        assert db.get_declaration(ISHOM_NAME) is not None
        assert db.get_declaration(ISHOM_COMP_NAME) is not None

        s3 = declare_infinite_schema(client, db, name="MG.Type.0003", arity_sig=(0, 1, 1, 1))
        s2 = declare_infinite_schema(client, db, name="MG.Type.0002", arity_sig=(0, 1, 1))
        s1 = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))

        ops3 = synthesize_grammar_ops(client, db, s3, max_unary=1, max_binary=2, start_op_id=1)
        ops2 = synthesize_grammar_ops(client, db, s2, max_unary=1, max_binary=2, start_op_id=10)
        ops1 = synthesize_grammar_ops(client, db, s1, max_unary=1, max_binary=2, start_op_id=20)

        thms2, _ = discover_infinite_theorems(client, db, s2, ops2, max_rounds=2, start_thm_id=1)
        thms1, _ = discover_infinite_theorems(client, db, s1, ops1, max_rounds=2, start_thm_id=50)

        maps_32 = synthesize_cross_maps(client, db, s3, s2, ops2, max_maps=3, start_map_id=1)
        maps_21 = synthesize_cross_maps(client, db, s2, s1, ops1, max_maps=3, start_map_id=10)

        res_32 = discover_general_cross_homomorphisms(
            client, db, s3, s2, ops3, ops2, thms2, maps_32, tag="32", start_tid=1
        )
        res_21 = discover_general_cross_homomorphisms(
            client, db, s2, s1, ops2, ops1, thms1, maps_21, tag="21", start_tid=1
        )

        # Verify canonical deduplication: no duplicate (map, op_src, op_dst) triples
        triples_32 = [(h["map"], h["op_src"], h["op_dst"]) for h in res_32["homomorphisms"]]
        triples_21 = [(h["map"], h["op_src"], h["op_dst"]) for h in res_21["homomorphisms"]]
        assert len(triples_32) == len(set(triples_32))
        assert len(triples_21) == len(set(triples_21))
        assert len(triples_32) >= 1 and len(triples_21) >= 1

        comp_insts = instantiate_ishom_comp_all(
            client, db, res_32["homomorphism_objs"], res_21["homomorphism_objs"], start_cid=1
        )
        assert len(comp_insts) >= 1
        assert all(inst["proof_steps"] == 1 and inst["instantiates"] == ISHOM_COMP_NAME for inst in comp_insts)

        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out


def test_b2_b2_distributivity_in_f1(tmp_path: Path) -> None:
    """Verify ['b2', 'b2'] distributivity interaction proof on (0,1) in zero-axiom F1."""
    db_path = tmp_path / "test_b2_b2.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_b2_b2", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        s_nat = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))
        base_ops = synthesize_grammar_ops(client, db, s_nat, max_unary=1, max_binary=2, start_op_id=1)
        thms, _ = discover_infinite_theorems(client, db, s_nat, base_ops, max_rounds=3, start_thm_id=1)

        derived_ops = synthesize_derived_binary_ops(client, db, s_nat, base_ops, max_derived=2, start_op_id=50)
        assert len(derived_ops) >= 1

        b2_laws = discover_b2_b2_interactions(client, db, s_nat, base_ops + derived_ops, thms, start_thm_id=1)
        assert any(law["law_kind"] in ("right_distrib", "left_distrib") for law in b2_laws)

        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out
