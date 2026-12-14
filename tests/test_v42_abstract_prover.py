"""Unit and integration tests for MathGenesis v4.2 D1/D2/D3/D4 abstract prover and exact McNemar test."""
from __future__ import annotations

import math
from pathlib import Path
import tempfile

import pytest

from engine.abstract_prover import (
    AbstractTheoryProver,
    MatchedTheoryInstance,
    exact_two_sided_mcnemar_p,
    prove_d1_direct_transfer,
    prove_d2_abstract_rewrite,
    prove_d3_hybrid_induction,
    prove_d4_unified,
)
from engine.ast_types import app, apps, bvar, const, forall_, prove_decl
from engine.infinite_inductive import (
    ProvedEquation,
    _ast_to_sym,
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import EQ_NAME
from engine.theory_bundler import TheoryBundler, _lift_concrete_law, alpha_canonical_json


def test_exact_two_sided_mcnemar_p_values() -> None:
    assert exact_two_sided_mcnemar_p(0, 0) == 1.0
    assert exact_two_sided_mcnemar_p(1, 0) == 1.0
    assert exact_two_sided_mcnemar_p(0, 1) == 1.0
    assert exact_two_sided_mcnemar_p(5, 5) == 1.0

    # Must be strictly two-sided (2 * one-sided tail), never one-sided
    assert math.isclose(exact_two_sided_mcnemar_p(10, 0), 2.0 / 1024.0, rel_tol=1e-12)
    assert math.isclose(exact_two_sided_mcnemar_p(0, 10), 2.0 / 1024.0, rel_tol=1e-12)
    assert math.isclose(exact_two_sided_mcnemar_p(6, 0), 2.0 / 64.0, rel_tol=1e-12)
    assert math.isclose(exact_two_sided_mcnemar_p(8, 1), 2.0 * (1 + 9) / 512.0, rel_tol=1e-12)
    assert exact_two_sided_mcnemar_p(7, 2) == exact_two_sided_mcnemar_p(2, 7)

    with pytest.raises(ValueError):
        exact_two_sided_mcnemar_p(-1, 3)


def _eq_forall(carrier: str, num_vars: int, lhs: dict, rhs: dict) -> dict:
    T = const(carrier)
    prop = apps(const(EQ_NAME, [1]), T, lhs, rhs)
    for i in range(num_vars - 1, -1, -1):
        prop = forall_(T, prop, name=f"x{i}")
    return prop


def test_d2_d3_d4_zero_axiom_lean_verification() -> None:
    """End-to-end F1 Lean 4 kernel test for D1, D2 (multi-step bidirectional), D3, and D4."""
    with tempfile.TemporaryDirectory() as tmp:
        db_path = Path(tmp) / "test_v42.db"
        with KnowledgeDB(db_path) as db, KernelClient() as client:
            assert client.init("F1", classical_axioms=[]).get("ok")
            db.create_run("test_v42", "F1", classical_axioms=[], seed=42, reward_weights={}, lean_version="4.24.0")
            ensure_f1_eq_helpers(client, db)

            # Build 3 schemas named MG.Type.XXXX so TheoryBundler bundles abstract theories
            for idx, sig in enumerate([(0, 1), (0, 2), (0, 1, 2)], start=1):
                sc = declare_infinite_schema(client, db, name=f"MG.Type.{idx:04d}", arity_sig=sig)
                ops = synthesize_grammar_ops(client, db, sc, max_unary=4, max_binary=3, start_op_id=idx * 50)
                discover_infinite_theorems(
                    client, db, sc, ops, max_rounds=2, start_thm_id=idx * 50,
                    allow_induction=True, allow_lemma_reuse=True,
                )

            bundler = TheoryBundler(structural_only=True, drop_unused_var_laws=True, include_multi_op=False)
            bundles = bundler.discover_bundles(client, db, max_bundles=4)
            assert len(bundles) >= 1, "Expected at least one bundled abstract theory"

            prover = AbstractTheoryProver()
            reports = [prover.explore_theory(client, db, b, max_theorems=4, step=20) for b in bundles]

            # Now test on a fresh unseen schema (0, 1, 1)
            u_sc = declare_infinite_schema(client, db, name="MG.TestUnseen", arity_sig=(0, 1, 1))
            u_ops = synthesize_grammar_ops(client, db, u_sc, max_unary=3, max_binary=2, start_op_id=200)
            u_thms, _ = discover_infinite_theorems(client, db, u_sc, u_ops, max_rounds=2, start_thm_id=200)
            u_ops_dict = {o.name: o for o in u_ops}
            u1_names = {o.name for o in u_ops if o.arity == 1}
            b2_names = {o.name for o in u_ops if o.arity == 2}

            # Match a unary or binary bundle onto u_ops
            matched_insts: list[MatchedTheoryInstance] = []
            chosen_u1: str | None = None
            chosen_b2: str | None = None
            thm_ops = [(t, {op.name for op in u_ops if op.name in str(t.goal_ast)}) for t in u_thms]

            for b, _rep in zip(bundles, reports):
                if len(b.field_kinds) != 1:
                    continue
                req_arity = 1 if b.field_kinds[0] == "u1" else (2 if b.field_kinds[0] == "b2" else -1)
                if req_arity < 0:
                    continue
                target_sigs = [alpha_canonical_json(la) for la in b.law_asts]
                for op in u_ops:
                    if op.arity != req_arity:
                        continue
                    sig_map: dict[str, str] = {}
                    for t, t_ops in thm_ops:
                        if t_ops == {op.name}:
                            sig = alpha_canonical_json(_lift_concrete_law(t.goal_ast, u_sc.name, (op.name,)))
                            sig_map.setdefault(sig, t.name)
                    if all(s in sig_map for s in target_sigs):
                        matched_insts.append(
                            MatchedTheoryInstance(
                                theory=b,
                                op_names=(op.name,),
                                axiom_proofs=tuple(sig_map[s] for s in target_sigs),
                                transferred_theorems=(),
                            )
                        )
                        if req_arity == 1 and chosen_u1 is None:
                            chosen_u1 = op.name
                        if req_arity == 2 and chosen_b2 is None:
                            chosen_b2 = op.name

            assert len(matched_insts) >= 1, "Expected at least one matched abstract theory on unseen schema"

            # Pick a concrete multi-step target provable from the matched theory axioms:
            # If we have a unary idempotent op f (f(f(x)) = f(x)), prove f(f(f(f(x)))) = f(x) (3 steps!).
            # Otherwise if we have an associative binary op g, prove g(g(g(x,y),z),w) = g(x,g(y,g(z,w))).
            x0 = bvar(0)
            target_nv = 1
            if chosen_u1 is not None:
                f = const(chosen_u1)
                lhs = x0
                for _ in range(7):
                    lhs = app(f, lhs)
                rhs = app(f, x0)
            else:
                assert chosen_b2 is not None
                target_nv = 4
                g = const(chosen_b2)
                x, y, z, w = bvar(3), bvar(2), bvar(1), bvar(0)
                lhs = apps(g, apps(g, apps(g, x, y), z), w)
                rhs = apps(g, x, apps(g, y, apps(g, z, w)))
            target_prop = _eq_forall(u_sc.name, target_nv, lhs, rhs)

            # Test D2: Goal-directed bidirectional abstract rewrite + Lean verification
            pf_d2, meta_d2 = prove_d2_abstract_rewrite(
                carrier_name=u_sc.name,
                num_vars=target_nv,
                lhs_ast=lhs,
                rhs_ast=rhs,
                u1_names=u1_names,
                b2_names=b2_names,
                matched_instances=matched_insts,
                budget_sec=0.5,
                client=client,
                target_prop=target_prop,
                verify_decl_name="MG.Test.D2Target",
            )
            assert pf_d2 is not None, f"D2 failed to prove multi-step target: {meta_d2}"
            assert meta_d2["verified"] is True
            assert meta_d2["steps"] >= 2
            res_d2 = client.check_decl(prove_decl("MG.Test.D2Commit", target_prop, pf_d2), commit=True)
            assert res_d2.get("ok"), f"Lean rejected D2 proof: {res_d2}"
            assert res_d2.get("used_axioms") == [], f"D2 used axioms: {res_d2.get('used_axioms')}"

            # Test D3: Hybrid induction with concrete + transferred lemmas
            vnames = [f"v{i}" for i in range(target_nv)]
            lhs_sym = _ast_to_sym(lhs, u_sc, vnames, set(u_ops_dict.keys()))
            rhs_sym = _ast_to_sym(rhs, u_sc, vnames, set(u_ops_dict.keys()))
            transferred_peq = ProvedEquation(
                name="MG.Test.D2Commit",
                schema_name=u_sc.name,
                num_vars=target_nv,
                lhs_sym=lhs_sym,
                rhs_sym=rhs_sym,
                goal_ast=target_prop,
                method="abstract_transfer",
            )
            pf_d3, _ = prove_d3_hybrid_induction(
                schema=u_sc,
                ops_dict=u_ops_dict,
                num_vars=target_nv,
                lhs_sym=lhs_sym,
                rhs_sym=rhs_sym,
                concrete_lemmas=u_thms,
                transferred_lemmas=[transferred_peq],
                budget_sec=1.0,
            )
            assert pf_d3 is not None
            res_d3 = client.check_decl(prove_decl("MG.Test.D3Commit", target_prop, pf_d3), commit=True)
            assert res_d3.get("ok") and res_d3.get("used_axioms") == []

            # Test D4: Dynamic unified prover (should solve via D2 when D1 list is empty)
            pf_d4, strat_d4, _ = prove_d4_unified(
                carrier_name=u_sc.name,
                schema=u_sc,
                ops_dict=u_ops_dict,
                num_vars=target_nv,
                lhs_ast=lhs,
                rhs_ast=rhs,
                lhs_sym=lhs_sym,
                rhs_sym=rhs_sym,
                target_prop=target_prop,
                u1_names=u1_names,
                b2_names=b2_names,
                transferred_d1=[],
                matched_instances=matched_insts,
                concrete_lemmas=u_thms,
                transferred_lemmas=[],
                budget_sec=1.0,
            )
            assert pf_d4 is not None
            assert strat_d4 == "D2"
            res_d4 = client.check_decl(prove_decl("MG.Test.D4Commit", target_prop, pf_d4), commit=True)
            assert res_d4.get("ok") and res_d4.get("used_axioms") == []

            # Test D1 directly on exact match
            pf_d1, mk = prove_d1_direct_transfer(
                carrier_name=u_sc.name,
                num_vars=target_nv,
                lhs_ast=lhs,
                rhs_ast=rhs,
                target_prop=target_prop,
                transferred=[("MG.Test.D2Commit", target_nv, lhs, rhs, alpha_canonical_json(target_prop))],
                budget_sec=0.1,
            )
            assert pf_d1 is not None and mk == "exact"
