"""Unit tests for MathGenesis v4.1 Fix 4:
  (a) Automated Plotkin AST anti-unification (`anti_unify_cross_equations`)
      autonomously abstracts BOTH `h(f(x, y)) = g(h(x), h(y))` AND non-homomorphism
      patterns into `MG.Pred.Abs_*` with ZERO hardcoded `MG.Pred.IsHom` AST.
  (b) Generic bounded BFS equational proof search (`synthesize_polymorphic_composition_proof`)
      synthesizes polymorphic composition proofs `MG.Pred.Abs_*_comp` in zero-axiom `F1`
      using ONLY `{H1, H2, eq_refl, eq_symm, eq_trans, congr_arg, congr_arg2}`,
      instantiates them in 1 step, and rejects non-composable predicates (negative control).
  (c) 100% independent `lean` CLI verification with `used_axioms == []`.
"""

from __future__ import annotations

from pathlib import Path

from engine.ast_types import PROP, TYPE0, app, apps, arrow, bvar, const, define_decl, forall_, lam
from engine.higher_order_predicates import (
    ISHOM_COMP_NAME,
    ISHOM_NAME,
    anti_unify_ast,
    anti_unify_cross_equations,
    discover_general_cross_homomorphisms,
    instantiate_abstract_comp_all,
    synthesize_cross_maps,
    synthesize_polymorphic_composition_proof,
)
from engine.infinite_inductive import (
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import EQ_NAME


def test_plotkin_anti_unify_ast_unit() -> None:
    """Verify Plotkin anti-unification recovers shared skeleton and distinct meta-variables."""
    t1 = apps(const("h1"), apps(const("f1"), bvar(1), bvar(0)))
    t2 = apps(const("h2"), apps(const("f2"), bvar(1), bvar(0)))
    au, subst = anti_unify_ast(t1, t2)
    assert len(subst) == 2
    assert au["tag"] == "app"
    assert au["fn"]["tag"] == "meta"
    assert au["arg"]["tag"] == "app"
    assert au["arg"]["arg"] == bvar(0)


def test_anti_unify_and_generic_comp_search_in_f1(tmp_path: Path) -> None:
    """Verify:
    (a) Anti-unifier autonomously abstracts BOTH homomorphism `h(f(x,y)) = g(h(x),h(y))`
        AND at least one non-homomorphism pattern without hardcoded `MG.Pred.IsHom`.
    (b) Generic bounded equational BFS synthesizes polymorphic composition proofs in
        zero-axiom F1 and instantiates them in 1 step.
    (c) Negative control: anti-homomorphism `h(f(x,y)) = g(h(y),h(x))` is NOT closed
        under composition and is rejected by BFS.
    """
    db_path = tmp_path / "test_v41_ho.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v41_ho", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # Confirm NO hardcoded MG.Pred.IsHom / MG.Pred.IsHom_comp exists
        assert db.get_declaration(ISHOM_NAME) is None
        assert db.get_declaration(ISHOM_COMP_NAME) is None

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

        all_eqs = res_32["proved_equations"] + res_21["proved_equations"]
        assert len(all_eqs) >= 10

        # (a) Autonomous Plotkin AST anti-unification -> MG.Pred.Abs_*
        abs_preds = anti_unify_cross_equations(client, db, all_eqs, min_instances=2, start_abs_id=1)
        assert len(abs_preds) >= 2
        assert db.get_declaration(ISHOM_NAME) is None

        hom_preds = [p for p in abs_preds if p.is_homomorphism_shape]
        non_hom_preds = [p for p in abs_preds if not p.is_homomorphism_shape]
        assert len(hom_preds) == 1, f"Expected 1 autonomously abstracted hom predicate, got {hom_preds}"
        assert len(non_hom_preds) >= 1, "Expected >= 1 autonomously abstracted non-homomorphism predicate"

        hom_pred = hom_preds[0]
        assert set(hom_pred.plotkin_varied_roles) == {"A", "B", "f", "g", "h"}

        # (b) Generic bounded equational BFS composition proof search
        hom_comp = synthesize_polymorphic_composition_proof(
            client, db, hom_pred.name, hom_pred.value_ast, max_depth=3
        )
        assert hom_comp["found"] is True
        assert hom_comp["verified"] is True
        assert hom_comp["proof_depth"] == 2
        assert hom_comp["used_axioms"] == []

        # 1-step polymorphic instantiation on composable concrete pairs
        hom_insts = instantiate_abstract_comp_all(
            client, db, hom_pred, hom_comp["comp_theorem_name"], start_cid=1
        )
        assert len(hom_insts) >= 1
        assert all(
            inst["proof_steps"] == 1 and inst["instantiates"] == hom_comp["comp_theorem_name"]
            for inst in hom_insts
        )

        # Also prove composition for at least one non-homomorphism abstracted predicate
        non_hom_comp_proved = False
        for nhp in non_hom_preds:
            nh_comp = synthesize_polymorphic_composition_proof(
                client, db, nhp.name, nhp.value_ast, max_depth=3
            )
            if nh_comp["verified"]:
                non_hom_comp_proved = True
                assert nh_comp["used_axioms"] == []
                break
        assert non_hom_comp_proved

        # (c) Negative control: anti-homomorphism `h(f(x, y)) = g(h(y), h(x))` is NOT closed under composition
        f_ty = arrow(bvar(1), arrow(bvar(1), bvar(1)))
        g_ty = arrow(bvar(1), arrow(bvar(1), bvar(1)))
        h_ty = arrow(bvar(3), bvar(2))
        anti_ty = forall_(
            TYPE0,
            forall_(
                TYPE0,
                forall_(f_ty, forall_(g_ty, forall_(h_ty, PROP, name="h"), name="g"), name="f"),
                name="B",
            ),
            name="A",
        )
        anti_eq = apps(
            const(EQ_NAME, [1]),
            bvar(5),
            app(bvar(2), apps(bvar(4), bvar(1), bvar(0))),
            apps(bvar(3), app(bvar(2), bvar(0)), app(bvar(2), bvar(1))),
        )
        anti_val = lam(
            TYPE0,
            lam(
                TYPE0,
                lam(
                    f_ty,
                    lam(
                        g_ty,
                        lam(h_ty, forall_(bvar(4), forall_(bvar(5), anti_eq, name="y"), name="x"), name="h"),
                        name="g",
                    ),
                    name="f",
                ),
                name="B",
            ),
            name="A",
        )
        chk_anti = client.check_decl(define_decl("MG.Pred.TestAntiHom", anti_ty, anti_val), commit=True)
        assert chk_anti.get("ok") and not chk_anti.get("used_axioms")
        anti_comp = synthesize_polymorphic_composition_proof(
            client, db, "MG.Pred.TestAntiHom", anti_val, max_depth=3
        )
        assert anti_comp["found"] is False
        assert anti_comp["verified"] is False

        # Independent Lean CLI verification + zero axioms audit
        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out
