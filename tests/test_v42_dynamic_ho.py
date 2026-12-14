"""Unit and integration tests for MathGenesis v4.2 Dynamic-Signature Dependent
Telescope Anti-Unification (`engine/dynamic_ho_predicates.py`).

Verifies:
  1. ZERO hardcoded `const_to_role`, `__ROLE_`, `role_base_idx`, or fixed 5-arg
     signature assumptions in `engine/dynamic_ho_predicates.py`.
  2. Alpha-equivalence deduplication of discovered predicates.
  3. Dynamic dependent telescope inference + zero-axiom `F1` Lean 4 verification
     across a heterogeneous theorem pool spanning:
       - 3-binder single-type endomorphisms (`(T0 : Type) (v0 : ...) (v1 : T0 -> T0)`)
       - 5-binder unary-op homomorphisms (`(T0 T1 : Type) (v0 : T0 -> T0) (v1 : T1 -> T1) (v2 : T0 -> T1)`)
       - 5-binder binary-op homomorphisms (`(T0 T1 : Type) (v0 : T0 -> T0 -> T0) (v1 : T1 -> T1 -> T1) (v2 : T0 -> T1)`)
       - 5-binder relation-preserving monotone maps (`(T0 T1 : Type) (v0 : T0 -> T0 -> Prop) (v1 : T1 -> T1 -> Prop) (v2 : T0 -> T1)`)
         where carrier `T1` does NOT appear in the theorem body and is inferred
         purely via recursive type-level anti-unification!
       - 7-binder 2-op structure homomorphisms (`And (unary hom) (binary hom)`)
  4. Generic polymorphic composition theorem synthesis & 1-step instantiation
     for BOTH 2-carrier predicates and 1-carrier endomorphisms, plus negative
     control rejection of non-composable anti-homomorphisms.
  5. 100% independent `lean` CLI verification with `used_axioms == []`.
"""

from __future__ import annotations

from pathlib import Path

from engine.ast_types import PROP, TYPE0, app, apps, arrow, bvar, const, define_decl, forall_, lam
from engine.dynamic_ho_predicates import (
    ConcreteTheorem,
    alpha_canonical_key,
    discover_dynamic_predicates,
    discover_single_type_endomorphisms,
    discover_unary_homomorphisms,
    derive_relation_monotone_maps,
    derive_two_op_homomorphisms,
    instantiate_dynamic_composition_all,
    synthesize_dynamic_composition_proof,
)
from engine.higher_order_predicates import (
    _homomorphism_orientation,
    discover_general_cross_homomorphisms,
    synthesize_cross_maps,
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


def test_zero_hardcoded_role_tables_in_dynamic_module() -> None:
    """Audit `engine/dynamic_ho_predicates.py` to guarantee zero hardcoded role
    tables or fixed 5-argument signature assumptions."""
    src_path = Path(__file__).resolve().parent.parent / "engine" / "dynamic_ho_predicates.py"
    code = src_path.read_text(encoding="utf-8")
    # Strip docstring header so explanatory contrast text isn't matched
    body_start = code.index("from __future__ import annotations")
    code_body = code[body_start:]
    for forbidden in ("const_to_role", "__ROLE_", "role_base_idx", "MG.Pred.IsHom"):
        assert forbidden not in code_body, f"Forbidden hardcoded token found: {forbidden}"


def test_alpha_equivalence_key() -> None:
    """Alpha-equivalent ASTs with different binder names produce the exact same key."""
    t1 = forall_(TYPE0, forall_(arrow(bvar(0), bvar(0)), PROP, name="f"), name="A")
    t2 = forall_(TYPE0, forall_(arrow(bvar(0), bvar(0)), PROP, name="op"), name="Alpha")
    assert alpha_canonical_key(t1) == alpha_canonical_key(t2)


def test_dynamic_telescope_all_shapes_and_composition_in_f1(tmp_path: Path) -> None:
    """End-to-end test over a heterogeneous pool of Lean-proved theorems spanning
    5 distinct mathematical shapes + generic composition + negative control + Lean CLI."""
    db_path = tmp_path / "test_v42_dyno.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v42_dyno", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # Declare 3 infinite schemas so cross-type chains T3 -> T2 -> T1 exist
        s3 = declare_infinite_schema(client, db, name="MG.Type.0003", arity_sig=(0, 1, 1, 1))
        s2 = declare_infinite_schema(client, db, name="MG.Type.0002", arity_sig=(0, 1, 1))
        s1 = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))

        ops3 = synthesize_grammar_ops(client, db, s3, max_unary=2, max_binary=2, start_op_id=1)
        ops2 = synthesize_grammar_ops(client, db, s2, max_unary=2, max_binary=2, start_op_id=10)
        ops1 = synthesize_grammar_ops(client, db, s1, max_unary=2, max_binary=2, start_op_id=20)

        thms3, _ = discover_infinite_theorems(client, db, s3, ops3, max_rounds=2, start_thm_id=1)
        thms2, _ = discover_infinite_theorems(client, db, s2, ops2, max_rounds=2, start_thm_id=50)
        thms1, _ = discover_infinite_theorems(client, db, s1, ops1, max_rounds=2, start_thm_id=100)

        # Cross-type maps T3 -> T2 and T2 -> T1
        maps_32 = synthesize_cross_maps(client, db, s3, s2, ops2, max_maps=3, start_map_id=1)
        maps_21 = synthesize_cross_maps(client, db, s2, s1, ops1, max_maps=3, start_map_id=10)

        # Self-maps for single-type endomorphisms on s2 and s1
        self_maps_2 = synthesize_cross_maps(client, db, s2, s2, ops2, max_maps=3, start_map_id=20)
        self_maps_1 = synthesize_cross_maps(client, db, s1, s1, ops1, max_maps=3, start_map_id=30)

        # 1. Binary-op homomorphisms
        bin_32 = discover_general_cross_homomorphisms(
            client, db, s3, s2, ops3, ops2, thms2, maps_32, tag="32", start_tid=1
        )
        bin_21 = discover_general_cross_homomorphisms(
            client, db, s2, s1, ops2, ops1, thms1, maps_21, tag="21", start_tid=1
        )
        all_bin_eqs = bin_32["proved_equations"] + bin_21["proved_equations"]
        bin_theorems = [
            ConcreteTheorem(name=e.theorem_name, type_ast=e.goal_ast, category="binary_hom")
            for e in all_bin_eqs
        ]

        # 2. Unary-op homomorphisms
        uhom_32 = discover_unary_homomorphisms(
            client, db, s3, s2, ops3, ops2, thms2, maps_32, tag="32", start_tid=1
        )
        uhom_21 = discover_unary_homomorphisms(
            client, db, s2, s1, ops2, ops1, thms1, maps_21, tag="21", start_tid=1
        )
        all_uhoms = uhom_32 + uhom_21
        assert len(all_uhoms) >= 2, f"Expected >= 2 unary homs, got {len(all_uhoms)}"

        # 3. Single-type endomorphisms (unary & binary)
        endo_2 = discover_single_type_endomorphisms(
            client, db, s2, ops2, thms2, self_maps_2, tag="s2", start_tid=1
        )
        endo_1 = discover_single_type_endomorphisms(
            client, db, s1, ops1, thms1, self_maps_1, tag="s1", start_tid=1
        )
        all_uendos = endo_2["unary_endos"] + endo_1["unary_endos"]
        all_bendos = endo_2["binary_endos"] + endo_1["binary_endos"]
        assert len(all_uendos) + len(all_bendos) >= 2, "Expected >= 2 single-type endomorphisms"

        # 4. Relation-preserving monotone maps (carrier B hidden in types!)
        schemas_by_name = {s.name: s for s in (s3, s2, s1)}
        ops_by_name = {op.name: op for op in (ops3 + ops2 + ops1)}
        mono_res = derive_relation_monotone_maps(
            client, db, schemas_by_name, ops_by_name, all_bin_eqs, start_tid=1
        )
        all_monos = mono_res["theorems"]
        assert len(all_monos) >= 2, f"Expected >= 2 relation monotone maps, got {len(all_monos)}"

        # 5. 2-op structure homomorphisms (7-binder telescope!)
        true_bin_homs = [
            ConcreteTheorem(name=e.theorem_name, type_ast=e.goal_ast, category="binary_hom")
            for e in all_bin_eqs
            if _homomorphism_orientation(e.lhs_gterm, e.rhs_gterm) is not None
        ]
        all_two_op = derive_two_op_homomorphisms(
            client, db, all_uhoms, true_bin_homs, start_tid=1
        )
        assert len(all_two_op) >= 2, f"Expected >= 2 two-op structure homs, got {len(all_two_op)}"

        # Feed the ENTIRE heterogeneous pool into the single signature-agnostic anti-unifier!
        mixed_pool = bin_theorems + all_uhoms + all_uendos + all_bendos + all_monos + all_two_op
        preds = discover_dynamic_predicates(client, db, mixed_pool, min_instances=2, start_pred_id=1)

        # Verify distinct binder arities and shapes were inferred autonomously!
        arities = {p.arity for p in preds}
        assert 3 in arities, f"Expected 3-binder endomorphism predicate, got signatures: {[p.signature_summary for p in preds]}"
        assert 5 in arities, f"Expected 5-binder predicates, got signatures: {[p.signature_summary for p in preds]}"
        assert 7 in arities, f"Expected 7-binder 2-op hom predicate, got signatures: {[p.signature_summary for p in preds]}"

        # Verify specific shapes in the discovered predicates
        has_endo_3 = any(p.arity == 3 and p.num_carriers == 1 for p in preds)
        has_unary_hom_5 = any(
            p.arity == 5 and p.num_carriers == 2 and "T0 -> T0)" in p.signature_summary and "T1 -> T1)" in p.signature_summary
            for p in preds
        )
        has_binary_hom_5 = any(
            p.arity == 5 and p.num_carriers == 2 and "T0 -> T0 -> T0)" in p.signature_summary and "T1 -> T1 -> T1)" in p.signature_summary
            for p in preds
        )
        has_rel_mono_5 = any(
            p.arity == 5 and p.num_carriers == 2 and "T0 -> T0 -> Prop)" in p.signature_summary and "T1 -> T1 -> Prop)" in p.signature_summary
            for p in preds
        )
        has_two_op_7 = any(p.arity == 7 and p.num_carriers == 2 for p in preds)

        assert has_endo_3, "Missing 3-binder single-type endomorphism predicate"
        assert has_unary_hom_5, "Missing 5-binder unary-op homomorphism predicate"
        assert has_binary_hom_5, "Missing 5-binder binary-op homomorphism predicate"
        assert has_rel_mono_5, "Missing 5-binder relation-preserving monotone map predicate"
        assert has_two_op_7, "Missing 7-binder 2-op structure homomorphism predicate"

        # Synthesize and verify generic polymorphic composition theorems across ALL shapes!
        verified_comp_shapes: set[str] = set()
        total_instantiations = 0
        for p in preds:
            comp = synthesize_dynamic_composition_proof(client, db, p, max_depth=3)
            if comp.get("verified"):
                assert comp["used_axioms"] == []
                if p.arity == 3 and p.num_carriers == 1:
                    verified_comp_shapes.add("endo_3")
                elif p.arity == 5 and "T0 -> T0 -> Prop)" in p.signature_summary:
                    verified_comp_shapes.add("rel_mono_5")
                elif p.arity == 5 and "T0 -> T0 -> T0)" in p.signature_summary:
                    verified_comp_shapes.add("binary_hom_5")
                elif p.arity == 5 and "T0 -> T0)" in p.signature_summary:
                    verified_comp_shapes.add("unary_hom_5")
                elif p.arity == 7:
                    verified_comp_shapes.add("two_op_7")

                insts = instantiate_dynamic_composition_all(client, db, p, comp, start_cid=1, max_instantiations=5)
                assert all(inst["proof_steps"] == 1 and inst["used_axioms"] == [] for inst in insts)
                total_instantiations += len(insts)

        assert {"endo_3", "unary_hom_5", "binary_hom_5", "rel_mono_5", "two_op_7"}.issubset(
            verified_comp_shapes
        ), f"Missing verified composition theorems; got: {verified_comp_shapes}"
        assert total_instantiations >= 4, f"Expected >= 4 1-step composed instantiations, got {total_instantiations}"

        # Negative control: anti-homomorphism `h(f(x, y)) = g(h(y), h(x))` must NOT compose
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
        anti_body = forall_(bvar(4), forall_(bvar(5), anti_eq, name="y"), name="x")
        anti_val = lam(
            TYPE0,
            lam(
                TYPE0,
                lam(f_ty, lam(g_ty, lam(h_ty, anti_body, name="h"), name="g"), name="f"),
                name="B",
            ),
            name="A",
        )
        chk = client.check_decl(define_decl("MG.DynPred.TestAntiHom", anti_ty, anti_val), commit=True)
        assert chk.get("ok") and not chk.get("used_axioms")

        from engine.dynamic_ho_predicates import DynamicPredicate, TelescopeBinder

        anti_pred = DynamicPredicate(
            name="MG.DynPred.TestAntiHom",
            binders=(
                TelescopeBinder("T0", TYPE0, "?v0", True, 0, True),
                TelescopeBinder("T1", TYPE0, "?v1", True, 0, True),
                TelescopeBinder("v0", f_ty, "?v2", True, 1, False),
                TelescopeBinder("v1", g_ty, "?v3", True, 1, False),
                TelescopeBinder("v2", h_ty, "?v4", True, 1, False),
            ),
            type_ast=anti_ty,
            value_ast=anti_val,
            body_ast=anti_body,
            instances=(),
            instance_arg_tuples=(),
            distinct_instances=0,
            alpha_key="test_anti",
            signature_summary="(T0 : Type) (T1 : Type) (v0 : T0 -> T0 -> T0) (v1 : T1 -> T1 -> T1) (v2 : T0 -> T1)",
        )
        anti_comp = synthesize_dynamic_composition_proof(client, db, anti_pred, max_depth=3)
        assert anti_comp["found"] is False
        assert anti_comp["verified"] is False

        # Independent Lean CLI verification + zero axioms audit
        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out
