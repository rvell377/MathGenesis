"""Unit tests for MathGenesis v4.2:
  1. Static AST/source verification that `engine/prop_relations.py` has ZERO `(0, 1)` or
     Nat-add `branch_templates` hardcodes in antisymmetry proving.
  2. Generic schema-agnostic algebraic antisymmetry prover verified in zero-axiom F1 Lean 4
     across `(0, 1)` Nat-add, `(0, 1, 1)` binary-string concat, `(0, 1, 1, 1)` ternary-string
     concat, and `(0, 2)` binary-tree right-spine grafting.
  3. Controlled depth-2 `Prop` grammar (`grammar_depth=2`): relational composition
     `Exists w, P(x, w) /\\ Q(w, y)`, joinability/meetability, and universal-implication
     specialization `forall w, P(x, w) -> P(y, w)` with independent `lean` CLI verification.
"""

from __future__ import annotations

import ast
from pathlib import Path

from engine.ast_types import arrow, const, define_decl
from engine.infinite_inductive import (
    InfiniteSchema,
    RecursiveOp,
    SymTerm,
    _build_recursor_op_ast,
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


def _declare_binary_op(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op_name: str,
    branch_templates: tuple[SymTerm, ...],
) -> RecursiveOp:
    """Declare a binary recursive op on ``schema`` in Lean F1 with zero axioms."""
    T = const(schema.name)
    op_ty = arrow(T, arrow(T, T))
    op_val = _build_recursor_op_ast(schema, 2, branch_templates)
    res = client.check_decl(define_decl(op_name, op_ty, op_val), commit=True)
    assert res.get("ok"), f"Failed to declare {op_name}: {res}"
    assert res.get("used_axioms") == []
    db.record_declaration(
        "def",
        op_name,
        op_ty,
        value_ast=op_val,
        used_axioms=[],
        origin="search",
        dependencies=[(schema.name, "type_uses")],
    )
    return RecursiveOp(op_name, schema.name, 2, branch_templates, op_val)


def test_no_schema_or_nat_add_hardcodes_in_antisymm() -> None:
    """Static AST + source check: ZERO `(0, 1)` or `branch_templates` hardcodes in prop_relations.py."""
    src_path = Path("engine/prop_relations.py")
    src = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(src_path))

    # 1. No literal `(0, 1)` tuple comparison anywhere in engine/prop_relations.py
    assert "arity_sig == (0, 1)" not in src
    assert "branch_templates" not in src
    assert "_build_unary_ctor_projector" not in src

    # 2. AST walk inside _build_general_antisymm_proof and its helpers
    target_fns = {
        "_build_general_antisymm_proof",
        "_build_left_cancellation_proof",
        "_build_zero_sum_free_left_proof",
        "_build_path_projector",
    }
    found_fns: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name in target_fns:
            found_fns.add(node.name)
            for sub in ast.walk(node):
                if isinstance(sub, ast.Attribute) and sub.attr == "branch_templates":
                    raise AssertionError(f"Found forbidden branch_templates check in {node.name}")
                if isinstance(sub, ast.Compare):
                    seg = ast.get_source_segment(src, sub) or ""
                    assert "(0, 1)" not in seg, f"Found forbidden (0, 1) check in {node.name}: {seg}"
                    assert "arity_sig ==" not in seg, f"Found forbidden arity_sig equality in {node.name}: {seg}"
    assert found_fns == target_fns


def test_generic_antisymm_across_multiple_schemas_zero_axioms(tmp_path: Path) -> None:
    """Exact same generic algebraic antisymmetry prover works on (0,1), (0,1,1), (0,1,1,1), and (0,2)."""
    db_path = tmp_path / "test_v42_antisymm.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v42_antisymm", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # 1. (0, 1): Nat-like addition
        s_nat = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1))
        op_add = _declare_binary_op(
            client, db, s_nat, "MG.Op.0001", (("var", "y"), ("ctor", 1, (("var", "ih0"),)))
        )
        thms_nat, _ = discover_infinite_theorems(client, db, s_nat, [op_add], max_rounds=2, start_thm_id=1)
        rels_nat, _ = discover_general_prop_relations(
            client, db, s_nat, [op_add], thms_nat, include_not=False, include_and=False, max_relations=16
        )
        po_nat = [r for r in rels_nat if r.classification == "partial_order"]
        assert len(po_nat) >= 1
        assert any(r.antisymm_thm and r.refl_thm and r.trans_thm and r.not_symm_thm for r in po_nat)

        # 2. (0, 1, 1): Binary-string free-monoid concatenation -> prefix partial order
        s_bin = declare_infinite_schema(client, db, name="MG.Type.0002", arity_sig=(0, 1, 1))
        op_concat2 = _declare_binary_op(
            client,
            db,
            s_bin,
            "MG.Op.0002",
            (("var", "y"), ("ctor", 1, (("var", "ih0"),)), ("ctor", 2, (("var", "ih0"),))),
        )
        thms_bin, _ = discover_infinite_theorems(client, db, s_bin, [op_concat2], max_rounds=2, start_thm_id=100)
        rels_bin, _ = discover_general_prop_relations(
            client, db, s_bin, [op_concat2], thms_bin, include_not=False, include_and=False, max_relations=16
        )
        po_bin = [r for r in rels_bin if r.classification == "partial_order"]
        assert len(po_bin) >= 1, f"Expected prefix partial_order on (0,1,1), got: {[(r.classification, r.formula) for r in rels_bin]}"
        assert any(r.antisymm_thm and r.refl_thm and r.trans_thm and r.not_symm_thm for r in po_bin)

        # 3. (0, 1, 1, 1): Ternary-string free-monoid concatenation -> prefix partial order
        s_tern = declare_infinite_schema(client, db, name="MG.Type.0003", arity_sig=(0, 1, 1, 1))
        op_concat3 = _declare_binary_op(
            client,
            db,
            s_tern,
            "MG.Op.0003",
            (
                ("var", "y"),
                ("ctor", 1, (("var", "ih0"),)),
                ("ctor", 2, (("var", "ih0"),)),
                ("ctor", 3, (("var", "ih0"),)),
            ),
        )
        thms_tern, _ = discover_infinite_theorems(client, db, s_tern, [op_concat3], max_rounds=2, start_thm_id=200)
        rels_tern, _ = discover_general_prop_relations(
            client, db, s_tern, [op_concat3], thms_tern, include_not=False, include_and=False, max_relations=16
        )
        po_tern = [r for r in rels_tern if r.classification == "partial_order"]
        assert len(po_tern) >= 1, f"Expected prefix partial_order on (0,1,1,1), got: {[(r.classification, r.formula) for r in rels_tern]}"
        assert any(r.antisymm_thm and r.refl_thm and r.trans_thm for r in po_tern)

        # 4. (0, 2): Binary-tree right-spine grafting -> partial order via binary-ctor path projector
        s_tree = declare_infinite_schema(client, db, name="MG.Type.0004", arity_sig=(0, 2))
        op_graft = _declare_binary_op(
            client,
            db,
            s_tree,
            "MG.Op.0004",
            (("var", "y"), ("ctor", 1, (("var", "x0"), ("var", "ih1")))),
        )
        thms_tree, _ = discover_infinite_theorems(client, db, s_tree, [op_graft], max_rounds=2, start_thm_id=300)
        rels_tree, _ = discover_general_prop_relations(
            client, db, s_tree, [op_graft], thms_tree, include_not=False, include_and=False, max_relations=16
        )
        po_tree = [r for r in rels_tree if r.classification == "partial_order"]
        assert len(po_tree) >= 1, f"Expected grafting partial_order on (0,2), got: {[(r.classification, r.formula) for r in rels_tree]}"
        assert any(r.antisymm_thm and r.refl_thm and r.trans_thm for r in po_tree)

        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out


def test_depth2_prop_grammar_relational_composition_and_specialization(tmp_path: Path) -> None:
    """Verify grammar_depth=2 generates and Lean-verifies relational compositions & specialization preorders."""
    db_path = tmp_path / "test_v42_depth2.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v42_depth2", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        s_str = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1, 1))
        ops_str = synthesize_grammar_ops(client, db, s_str, max_unary=2, max_binary=2, start_op_id=1)
        thms_str, _ = discover_infinite_theorems(client, db, s_str, ops_str, max_rounds=2, start_thm_id=1)

        # Depth-1 vs Depth-2 enumeration comparison
        surv_d1, stats_d1 = enumerate_general_prop_relations(s_str, ops_str, grammar_depth=1)
        surv_d2, stats_d2 = enumerate_general_prop_relations(s_str, ops_str, grammar_depth=2)
        assert stats_d1["depth2_candidates_enumerated"] == 0
        assert stats_d2["depth2_candidates_enumerated"] > 0
        assert stats_d2["total_candidates_enumerated"] > stats_d1["total_candidates_enumerated"]
        assert len(surv_d2) >= len(surv_d1)

        # Full discovery at grammar_depth=2
        rels_d2, d2_enum = discover_general_prop_relations(
            client, db, s_str, ops_str, thms_str, grammar_depth=2, max_relations=36
        )
        assert d2_enum["depth2_survivors"] >= 1
        d2_rels = [r for r in rels_d2 if r.kind in ("exists_and", "forall_imp")]
        assert len(d2_rels) >= 1, f"Expected depth-2 relations, got kinds: {[r.kind for r in rels_d2]}"

        # Verify at least one depth-2 relation has Lean-proved properties or NotSymm
        assert any(r.refl_thm or r.symm_thm or r.trans_thm or r.not_symm_thm for r in d2_rels)
        # Verify at least one relational composition / exists_and formula is Lean-defined
        assert any(r.kind == "exists_and" for r in d2_rels) or any(r.kind == "forall_imp" for r in d2_rels)

        # Also verify on (0, 0, 1) which produces rich depth-2 relations
        s_two = declare_infinite_schema(client, db, name="MG.Type.0002", arity_sig=(0, 0, 1))
        ops_two = synthesize_grammar_ops(client, db, s_two, max_unary=2, max_binary=2, start_op_id=20)
        thms_two, _ = discover_infinite_theorems(client, db, s_two, ops_two, max_rounds=2, start_thm_id=100)
        rels_two_d2, _ = discover_general_prop_relations(
            client, db, s_two, ops_two, thms_two, grammar_depth=2, max_relations=36
        )
        assert any(r.kind in ("exists_and", "forall_imp") for r in rels_two_d2)

        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out
