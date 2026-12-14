"""Unit and integration tests for MathGenesis v4.3 Audit Rigor Upgrades:
1. Logically sound 3-state (Proved / Refuted / Unknown) classification with zero-axiom Lean refutations.
2. Zero-axiom Lean certification of non-degeneracy (non-constant, non-left/right-projection) & canonical Cayley key.
3. Zero-leakage held-out equation filtering via collect_lemma_exclude_keys.
4. Exact Connected-Component 0-1 Global MDL optimizer (including the 2-concept shared-dep case where greedy fails).
5. Non-degenerate quotient algebra discovery on BinTree (0,2) Op.0403 / Phi -> (Nat, +).
"""
from __future__ import annotations

from pathlib import Path

from engine.ast_types import PROP, app, apps, const
from engine.concept_invention import (
    detect_behavioral_partition,
    formalize_and_prove_concept,
    generate_heldout_equations,
)
from engine.infinite_inductive import (
    _normalize_subgoal,
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.quotient_algebra import (
    collect_lemma_exclude_keys,
    compute_global_unified_mdl_and_pareto,
    discover_quotient_algebra,
)
from engine.relation_engine import ensure_f1_eq_helpers


def test_exact_01_mdl_beats_greedy_on_shared_dependency_pair() -> None:
    """Verify the exact connected-component 0-1 MDL solver finds the global optimum in the
    exact counterexample cited by external audit §3: two concepts share a common dependency
    so adding either alone increases cost, whereas adding BOTH together reduces total MDL.
    """
    shared = frozenset({"MG.Base.T", "MG.Base.x"})
    g1 = const("MG.Base.T")
    g2 = const("MG.Base.T")

    # Shared helper of AST size 10 (type=1, val=9)
    shared_helper_val = apps(const("MG.Base.x"), *(const("MG.Base.x") for _ in range(4)))  # size=9
    base_pf_big = apps(const("MG.Base.x"), *(const("MG.Base.x") for _ in range(5)))  # size=11
    # Each alt proof has size 5 (saves 6 AST per goal), referencing MG.SharedHelper (size 10).
    # Adding 1 concept alone: -6 + 10 = +4 (greedy rejects!).
    # Adding BOTH concepts together: -12 + 10 = -2 (global optimum!).
    alt_pf_1 = apps(const("MG.SharedHelper"), const("MG.Base.x"), const("MG.Base.x"))  # size=5
    alt_pf_2 = apps(const("MG.SharedHelper"), const("MG.Base.x"), const("MG.Base.x"))  # size=5

    decls = {
        "MG.SharedHelper": (PROP, shared_helper_val),  # size = 1 + 9 = 10
    }
    op_records = [
        {
            "op_key": "op1",
            "concept_key": "c1",
            "goals": [{"goal_ast": g1, "baseline_proof_ast": base_pf_big, "concept_proof_ast": alt_pf_1}],
        },
        {
            "op_key": "op2",
            "concept_key": "c2",
            "goals": [{"goal_ast": g2, "baseline_proof_ast": base_pf_big, "concept_proof_ast": alt_pf_2}],
        },
    ]

    report = compute_global_unified_mdl_and_pareto(op_records, decls, shared, strict=True)
    sg = report["shared_goal_closure_mdl"]
    assert sg["is_exact_global_opt"] is True
    assert sg["is_exact_over_retained_candidates"] is True
    assert sg["optimizer_method"] == "exact_connected_component_all_candidates"
    assert sg["selected_concepts"] == ["c1", "c2"]
    assert sg["optimized_delta_ast"] == 2
    assert sg["dependency_graph_stats"]["max_concept_component_size"] == 2
    assert len(sg["amortization_analysis"]) == 2


def test_zero_leak_heldout_and_certified_non_degenerate_bintree_quotient(tmp_path: Path) -> None:
    """Verify:
    1. collect_lemma_exclude_keys guarantees zero overlap between baseline lemmas and held-out goals.
    2. BinTree (0,2) non-associative op elevates to an associative quotient algebra that is
       formally certified non-degenerate in zero-axiom Lean 4 (all 4 CertNon* theorems committed),
       and passes independent Lean 4 CLI verification.
    """
    db_path = tmp_path / "v43_bintree.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v43_bintree", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        schema = declare_infinite_schema(client, db, name="MG.T004", arity_sig=(0, 2))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=8)
        bops = [o for o in ops if o.arity == 2]
        lemmas, _ = discover_infinite_theorems(client, db, schema, ops)

        # Zero-leakage check
        excl = collect_lemma_exclude_keys(lemmas)
        for op in bops[:3]:
            heldout = generate_heldout_equations(schema, op, exclude_keys=excl, max_equations=10)
            for eq in heldout:
                nnv, nl, nr = _normalize_subgoal(eq.lhs_sym, eq.rhs_sym)
                assert (nnv, nl, nr) not in excl
                assert (nnv, nr, nl) not in excl

        # Locate the non-associative left-spine BinTree op: c0 -> y, c1 -> c1(ih0, y)
        target_branches = (("var", "y"), ("ctor", 1, (("var", "ih0"), ("var", "y"))))
        op = next(o for o in bops if o.branch_templates == target_branches)
        part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
        assert part_l.triggered is True
        concept = formalize_and_prove_concept(client, db, schema, op, part_l, concept_id=1)
        assert concept is not None

        qa = discover_quotient_algebra(
            client,
            db,
            concept,
            quot_id=1,
            baseline_lemmas=lemmas,
            extra_ops={o.name: o for o in ops},
            certify_refutations=True,
            certify_degeneracy=True,
        )
        assert qa.classification == "two_sided_quotient_algebra"
        assert qa.property_statuses["idem"] == "proved"
        assert qa.property_statuses["cong2"] == "proved"
        assert "assoc" in qa.elevated_law_kinds
        assert qa.degeneracy_certification["is_certified_non_degenerate"] is True
        assert qa.degeneracy_certification["degeneracy_class"] == "certified_non_degenerate"
        for k, thm in qa.degeneracy_certification["cert_theorems"].items():
            assert thm is not None, f"Missing Lean non-degeneracy certificate: {k}"
        assert qa.lean_certified_algebraic_class == "lean_certified_non_idempotent_monoid"
        assert qa.structure_signature["observationally_comm"] is True

        # Independent Lean 4 CLI verification of all committed declarations (including CertNon* theorems)
        exp = client.export_lean()
        assert exp.get("ok") is True
        cli_ok, cli_out = verify_lean_file_cli(exp["source"])
        assert cli_ok is True, cli_out
