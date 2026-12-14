"""Unit and integration tests for MathGenesis v4.4 Audit Rigor Invariants:
1. All-candidate Exact MDL solver beats pre-pruning on the exact counterexample from External Audit §5.1
   (Baseline=100, Concept=40+dep100=140, Quotient=50+dep10=60 -> selects Quotient, cost 60).
2. Constant normalizer Q1 (phi(x) = c0) achieves 100% two_sided_quotient_algebra + proved_constant_phi
   with 0% non-degenerate, verified by independent Lean 4 CLI.
3. Polymorphic general lifting theorem MG.Lift.FactorL_OpIdem proved in zero-axiom Foundation-1
   and verified by independent Lean 4 CLI.
(Note: Dedicated Claim-to-Theorem negative-guard & CertNonIdentityPhi tests live in tests/test_v45_audit_rigor.py.)
"""
from __future__ import annotations

from pathlib import Path

from engine.ast_types import PROP, app, apps, const
from engine.infinite_inductive import (
    declare_infinite_schema,
    discover_infinite_theorems,
    enumerate_closed_samples,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.quotient_algebra import (
    compute_global_unified_mdl_and_pareto,
    discover_quotient_algebra,
    prove_general_lifting_theorems,
)
from engine.relation_engine import ensure_f1_eq_helpers
from experiments.run_v43_q0_q4_ablation import _formalize_direct_phi_as_concept


def test_exact_all_candidate_mdl_solves_audit_sec5_counterexample() -> None:
    """External Audit §5.1 counterexample:
    Baseline proof=100 (dep=0 -> total=100),
    Concept proof=40 (dep=100 -> total=140),
    Quotient proof=50 (dep=10 -> total=60).
    Pre-pruning to min(concept_pf, quotient_pf) discards Quotient (50 > 40) and yields 100.
    All-candidate exact solver MUST retain all 3 options and select Quotient (total=60)!
    """
    shared = frozenset({"MG.Base.T", "MG.Base.x"})
    g = const("MG.Base.T")  # size 1

    # Construct proof/dep ASTs with exact sizes:
    # apps(fn, a1, ..., ak) has size 2*k + 1.
    def _term_of_size(sz: int, head: str = "MG.Base.x") -> object:
        assert sz >= 1 and sz % 2 == 1
        k = (sz - 1) // 2
        return const(head) if k == 0 else apps(const(head), *(const("MG.Base.x") for _ in range(k)))

    # goal size = 1, so proof_decl_size = 1 + proof_val_size
    base_pf = _term_of_size(99)  # proof_decl_size = 100, deps = {}
    conc_pf = _term_of_size(39, head="MG.HeavyDep")  # proof_decl_size = 40
    quot_pf = _term_of_size(49, head="MG.LightDep")  # proof_decl_size = 50

    decls = {
        "MG.HeavyDep": (PROP, _term_of_size(99)),  # decl_size = 1 + 99 = 100
        "MG.LightDep": (PROP, _term_of_size(9)),   # decl_size = 1 + 9 = 10
    }
    op_records = [
        {
            "op_key": "op1",
            "concept_key": "c1",
            "goals": [
                {
                    "goal_ast": g,
                    "baseline_proof_ast": base_pf,
                    "concept_proof_ast": conc_pf,
                    "quotient_proof_ast": quot_pf,
                }
            ],
        }
    ]
    report = compute_global_unified_mdl_and_pareto(op_records, decls, shared, strict=True)
    sg = report["shared_goal_closure_mdl"]
    assert sg["is_exact_over_retained_candidates"] is True
    assert sg["baseline"]["total_mdl_ast"] == 100
    assert sg["global_optimized_concept"]["total_mdl_ast"] == 60
    assert sg["optimized_delta_ast"] == 40
    assert sg["selected_concepts"] == ["c1"]


def test_q1_constant_normalizer_100pct_certified_and_general_lifting_theorem(tmp_path: Path) -> None:
    """Verify:
    1. Constant normalizer phi(x) = c0 is 100% certified as two_sided_quotient_algebra
       with proved_constant_phi and is_certified_non_degenerate == False.
    2. Polymorphic lifting theorem MG.Lift.FactorL_OpIdem is proved in zero-axiom F1.
    3. All declarations pass independent Lean 4 CLI verification.
    """
    db_path = tmp_path / "v44_q1_lift.db"
    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v44_q1", "F1", classical_axioms=[], seed=44, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # 1. Polymorphic general lifting theorem
        lift_res = prove_general_lifting_theorems(client, db)
        assert len(lift_res) == 1
        assert lift_res[0]["name"] == "MG.Lift.FactorL_OpIdem"
        assert lift_res[0]["used_axioms"] == []

        # 2. Constant normalizer on (0, 1, 1) across multiple ops
        schema = declare_infinite_schema(client, db, name="MG.T001", arity_sig=(0, 1, 1))
        ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=4)
        lemmas, _ = discover_infinite_theorems(client, db, schema, ops)
        samples = tuple(enumerate_closed_samples(schema, max_depth=3, max_samples=12))
        all_ops_map = {o.name: o for o in ops}
        const_branches = tuple(("ctor", 0, ()) for _ in schema.arity_sig)

        bops = [o for o in ops if o.arity == 2]
        assert len(bops) >= 3
        for idx, op in enumerate(bops[:3], start=1):
            c = _formalize_direct_phi_as_concept(
                client, db, schema, op, const_branches, samples, all_ops_map, concept_id=idx
            )
            assert c is not None
            qa = discover_quotient_algebra(
                client,
                db,
                c,
                quot_id=idx,
                baseline_lemmas=lemmas,
                extra_ops=all_ops_map,
                try_two_sided_resynthesis=False,
                certify_refutations=True,
                certify_degeneracy=True,
            )
            assert qa.classification == "two_sided_quotient_algebra"
            assert qa.const_phi_thm_name is not None
            assert qa.degeneracy_certification["degeneracy_class"] == "proved_constant_phi"
            assert qa.degeneracy_certification["is_certified_non_degenerate"] is False
            assert qa.lean_certified_algebraic_class == "lean_certified_trivial_constant"

        exp = client.export_lean()
        assert exp.get("ok") is True
        cli_ok, cli_out = verify_lean_file_cli(exp["source"])
        assert cli_ok is True, cli_out
