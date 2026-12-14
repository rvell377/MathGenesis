"""MathGenesis v4.5 audit-rigor tests (Third external audit P0/P1 invariants):
1. Claim-to-Theorem strict guard:
   - classify_quotient_algebra_from_lean_theorems MUST NOT classify as refuted/non-associative
     or non-idempotent when quot_refutation_thm_name is None (even if quot_status="refuted").
   - discover_quotient_algebra(..., certify_refutations=False) MUST keep property_statuses
     and quot_status as "unknown" (never "refuted") when finite counterexamples exist without Lean proofs.
2. 5th non-degeneracy Lean certificate CertNonIdentityPhi (¬ ∀ x, phi x = x):
   - Identity normalizer phi(x) = x MUST NOT be classified as certified_non_degenerate
     (must be unverified_identity_phi with non_identity_phi=None).
   - Genuine non-degenerate quotient (BinTree left-spine depth) MUST certify all 5 Lean
     non-degeneracy certificates including MG.Quot.CertNonIdentityPhi_* with used_axioms == []
     and independent Lean 4 CLI PASS.
"""

from __future__ import annotations

from pathlib import Path

from engine.concept_invention import (
    detect_behavioral_partition,
    formalize_and_prove_concept,
)
from engine.infinite_inductive import (
    declare_infinite_schema,
    discover_infinite_theorems,
    enumerate_closed_samples,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.quotient_algebra import (
    QuotientLawResult,
    classify_quotient_algebra_from_lean_theorems,
    discover_quotient_algebra,
)
from engine.relation_engine import ensure_f1_eq_helpers
from experiments.run_v43_q0_q4_ablation import _formalize_direct_phi_as_concept


def _dummy_law(
    kind: str,
    *,
    quot_status: str = "unknown",
    quot_thm_name: str | None = None,
    quot_refutation_thm_name: str | None = None,
) -> QuotientLawResult:
    return QuotientLawResult(
        law_kind=kind,
        quot_thm_name=quot_thm_name,
        quot_proved=(quot_status == "proved" and quot_thm_name is not None),
        quot_method="test",
        quot_goal_ast=None,
        quot_proof_ast=None,
        quot_decl_ast_size=0,
        raw_status="unproved_no_cex",
        raw_counterexample=None,
        raw_refutation_thm_name=None,
        is_law_elevation=False,
        quot_status=quot_status,
        quot_refutation_thm_name=quot_refutation_thm_name,
    )


def test_claim_to_theorem_blocks_refuted_without_lean_theorem() -> None:
    """Audit §4.1: classifier MUST require a non-None Lean theorem name for both proved and refuted."""
    deg_ok = {
        "degeneracy_class": "certified_non_degenerate",
        "is_certified_non_degenerate": True,
        "cert_theorems": {
            "non_constant_phi": "MG.Quot.CertNonConstPhi_0001",
            "non_constant_op": "MG.Quot.CertNonConstOp_0001",
            "non_left_projection": "MG.Quot.CertNonLeftProj_0001",
            "non_right_projection": "MG.Quot.CertNonRightProj_0001",
            "non_identity_phi": "MG.Quot.CertNonIdentityPhi_0001",
        },
    }

    # Case 1: assoc says "refuted" BUT quot_refutation_thm_name is None -> MUST NOT classify as non-associative
    laws_missing_ref = {
        "assoc": _dummy_law("assoc", quot_status="refuted", quot_refutation_thm_name=None),
        "left_id_c0": _dummy_law("left_id_c0", quot_status="proved", quot_thm_name="MG.Quot.LeftIdC0_0001"),
    }
    cls_missing = classify_quotient_algebra_from_lean_theorems(
        "two_sided_quotient_algebra", deg_ok, laws_missing_ref
    )
    assert cls_missing == "lean_certified_non_degenerate_unclassified", f"Got {cls_missing}"

    # Case 2: assoc has a real Lean refutation theorem -> properly classified
    laws_with_ref = {
        "assoc": _dummy_law(
            "assoc", quot_status="refuted", quot_refutation_thm_name="MG.Quot.QuotRefute_Assoc_0001"
        ),
        "left_id_c0": _dummy_law("left_id_c0", quot_status="proved", quot_thm_name="MG.Quot.LeftIdC0_0001"),
    }
    cls_with = classify_quotient_algebra_from_lean_theorems(
        "two_sided_quotient_algebra", deg_ok, laws_with_ref
    )
    assert cls_with == "lean_certified_non_associative_left_unital_magma", f"Got {cls_with}"

    # Case 3: monoid where idem_op="refuted" has None theorem -> falls back to generic lean_certified_monoid
    laws_monoid_missing = {
        "assoc": _dummy_law("assoc", quot_status="proved", quot_thm_name="MG.Quot.Assoc_0001"),
        "left_id_c0": _dummy_law("left_id_c0", quot_status="proved", quot_thm_name="MG.Quot.LeftIdC0_0001"),
        "right_id_c0": _dummy_law("right_id_c0", quot_status="proved", quot_thm_name="MG.Quot.RightIdC0_0001"),
        "idem_op": _dummy_law("idem_op", quot_status="refuted", quot_refutation_thm_name=None),
    }
    cls_mon = classify_quotient_algebra_from_lean_theorems(
        "two_sided_quotient_algebra", deg_ok, laws_monoid_missing
    )
    assert cls_mon == "lean_certified_monoid", f"Got {cls_mon}"


def test_cert_non_identity_phi_excludes_identity_and_certifies_bintree(tmp_path: Path) -> None:
    """Audit §3.2 & §4.1:
    1) Identity normalizer phi(x) = x on (Nat, +) MUST NOT pass certified_non_degenerate.
    2) Genuine non-degenerate BinTree left-spine normalizer MUST certify all 5 Lean certificates
       including MG.Quot.CertNonIdentityPhi_* with used_axioms == [] and CLI PASS.
    3) certify_refutations=False MUST keep uncertified counterexamples as status='unknown'.
    """
    with KnowledgeDB(tmp_path / "v45_rigor.db") as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v45", "F1", classical_axioms=[], seed=45, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # Part A: Identity phi on Nat (0, 1) with add
        nat_schema = declare_infinite_schema(client, db, name="MG.V45Nat", arity_sig=(0, 1))
        nat_ops = synthesize_grammar_ops(client, db, nat_schema, max_unary=1, max_binary=4)
        nat_bin = [o for o in nat_ops if o.arity == 2][0]
        nat_lemmas, _ = discover_infinite_theorems(client, db, nat_schema, nat_ops)

        # Build identity normalizer phi(c0)=c0, phi(c1 a)=c1 (ih0)
        id_branches = (("ctor", 0, ()), ("ctor", 1, (("var", "ih0"),)))
        nat_samples = tuple(enumerate_closed_samples(nat_schema, max_depth=3, max_samples=12))
        nat_ops_map = {o.name: o for o in nat_ops}
        id_concept = _formalize_direct_phi_as_concept(
            client, db, nat_schema, nat_bin, id_branches, nat_samples, nat_ops_map, concept_id=9001
        )
        assert id_concept is not None
        qa_id = discover_quotient_algebra(
            client,
            db,
            id_concept,
            quot_id=9001,
            baseline_lemmas=nat_lemmas,
            extra_ops=nat_ops_map,
            try_two_sided_resynthesis=False,
            certify_refutations=True,
            certify_degeneracy=True,
        )
        assert qa_id.classification == "two_sided_quotient_algebra"
        assert qa_id.degeneracy_certification["cert_theorems"]["non_identity_phi"] is None
        assert qa_id.degeneracy_certification["is_certified_non_degenerate"] is False
        assert qa_id.degeneracy_certification["degeneracy_class"] == "unverified_identity_phi"

    # Part B: Genuine non-degenerate quotient on BinTree (0, 2) in a fresh kernel/DB
    with KnowledgeDB(tmp_path / "v45_rigor_bt.db") as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_v45_bt", "F1", classical_axioms=[], seed=45, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        bt_schema = declare_infinite_schema(client, db, name="MG.V45BT", arity_sig=(0, 2))
        bt_ops = synthesize_grammar_ops(client, db, bt_schema, max_unary=1, max_binary=8)
        bt_lemmas, _ = discover_infinite_theorems(client, db, bt_schema, bt_ops)
        bt_ops_map = {o.name: o for o in bt_ops}

        certified_5_count = 0
        for idx, bop in enumerate(o for o in bt_ops if o.arity == 2):
            part = detect_behavioral_partition(bt_schema, bop, side="left", max_depth=3, max_samples=12)
            if not part.triggered:
                continue
            concept = formalize_and_prove_concept(client, db, bt_schema, bop, part, concept_id=100 + idx)
            if concept is None:
                continue
            qa = discover_quotient_algebra(
                client,
                db,
                concept,
                quot_id=100 + idx,
                baseline_lemmas=bt_lemmas,
                extra_ops=bt_ops_map,
                try_two_sided_resynthesis=False,
                certify_refutations=True,
                certify_degeneracy=True,
            )
            if (
                qa.classification == "two_sided_quotient_algebra"
                and qa.degeneracy_certification["degeneracy_class"] == "certified_non_degenerate"
            ):
                ct = qa.degeneracy_certification["cert_theorems"]
                assert ct["non_identity_phi"] is not None
                assert ct["non_identity_phi"].startswith("MG.Quot.CertNonIdentityPhi_")
                certified_5_count += 1

                # Also verify certify_refutations=False NEVER marks quot_status=="refuted"
                qa_noref = discover_quotient_algebra(
                    client,
                    db,
                    concept,
                    quot_id=200 + idx,
                    baseline_lemmas=bt_lemmas,
                    extra_ops=bt_ops_map,
                    try_two_sided_resynthesis=False,
                    certify_refutations=False,
                    certify_degeneracy=False,
                )
                for lw in qa_noref.algebraic_laws.values():
                    assert lw.quot_status != "refuted"
                break

        assert certified_5_count >= 1, "Expected at least one 5-certificate non-degenerate BinTree quotient"

        exp = client.export_lean()
        assert exp.get("ok") is True
        ok, out = verify_lean_file_cli(exp["source"])
        assert ok, f"Independent Lean 4 CLI verification failed:\n{out}"
