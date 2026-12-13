"""Unit tests for Phase 0 components of Overnight Suite v3:
- CEGAR internal step_scorer guide (FullStepGuide)
- Reality-C R3 neural induction variable guide
- Model-theoretic non-reducibility auditor
"""
from __future__ import annotations

from pathlib import Path

from evaluator.novelty_pareto import (
    VARIETY_METADATA,
    _eval_lifted_law_checked,
    _is_provably_entailed_by_variety,
    _standard_algebra_models,
    analyze_variable_preservation,
    audit_db_non_reducibility,
    canonical_1op_equation_key,
    canonical_theory_signature,
    classify_bidirectional_entailment,
    clopper_pearson_ci,
    cluster_bootstrap_ci,
    deduplicate_theory_records,
    match_etp_catalog,
)
from engine.ast_types import app, apps, bvar, const, forall_
from engine.search import EQ_NAME
from experiments.run_contrasting_realities import run_c3_search_guide_benchmark
from experiments.run_reality_c_infinite import run_reality_c_infinite


def test_r3_var_guide_and_non_reducibility_audit(tmp_path: Path) -> None:
    out_dir = tmp_path / "r3_test"
    res = run_reality_c_infinite(
        schemas_sigs=[(0, 1), (0, 2)],
        unseen_schemas_sigs=[(0, 1, 2)],
        max_unary_per_type=3,
        max_binary_per_type=3,
        max_bundles=3,
        max_internal_theorems=2,
        use_var_guide=True,
        guide_seed=42,
        out_dir=out_dir,
        verify_cli=True,
    )
    assert res["any_axioms"] is False
    assert res["cli_verified"] is True
    assert res["induction_var_attempts"] > 0

    audit = audit_db_non_reducibility(out_dir / "knowledge.db")
    assert len(audit) >= 1
    for rec in audit:
        assert "reducible_to_standard_variety" in rec
        assert "non_reducible" in rec


def test_c3_full_step_guide_component(tmp_path: Path) -> None:
    res = run_c3_search_guide_benchmark(
        reality="Reality-B",
        train_seeds=[9500, 9501, 9502],
        eval_seeds=[9600, 9601],
        eval_num_states=12,
        train_step_budget=3,
        eval_step_budget=4,
        out_dir=tmp_path / "c3_full_step",
        verify_cli_sample=2,
    )
    assert res["false_accepted"] == 0
    assert res["cli_verified_sample"] is True
    assert "full_step_guide_solve_rate" in res
    assert "full_step_cegar_steps" in res


def test_non_reducibility_auditor_rigor() -> None:
    """Verify 3-state classification, n>=3 counterexample detection (x^2 = x^4),
    AST error separation, and Clopper-Pearson 95% CI."""
    mods = _standard_algebra_models()
    # x^2 = x^4 holds on all n=2 semigroups, but fails on C_3 (n=3)
    f, x = bvar(1), bvar(0)
    x2 = apps(f, x, x)
    x4 = apps(f, x2, x2)
    law_x2_x4 = forall_(bvar(1), apps(const(EQ_NAME, [1]), bvar(2), x2, x4))
    assert not _is_provably_entailed_by_variety(law_x2_x4, 2, "Semigroup")
    sg_cex = [
        (n, t) for n, t in mods["Semigroup"][1]
        if _eval_lifted_law_checked(law_x2_x4, 2, n, t)[0] is False
    ]
    assert len(sg_cex) >= 1 and any(n >= 3 for n, _ in sg_cex)

    # Left-commutativity ∀ x y z, f(x, f(y, z)) = f(y, f(x, z)) is provably entailed by CommSemigroup
    f3, x3, y3, z3 = bvar(3), bvar(2), bvar(1), bvar(0)
    lhs = apps(f3, x3, apps(f3, y3, z3))
    rhs = apps(f3, y3, apps(f3, x3, z3))
    law_lcomm = forall_(bvar(1), forall_(bvar(2), forall_(bvar(3), apps(const(EQ_NAME, [1]), bvar(4), lhs, rhs))))
    assert _is_provably_entailed_by_variety(law_lcomm, 2, "CommSemigroup")
    assert _is_provably_entailed_by_variety(law_lcomm, 2, "Semilattice")
    assert not _is_provably_entailed_by_variety(law_lcomm, 2, "Semigroup")

    # Malformed AST must return (None, reason), NEVER (False, None)
    ok, err = _eval_lifted_law_checked({"tag": "const", "name": "bogus"}, 2, 2, (0, 0, 0, 0))
    assert ok is None and err is not None

    # Exact Clopper-Pearson 95% CI for 0/6
    lo, hi = clopper_pearson_ci(0, 6)
    assert lo == 0.0 and 0.45 <= hi <= 0.46


def _mk_bin_law(nv: int, lhs, rhs):
    A = bvar(1 + nv)
    g = apps(const(EQ_NAME, [1]), A, lhs, rhs)
    for r in range(nv - 1, -1, -1):
        g = forall_(bvar(1 + r), g)
    return g


def test_bidirectional_entailment_4state_and_group_role() -> None:
    """Verify 4-state bidirectional classification and Group role annotation."""
    assert VARIETY_METADATA["Group"]["role"] == "finite_group_subclass_of_semigroup"
    assert VARIETY_METADATA["Group"]["in_6_equational"] is False

    f1, x1 = bvar(1), bvar(0)
    f2, x2, y2 = bvar(2), bvar(1), bvar(0)
    f3, x3, y3, z3 = bvar(3), bvar(2), bvar(1), bvar(0)

    law_assoc = _mk_bin_law(3, apps(f3, apps(f3, x3, y3), z3), apps(f3, x3, apps(f3, y3, z3)))
    law_comm = _mk_bin_law(2, apps(f2, x2, y2), apps(f2, y2, x2))
    law_idem = _mk_bin_law(1, apps(f1, x1, x1), x1)
    law_lcomm = _mk_bin_law(3, apps(f3, x3, apps(f3, y3, z3)), apps(f3, y3, apps(f3, x3, z3)))
    law_eq40 = _mk_bin_law(2, apps(f2, x2, x2), apps(f2, y2, y2))

    # 1. Exact Semilattice axioms -> provably_equivalent to Semilattice, stronger_than_ref_only wrt Semigroup
    r_slat = classify_bidirectional_entailment([law_assoc, law_comm, law_idem], arity=2)
    assert r_slat["variety_relations"]["Semilattice"] == "provably_equivalent"
    assert r_slat["variety_relations"]["Semigroup"] == "stronger_than_ref_only"
    assert r_slat["bidirectional_status_6var"] == "provably_equivalent"

    # 2. Left-commutativity alone -> entailed_by_ref_only wrt CommSemigroup & Semilattice (strictly weaker)
    r_lcomm = classify_bidirectional_entailment([law_lcomm], arity=2)
    assert r_lcomm["variety_relations"]["CommSemigroup"] == "entailed_by_ref_only"
    assert r_lcomm["variety_relations"]["Semilattice"] == "entailed_by_ref_only"
    assert r_lcomm["variety_relations"]["Semigroup"] == "incomparable"
    assert r_lcomm["bidirectional_status_6var"] == "entailed_by_ref_only"
    assert "CommSemigroup" in r_lcomm["reverse_counterexample_witnesses"]

    # 3. Eq40 (x*x = y*y) -> incomparable with all tested binary varieties
    r_eq40 = classify_bidirectional_entailment([law_eq40], arity=2)
    assert r_eq40["bidirectional_status_6var"] == "incomparable"
    assert r_eq40["bidirectional_status_7var"] == "incomparable"

    # 4. Unary involution -> provably_equivalent to UnaryInvolution
    u1, ux = bvar(1), bvar(0)
    law_invol = forall_(bvar(1), apps(const(EQ_NAME, [1]), bvar(2), app(u1, app(u1, ux)), ux))
    r_invol = classify_bidirectional_entailment([law_invol], arity=1)
    assert r_invol["variety_relations"]["UnaryInvolution"] == "provably_equivalent"
    assert r_invol["variety_relations"]["UnaryIdempotent"] == "incomparable"


def test_variable_preservation_diagnostics() -> None:
    """Verify var_set, var_multiset, and var_order preservation metrics."""
    f1, x1 = bvar(1), bvar(0)
    f2, x2, y2 = bvar(2), bvar(1), bvar(0)
    f3, x3, y3, z3 = bvar(3), bvar(2), bvar(1), bvar(0)

    law_assoc = _mk_bin_law(3, apps(f3, apps(f3, x3, y3), z3), apps(f3, x3, apps(f3, y3, z3)))  # all 3 true
    law_comm = _mk_bin_law(2, apps(f2, x2, y2), apps(f2, y2, x2))  # set + multiset true, order false
    law_idem = _mk_bin_law(1, apps(f1, x1, x1), x1)  # set true, multiset + order false
    law_eq40 = _mk_bin_law(2, apps(f2, x2, x2), apps(f2, y2, y2))  # all 3 false

    vp = analyze_variable_preservation([law_assoc, law_comm, law_idem, law_eq40])
    assert vp["num_binary_laws"] == 4
    assert vp["var_set_preserved_count"] == 3
    assert vp["var_multiset_preserved_count"] == 2
    assert vp["var_order_preserved_count"] == 1
    assert vp["all_var_set_preserved"] is False


def test_cluster_bootstrap_and_semantic_dedup() -> None:
    """Verify deterministic world-clustered bootstrap CI and variable-renaming semantic dedup."""
    flags = {
        "w1": [True, True],
        "w2": [False, False],
        "w3": [True, False],
        "w4": [True, True],
    }
    ci1 = cluster_bootstrap_ci(flags, n_boot=500, seed=42)
    ci2 = cluster_bootstrap_ci(flags, n_boot=500, seed=42)
    assert ci1 == ci2
    assert ci1["n_worlds"] == 4 and ci1["n_items"] == 8
    assert ci1["point_estimate"] == 0.625
    assert 0.0 <= ci1["ci_low"] <= ci1["point_estimate"] <= ci1["ci_high"] <= 1.0

    # Two theories with renamed variables and swapped L/R must deduplicate to 1 signature
    f2, x2, y2 = bvar(2), bvar(1), bvar(0)
    law_a = _mk_bin_law(2, apps(f2, apps(f2, x2, x2), y2), apps(f2, x2, y2))
    law_b = _mk_bin_law(2, apps(f2, y2, x2), apps(f2, apps(f2, y2, y2), x2))
    sig_a = canonical_theory_signature([law_a], 2)
    sig_b = canonical_theory_signature([law_b], 2)
    assert sig_a == sig_b
    deduped = deduplicate_theory_records([
        {"db": "d1", "theory": "T1", "canonical_signature": sig_a},
        {"db": "d2", "theory": "T2", "canonical_signature": sig_b},
    ])
    assert len(deduped) == 1 and deduped[0]["occurrence_count"] == 2


def test_etp_catalog_mapping() -> None:
    """Verify offline ETP magma catalog matching up to variable renaming & L/R symmetry."""
    f1, x1 = bvar(1), bvar(0)
    f2, x2, y2 = bvar(2), bvar(1), bvar(0)
    f3, x3, y3, z3 = bvar(3), bvar(2), bvar(1), bvar(0)

    # Eq3 (idempotence), Eq43 (commutativity), Eq4512 (associativity), Eq40 (x*x = y*y)
    m3 = match_etp_catalog(_mk_bin_law(1, apps(f1, x1, x1), x1))
    m43 = match_etp_catalog(_mk_bin_law(2, apps(f2, y2, x2), apps(f2, x2, y2)))
    m4512 = match_etp_catalog(_mk_bin_law(3, apps(f3, x3, apps(f3, y3, z3)), apps(f3, apps(f3, x3, y3), z3)))
    m40 = match_etp_catalog(_mk_bin_law(2, apps(f2, y2, y2), apps(f2, x2, x2)))

    assert m3 is not None and m3["etp_id"] == "Eq3"
    assert m43 is not None and m43["etp_id"] == "Eq43"
    assert m4512 is not None and m4512["etp_id"] == "Eq4512"
    assert m40 is not None and m40["etp_id"] == "Eq40"
    assert canonical_1op_equation_key(_mk_bin_law(2, apps(f2, x2, y2), apps(f2, y2, x2)), 2) == m43["canonical"]

