"""Unit tests for Phase 0 components of Overnight Suite v3:
- CEGAR internal step_scorer guide (FullStepGuide)
- Reality-C R3 neural induction variable guide
- Model-theoretic non-reducibility auditor
"""
from __future__ import annotations

from pathlib import Path

from evaluator.novelty_pareto import (
    _eval_lifted_law_checked,
    _is_provably_entailed_by_variety,
    _standard_algebra_models,
    audit_db_non_reducibility,
    clopper_pearson_ci,
)
from engine.ast_types import apps, bvar, const, forall_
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
