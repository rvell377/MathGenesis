"""Unit tests for Phase 0 components of Overnight Suite v3:
- CEGAR internal step_scorer guide (FullStepGuide)
- Reality-C R3 neural induction variable guide
- Model-theoretic non-reducibility auditor
"""
from __future__ import annotations

from pathlib import Path

from evaluator.novelty_pareto import audit_db_non_reducibility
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
