"""Verification test for Stage 3 Exogenous-Signal-Only Self-Learning."""
from __future__ import annotations

from pathlib import Path

from experiments.run_stage3_exogenous_neural import run_stage3_experiment


def test_stage3_exogenous_neural_small_e2e(tmp_path: Path) -> None:
    summary = run_stage3_experiment(
        train_seeds=[400, 401, 402, 403],
        eval_same_seeds=[500, 501],
        eval_oos_seeds=[550, 551],
        out_dir=tmp_path / "stage3_test",
        budget_per_world=4,
        max_candidates=16,
        verify_cli_on_eval=True,
    )
    for sp_key in ("eval_unseen_8st", "eval_out_of_size_12st"):
        for mode in ("N0_random", "N1_neural"):
            agg = summary[sp_key]["aggregate"][mode]
            assert agg["any_axioms"] is False
            assert agg["all_cli_verified"] is True
            assert agg["total_attempted"] == 8
