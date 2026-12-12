"""Verification & falsification tests for Contrasting Grounded Realities (Reality-A / B / D)."""
from __future__ import annotations

from pathlib import Path

from experiments.run_contrasting_realities import run_contrasting_realities_experiment


def test_contrasting_realities_small_e2e_cli_verified(tmp_path: Path) -> None:
    summary = run_contrasting_realities_experiment(
        seeds_per_reality=2,
        train_worlds_c3=4,
        eval_worlds_c3=2,
        out_dir=tmp_path / "contrast_test",
        verify_cli=True,
    )
    for r in ("Reality-A", "Reality-B", "Reality-D"):
        for c in ("C0", "C1", "C2"):
            a = summary["realities"][r][c]
            assert a["false_accepted"] == 0
            assert a["any_axioms"] is False
            assert a["all_cli_verified"] is True
        # C0 cannot prove infinite-step unreachability; C1/C2 can!
        c0_u = summary["realities"][r]["C0"]["levels"]["Lv3_unreach"]
        c2_u = summary["realities"][r]["C2"]["levels"]["Lv3_unreach"]
        if c0_u is not None:
            assert c0_u == 0.0
            assert c2_u == 1.0
        assert summary["c3_zero_shot_16st"][r]["cli_verified_sample"] is True
