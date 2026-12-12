"""Verification & falsification tests for Contrasting Grounded Realities (Reality-A / B / D)."""
from __future__ import annotations

from pathlib import Path

from experiments.run_contrasting_realities import (
    run_c3_search_guide_benchmark,
    run_contrasting_realities_experiment,
    run_single_reality_world,
)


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
        # Step 0 regression guard: C2 Lv2 action_eq must never drop below C0
        c0_lv2 = summary["realities"][r]["C0"]["levels"]["Lv2_action_eq"]
        c2_lv2 = summary["realities"][r]["C2"]["levels"]["Lv2_action_eq"]
        if c0_lv2 is not None and c2_lv2 is not None:
            assert c2_lv2 >= c0_lv2
        # C0 cannot prove infinite-step unreachability; C2 can under grammar/CEGAR search!
        c0_u = summary["realities"][r]["C0"]["levels"]["Lv3_unreach"]
        c2_u = summary["realities"][r]["C2"]["levels"]["Lv3_unreach"]
        if c0_u is not None:
            assert c0_u == 0.0
            assert c2_u is not None and c2_u > 0.0
        assert summary["c3_zero_shot_16st"][r]["cli_verified_sample"] is True


def test_budgeted_cegar_reuse_outperforms_no_reuse(tmp_path: Path) -> None:
    """Under a tight step budget (no BFS oracle), C2 reuse/composition/complement beats C1."""
    # 12-state Reality-A has 2 disjoint 6-state orbits; budget=5 allows discovering 1 orbit,
    # and C2 can derive the second orbit via complement reuse and reuse across all Lv3 tasks.
    r_c1 = run_single_reality_world(
        reality="Reality-A",
        condition="C1",
        world_seed=1001,
        num_states=12,
        num_actions=3,
        out_dir=tmp_path / "c1_12st",
        verify_cli=True,
        invariant_mode="search",
        step_budget=5,
    )
    r_c2 = run_single_reality_world(
        reality="Reality-A",
        condition="C2",
        world_seed=1001,
        num_states=12,
        num_actions=3,
        out_dir=tmp_path / "c2_12st",
        verify_cli=True,
        invariant_mode="search",
        step_budget=5,
    )
    assert r_c1["cli_verified"] is True
    assert r_c2["cli_verified"] is True
    assert r_c1["any_axioms"] is False and r_c2["any_axioms"] is False
    assert r_c2["levels"]["Lv3_unreach"]["false_accepted"] == 0
    assert r_c2["levels"]["Lv3_unreach"]["true_rate"] >= r_c1["levels"]["Lv3_unreach"]["true_rate"]
    # C2 should need strictly fewer invented invariants and smaller MDL than C1
    assert r_c2["num_invariants_invented"] < r_c1["num_invariants_invented"]
    assert r_c2["mdl_ast_nodes"] < r_c1["mdl_ast_nodes"]


def test_c3_true_search_guide_no_cherry_picking_cli_verified(tmp_path: Path) -> None:
    """Verify C3 search-guide solves identical full Lv3 task sets with 0 false accepted and CLI PASS."""
    res = run_c3_search_guide_benchmark(
        reality="Reality-B",
        train_seeds=[8500, 8501, 8502, 8503],
        eval_seeds=[8600, 8601],
        eval_num_states=12,
        train_step_budget=3,
        eval_step_budget=4,
        out_dir=tmp_path / "c3_guide_test",
        verify_cli_sample=2,
    )
    assert res["false_accepted"] == 0
    assert res["cli_verified_sample"] is True
