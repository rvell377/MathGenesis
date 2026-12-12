"""Verification & falsification tests for Stage 2 Grounded Dynamical Worlds (G0 / G1 / G2)."""
from __future__ import annotations

from pathlib import Path

from experiments.run_stage2_grounded import run_stage2_suite


def test_stage2_grounded_worlds_invariant_invention_and_reuse(tmp_path: Path) -> None:
    summary = run_stage2_suite(
        seeds=[200, 201],
        num_states=8,
        num_actions=2,
        out_dir=tmp_path / "stage2_test",
        verify_cli=True,
    )
    g0, g1, g2 = summary["aggregate"]["G0"], summary["aggregate"]["G1"], summary["aggregate"]["G2"]
    for a in (g0, g1, g2):
        assert a["total_false_accepted"] == 0
        assert a["any_axioms"] is False
        assert a["all_cli_verified"] is True

    # G0 (bounded unrolling only) cannot prove infinite-step unreachability
    assert g0["mean_unreach_solve_rate"] == 0.0
    # G1 & G2 invent intermediate invariant predicates and prove infinite-step unreachability via Reach.rec
    assert g1["mean_unreach_solve_rate"] is not None and g1["mean_unreach_solve_rate"] > 0.9
    assert g2["mean_unreach_solve_rate"] == g1["mean_unreach_solve_rate"]
    # G2 reuses invented invariants -> fewer Lean calls & smaller total library AST code length than G1!
    assert g2["mean_invariants_invented"] <= g1["mean_invariants_invented"]
    assert g2["mean_library_ast_nodes"] <= g1["mean_library_ast_nodes"]
