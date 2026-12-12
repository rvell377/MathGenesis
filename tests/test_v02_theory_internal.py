"""Regression test for Stage 2A+2B: Multi-Law Structure Bundling, Theory-Internal
Reasoning (bounded rewriting + legacy Horn/∀∃ templates), and
1-Step Universal Transfer on Data-Free Foundation-1 with Independent Lean CLI Verify.
"""

from __future__ import annotations

from pathlib import Path

from experiments.run_v02_theory_internal import run_theory_internal_experiment


def test_v02_theory_internal_bundling_deduction_and_transfer(tmp_path: Path) -> None:
    summary = run_theory_internal_experiment(
        signatures=[(0, 0), (0, 0, 0), (0, 1)],
        out_dir=tmp_path / "theory_internal",
        max_unary=4,
        max_binary=5,
        max_bundles=6,
        max_theorems_per_theory=6,
        verify_cli=True,
    )
    assert summary["cli_verified"] is True, summary.get("cli_error", "")
    assert summary["num_bundled_theories"] >= 2
    assert summary["num_abstract_internal_theorems"] >= 3
    assert summary["num_one_step_transfers"] >= 6

    all_tags = {
        thm["tag"]
        for tr in summary["theories"]
        for thm in tr["abstract_theorems"]
    }
    # This runner intentionally exercises the legacy template baseline.
    assert any(t.startswith("bounded_rewrite_") for t in all_tags), f"No rewrite theorem found: {all_tags}"
    assert any(t.startswith("preorder_") or t == "group_product_inverse" for t in all_tags), (
        f"No abstract logic theorem found: {all_tags}"
    )
    for tr in summary["theories"]:
        for thm in tr["abstract_theorems"]:
            assert thm["used_axioms"] == []
            assert thm["num_transfers"] >= 2
