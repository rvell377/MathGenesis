"""Verification & falsification tests for Stage 1 H1 Holdout Benchmark (B0 / B1 / B2)."""
from __future__ import annotations

from pathlib import Path

from evaluator.holdout_bank import HoldoutTask, canonical_table
from experiments.run_h1_benchmark import H1Config, build_world_holdout_bank, run_h1_suite


def test_canonical_table_permutation_invariance() -> None:
    # 3-element cycle f(0)=1, f(1)=2, f(2)=0 vs conjugate under swap (0,1): g(0)=2, g(1)=0, g(2)=1
    t1 = (1, 2, 0)
    t2 = (2, 0, 1)
    assert canonical_table(t1, 3, 1) == canonical_table(t2, 3, 1)
    # 2-element binary op: XOR (0,1,1,0) vs XNOR (1,0,0,1) are isomorphic under swap (0,1)!
    assert canonical_table((0, 1, 1, 0), 2, 2) == canonical_table((1, 0, 0, 1), 2, 2)
    # Non-isomorphic 2-element ops: AND (0,0,0,1) vs XOR (0,1,1,0)
    assert canonical_table((0, 0, 0, 1), 2, 2) != canonical_table((0, 1, 1, 0), 2, 2)


def test_holdout_bank_disjoint_and_label_isolated() -> None:
    cfg = H1Config(unseen_ops_per_size=2, out_of_size_ops_count=2, max_true_per_op=2, max_false_per_op=1)
    bank = build_world_holdout_bank(world_seed=0, cfg=cfg)
    assert len(bank.tasks) > 0
    # HoldoutTask must NOT expose ground_truth
    for t in bank.tasks:
        assert isinstance(t, HoldoutTask)
        assert not hasattr(t, "ground_truth")
    # Unseen ops must be non-isomorphic to ALL exploration ops
    unseen_sigs = {(op.carrier_size, op.arity, op.canonical_sig) for op in bank.unseen_ops}
    assert unseen_sigs.isdisjoint(bank.exploration_canonical_ops)


def test_h1_b0_b1_b2_dev_seed0_cli_verified(tmp_path: Path) -> None:
    cfg = H1Config(
        unseen_ops_per_size=2,
        out_of_size_ops_count=2,
        max_true_per_op=2,
        max_false_per_op=1,
        max_exhaustive_cases=27,
    )
    summary = run_h1_suite(seeds=[0], cfg=cfg, out_dir=tmp_path / "h1_dev", verify_cli=True)
    for cond in ("B0", "B1", "B2"):
        agg = summary["aggregate"][cond]
        assert agg["total_false_accepted"] == 0, f"{cond} accepted a false equation!"
        assert agg["any_axioms"] is False
        assert agg["all_cli_verified"] is True
        w = summary["worlds"][0][cond]
        assert abs(w["total_cost"]["wall_sec"] - (w["formation_cost"]["wall_sec"] + w["utilization_cost"]["wall_sec"])) < 1e-2
