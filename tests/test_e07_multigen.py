"""Tests for E07 multi-generation neural-guided Expert Iteration loop and 3-way ablation."""

from __future__ import annotations

from pathlib import Path

from experiments.run import load_config
from experiments.run_multigen import run_3way_ablation

REPO_ROOT = Path(__file__).resolve().parent.parent
CONFIGS_DIR = REPO_ROOT / "experiments" / "configs"
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"


def test_e07_multigen_3way_ablation_and_cli_verification(tmp_path: Path) -> None:
    cfg = load_config(CONFIGS_DIR / "E07_multigen.yaml")
    # Compact settings for fast CI while exercising full 3-generation closed loop
    cfg["multigen"] = {
        "generations": 3,
        "max_total_defs": 8,
        "new_defs_per_gen": 3,
        "max_new_conjectures_per_gen": 30,
        "max_proof_attempts_per_gen": 10,
        "epsilon_start": 0.20,
        "epsilon_end": 0.05,
        "alpha_reward": 0.75,
        "max_abstractions_per_gen": 2,
    }
    cfg["neural"] = {
        "n_layers": 2,
        "d_model": 64,
        "n_heads": 4,
        "d_ff": 128,
        "max_seq_len": 256,
        "epochs_per_gen": 4,
        "batch_size": 8,
        "lr": 1e-3,
        "rwr_temp": 2.0,
        "value_weight": 0.5,
    }

    report = run_3way_ablation(
        cfg,
        out_dir=tmp_path / "ablation",
        seeds=[42],
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )

    assert (tmp_path / "ablation" / "multigen_ablation_report.json").exists()
    assert (tmp_path / "ablation" / "multigen_ablation_report.md").exists()

    by_mode = {r["mode"]: r for r in report["runs"]}
    for mode in ("E06_budget", "E07_frozen", "E07_multigen"):
        assert mode in by_mode
        assert by_mode[mode]["cli_verified"] is True, by_mode[mode]
        assert len(by_mode[mode]["trajectory"]) == 3
        assert by_mode[mode]["total_proof_hits"] >= 10

    # Verify E07_multigen actually trained across generations and saved checkpoints
    mg = by_mode["E07_multigen"]
    losses = [row["train_stats"]["final_loss"] for row in mg["trajectory"] if row["train_stats"]]
    assert len(losses) == 3
    assert losses[-1] < mg["trajectory"][0]["train_stats"]["initial_loss"]
    assert (tmp_path / "ablation" / "E07_multigen_seed42" / "gen_2" / "checkpoint" / "model.pt").exists()
