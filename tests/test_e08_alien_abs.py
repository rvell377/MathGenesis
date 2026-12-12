"""Tests for E08 wide grammar-driven conjecture space & abstraction-only autonomous theory formation."""

from __future__ import annotations

from pathlib import Path

from experiments.run import load_config
from experiments.run_alien_abs import run_e08_comparison

REPO_ROOT = Path(__file__).resolve().parent.parent
CONFIGS_DIR = REPO_ROOT / "experiments" / "configs"
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"


def test_e08_alien_abs_scarce_budget_and_cli_verify(tmp_path: Path) -> None:
    cfg = load_config(CONFIGS_DIR / "E08_alien_abs.yaml")
    # Compact 4-gen CI run with true budget scarcity (120 candidates/gen vs 6 proof attempts/gen)
    cfg["multigen"] = {
        "generations": 4,
        "max_total_defs": 8,
        "new_defs_per_gen": 2,
        "max_new_conjectures_per_gen": 120,
        "max_proof_attempts_per_gen": 6,
        "epsilon_start": 0.20,
        "epsilon_end": 0.05,
        "alpha_reward": 0.80,
        "max_generic_abstractions_per_gen": 4,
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
        "rwr_temp": 2.5,
        "value_weight": 0.6,
    }

    res = run_e08_comparison(
        cfg,
        out_dir=tmp_path / "e08",
        seed=42,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )

    assert (tmp_path / "e08" / "alien_theory_report.md").exists()
    assert (tmp_path / "e08" / "alien_theory_report.json").exists()

    for mode in ("E08_random", "E08_neural_abs"):
        r = res[mode]
        assert r["cli_verified"] is True, r
        assert r["total_attempts"] <= 24
        assert r["final_analysis"]["num_concrete_theorems"] >= 3
        # Verify genuine budget scarcity: open conjectures remain unexhausted
        assert r["trajectory"][-1]["open_remaining"] >= 5
