"""Tests for v0.2 Multi-Generation Neural-Guided Open-Ended Discovery (V02_random vs V02_neural)."""

from __future__ import annotations

from pathlib import Path

from experiments.run import load_config
from experiments.run_v02_neural import run_v02_comparison

REPO_ROOT = Path(__file__).resolve().parent.parent
CONFIGS_DIR = REPO_ROOT / "experiments" / "configs"
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"


def test_v02_neural_multigen_and_cli_verify(tmp_path: Path) -> None:
    cfg = load_config(CONFIGS_DIR / "V02_neural_open.yaml")
    cfg["inductive_signatures"] = [[0, 0], [0, 0, 0], [0, 1], [0, 2]]
    cfg["multigen"]["generations"] = 4
    cfg["multigen"]["max_proof_attempts_per_gen"] = 10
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
        "value_weight": 0.6,
    }

    res = run_v02_comparison(
        cfg,
        out_dir=tmp_path / "v02_neural",
        seed=42,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )

    assert (tmp_path / "v02_neural" / "v02_neural_report.md").exists()
    for mode in ("V02_random", "V02_neural"):
        r = res[mode]
        assert r["cli_verified"] is True, r
        assert r["total_hits"] >= 10
        assert len(r["map_elites"]) >= 2

    # Confirm V02_neural actually trained across generations and lowered loss
    neur = res["V02_neural"]
    losses = [row["train_stats"]["final_loss"] for row in neur["trajectory"] if row["train_stats"]]
    assert len(losses) == 4
    assert losses[-1] < neur["trajectory"][0]["train_stats"]["initial_loss"]
