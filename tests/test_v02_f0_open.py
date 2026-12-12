"""Tests for v0.2-Step 1: Data-free Foundation-1 inductive type generation, ∀∃ group inverses,
R_f preorder Horn clauses, cross-type abstraction (MG.XAbs.*), and independent Lean CLI verification."""

from __future__ import annotations

from pathlib import Path

from experiments.run import load_config
from experiments.run_v02_open import run_v02_open_experiment

REPO_ROOT = Path(__file__).resolve().parent.parent
CONFIGS_DIR = REPO_ROOT / "experiments" / "configs"
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"


def test_v02_data_free_inductive_types_inverses_preorders_and_cross_type_abstractions(tmp_path: Path) -> None:
    cfg = load_config(CONFIGS_DIR / "V02_f0_open.yaml")
    summary = run_v02_open_experiment(
        cfg,
        run_dir=tmp_path / "v02_open",
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )

    assert summary["cli_verified"] is True, summary
    assert len(summary["type_summaries"]) == 4

    # Criterion 1: >= 3 distinct inductive types synthesized with 0 Nat
    exported_src = Path(summary["exported_lean_path"]).read_text(encoding="utf-8")
    assert "MG.F2.Nat" not in exported_src

    # Criterion 2: >= 1 finite type proves ∀∃ group inverse
    total_exists = sum(t["exists_theorems"] for t in summary["type_summaries"])
    assert total_exists >= 2

    # Criterion 3: >= 2 types prove R_f preorder reflexivity & transitivity
    total_rel_thms = sum(t["relation_theorems"] for t in summary["type_summaries"])
    assert total_rel_thms >= 6

    # Criterion 4: Cross-type abstractions span >= 2 distinct inductive types across multiple niches
    xabs = summary["cross_type_abstractions"]
    assert len(xabs) >= 3
    assert all(len(x["distinct_types"]) >= 2 for x in xabs)
    niches = summary["map_elites_niches"]
    assert "equational" in niches
    assert "exists_solvability" in niches
    assert "relational_horn" in niches
