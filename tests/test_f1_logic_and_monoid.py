"""End-to-end tests for Foundation-1 (Constructive vs Classical Logic) and Phase 3 Monoid Composition."""

from __future__ import annotations

from pathlib import Path

from evaluator.human_math import evaluate_run_db
from experiments.run import load_config, run_experiment

REPO_ROOT = Path(__file__).resolve().parent.parent
CONFIGS_DIR = REPO_ROOT / "experiments" / "configs"
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"


def test_f1_constructive_vs_classical_logic_comparison(tmp_path: Path) -> None:
    cfg_const = load_config(CONFIGS_DIR / "F1_constructive.yaml")
    cfg_class = load_config(CONFIGS_DIR / "F1_classical.yaml")

    sum_const = run_experiment(
        cfg_const,
        run_dir=tmp_path / "f1_constructive",
        seed_override=42,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )
    sum_class = run_experiment(
        cfg_class,
        run_dir=tmp_path / "f1_classical",
        seed_override=42,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )

    assert sum_const["cli_verified"] is True, sum_const
    assert sum_class["cli_verified"] is True, sum_class
    assert sum_const["proved_theorems"] >= 35
    # Classical logic with MG.Axiom.em strictly proves more theorems (DNE, Peirce, classical De Morgan, etc.)
    assert sum_class["proved_theorems"] > sum_const["proved_theorems"]
    assert sum_const["refuted_conjectures"] >= 10
    assert sum_class["refuted_conjectures"] == sum_const["refuted_conjectures"]


def test_f2_monoid_composition_and_evaluator_recognition(tmp_path: Path) -> None:
    cfg = load_config(CONFIGS_DIR / "E06_balanced.yaml")
    cfg["search"] = {"max_defs": 8, "max_conjectures": 120, "max_proof_passes": 3}

    summary = run_experiment(
        cfg,
        run_dir=tmp_path / "f2_monoid",
        seed_override=42,
        abstraction_override=True,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )

    assert summary["cli_verified"] is True, summary
    assert len(summary["abstractions"]) >= 1
    assert len(summary["composed_structures"]) >= 1

    ev = evaluate_run_db(Path(summary["db_path"]))
    assert "semigroup_structure" in ev["matched_concepts"]
    assert "generic_assoc4_consequence" in ev["matched_concepts"]
    assert "monoid_structure" in ev["matched_concepts"]
    assert "monoid_id_uniqueness" in ev["matched_concepts"]
