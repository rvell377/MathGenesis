"""Tests for the isolated evaluator layer and Phase 4 AST Transformer self-learning (E07)."""

from __future__ import annotations

import ast
from pathlib import Path

from engine.ast_types import apps, bvar, const, forall_
from evaluator.benchmark import run_comparative_benchmark
from evaluator.human_math import HUMAN_CONCEPTS, evaluate_run_db
from experiments.run import load_config, run_experiment
from models.tokenizer import ASTTokenizer
from models.train import rank_conjectures_with_model, train_from_knowledge_db
from models.transformer import MathGenesisTransformer, TransformerConfig
from engine.knowledge_db import KnowledgeDB

REPO_ROOT = Path(__file__).resolve().parent.parent
ENGINE_DIR = REPO_ROOT / "engine"
CONFIGS_DIR = REPO_ROOT / "experiments" / "configs"
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"


def test_engine_never_imports_evaluator() -> None:
    """Hard isolation check: no module in engine/ may import evaluator/."""
    for py_file in ENGINE_DIR.glob("*.py"):
        tree = ast.parse(py_file.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith("evaluator"), f"Leak in {py_file}: {alias.name}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not mod.startswith("evaluator"), f"Leak in {py_file}: {mod}"


def test_evaluator_human_concept_matching_and_benchmark(tmp_path: Path) -> None:
    report = run_comparative_benchmark(
        CONFIGS_DIR,
        tmp_path / "bench",
        seeds=[42],
        experiment_ids=["E00", "E06"],
    )
    assert (tmp_path / "bench" / "benchmark_report.json").exists()
    assert (tmp_path / "bench" / "benchmark_report.md").exists()

    by_exp = {row["experiment_id"]: row for row in report["runs"]}
    assert "E00" in by_exp and "E06" in by_exp
    assert by_exp["E00"]["cli_verified"] is True
    assert by_exp["E06"]["cli_verified"] is True

    # E06 (with abstraction) must rediscover strictly more human concepts than E00 (no abstraction)
    ev_e00 = evaluate_run_db(Path(by_exp["E00"]["db_path"]))
    ev_e06 = evaluate_run_db(Path(by_exp["E06"]["db_path"]))
    assert len(HUMAN_CONCEPTS) >= 10
    assert ev_e06["overall_rediscovery_rate"] > ev_e00["overall_rediscovery_rate"]
    assert "semigroup_structure" in ev_e06["matched_concepts"]
    assert "semigroup_structure" not in ev_e00["matched_concepts"]
    assert len(ev_e06["discovery_timeline"]) >= 9


def test_phase4_transformer_and_e07_self_learning(tmp_path: Path) -> None:
    # 1. Verify default 6L/256d/8H config is ~5M parameters (within 5M-10M proposal spec)
    default_model = MathGenesisTransformer(TransformerConfig())
    n_params = default_model.num_parameters()
    assert 4_500_000 <= n_params <= 10_000_000, f"Unexpected param count: {n_params}"

    # 2. Run E07 with a lightweight Transformer config for fast CPU CI
    cfg = load_config(CONFIGS_DIR / "E07_neural.yaml")
    cfg["search"] = {"max_defs": 8, "max_conjectures": 100, "max_proof_passes": 3}
    cfg["neural"] = {
        "n_layers": 2,
        "d_model": 64,
        "n_heads": 4,
        "d_ff": 128,
        "max_seq_len": 256,
        "epochs": 8,
        "batch_size": 8,
        "lr": 1e-3,
    }
    run_dir = tmp_path / "e07_run"
    summary = run_experiment(
        cfg,
        run_dir=run_dir,
        seed_override=42,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )
    assert summary["cli_verified"] is True
    assert summary["neural_training"] is not None
    assert summary["neural_training"]["final_loss"] < summary["neural_training"]["initial_loss"]
    assert (run_dir / "checkpoint" / "model.pt").exists()
    assert (run_dir / "checkpoint" / "tokenizer.json").exists()

    # 3. Verify tokenizer + model can rank candidate conjectures cleanly
    tok = ASTTokenizer.load(run_dir / "checkpoint" / "tokenizer.json")
    assert tok.vocab_size > 30
    with KnowledgeDB(Path(summary["db_path"])) as db:
        model, tok2, stats = train_from_knowledge_db(
            db,
            cfg=TransformerConfig(n_layers=1, d_model=32, n_heads=2, d_ff=64, max_seq_len=128),
            epochs=4,
            batch_size=8,
            lr=1e-3,
            seed=42,
        )
        assert stats.final_loss < stats.initial_loss
        nat = const("MG.F2.Nat")
        cands = [
            forall_(nat, apps(const("MG.F1.Eq", [1]), nat, bvar(0), bvar(0))),
            forall_(nat, apps(const("MG.F1.Eq", [1]), nat, const("MG.F2.Nat.zero"), bvar(0))),
        ]
        ranked = rank_conjectures_with_model(model, tok2, cands)
        assert len(ranked) == 2
