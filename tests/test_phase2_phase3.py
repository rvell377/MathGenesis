"""Tests for Phase 2 (Non-learning Search) and Phase 3 (Concept Discovery, Reward, Comparative Runner).

Verifies the v0.1 final milestone from docs/DESIGN_v0.1.md §7.3:
- Start from Foundation-2 (Nat + recursor only, zero arithmetic, zero axioms)
- Autonomously synthesize binary operations and prove their associativity laws
- Autonomously extract abstract structure(s) via anti-unification without hardcoding 'Semigroup'
- Register instances and prove a new generic derived theorem over the abstract structure
- Export the entire theory to standalone `prelude` Lean 4 and verify with `lean` CLI
- Compare Abstraction ON vs Abstraction OFF using the experiment runner and RewardEvaluator
"""

from __future__ import annotations

from pathlib import Path

from engine.abstraction import AbstractionEngine, anti_unify, measure_compression, minimize_premises
from engine.ast_types import app, apps, arrow, bvar, const, forall_, lam, prove_decl
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.reward import REWARD_PRESETS, RewardEvaluator
from experiments.run import load_config, run_experiment

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"
CONFIGS_DIR = REPO_ROOT / "experiments" / "configs"


def test_anti_unify_reuses_hole_for_repeated_operator() -> None:
    nat = const("MG.F2.Nat")
    op1 = const("MG.D.0001")
    op2 = const("MG.D.0006")
    # ∀ x y z : Nat, Eq (op (op x y) z) (op x (op y z))
    def assoc_ast(op):
        return forall_(
            nat,
            forall_(
                nat,
                forall_(
                    nat,
                    apps(
                        const("MG.F1.Eq", [1]),
                        nat,
                        apps(op, apps(op, bvar(2), bvar(1)), bvar(0)),
                        apps(op, bvar(2), apps(op, bvar(1), bvar(0))),
                    ),
                ),
            ),
        )

    res = anti_unify(assoc_ast(op1), assoc_ast(op2))
    assert len(res.substitutions) == 1
    assert 0 in res.substitutions
    sub1, sub2 = res.substitutions[0]
    assert sub1 == op1
    assert sub2 == op2
    assert res.similarity > 0.8


def test_premise_minimization_and_mdl_compression(tmp_path: Path) -> None:
    nat = const("MG.F2.Nat")
    zero = const("MG.F2.Nat.zero")
    # ∀ (_unused : Nat) (x : Nat), Eq x x := fun _ x => Eq.refl x
    ty = forall_(
        nat,
        forall_(nat, apps(const("MG.F1.Eq", [1]), nat, bvar(0), bvar(0)), name="x"),
        name="unused",
    )
    val = lam(nat, lam(nat, apps(const("MG.F1.Eq.refl", [1]), nat, bvar(0)), name="x"), name="unused")

    with KnowledgeDB(tmp_path / "min.db") as db, KernelClient(lean_backend_dir=LEAN_BACKEND_DIR) as client:
        assert client.init("F2")["ok"] is True
        decl = prove_decl("MG.T.unused_premise", ty, val)
        assert client.check_decl(decl, commit=True)["ok"] is True
        db.record_declaration("prove", "MG.T.unused_premise", ty, value_ast=val, origin="search")

        res = minimize_premises(client, db, "MG.T.unused_premise")
        assert res["minimized"] is True
        assert res["stripped"] == 1
        assert res["minimized_size"] < res["original_size"]
        assert res["used_axioms"] == []

    # Check measure_compression directly with AST terms
    big_term = apps(const("MG.F1.Eq.refl", [1]), nat, app(const("MG.F2.Nat.succ"), app(const("MG.F2.Nat.succ"), zero)))
    small_inst = app(const("MG.AbsT.0001_assoc4"), const("MG.Inst.0001_1"))
    comp = measure_compression([big_term, big_term, big_term, big_term], big_term, [small_inst, small_inst, small_inst, small_inst])
    assert comp["instantiation_total_size"] < comp["standalone_total_size"]


def test_v01_milestone_abstraction_on_vs_off_and_cli_verify(tmp_path: Path) -> None:
    cfg = load_config(CONFIGS_DIR / "E06_balanced.yaml")
    # Keep search fast and deterministic for CI
    cfg["search"] = {"max_defs": 8, "max_conjectures": 120, "max_proof_passes": 3}

    summary_noabs = run_experiment(
        cfg,
        run_dir=tmp_path / "run_noabs",
        seed_override=42,
        abstraction_override=False,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )
    summary_abs = run_experiment(
        cfg,
        run_dir=tmp_path / "run_abs",
        seed_override=42,
        abstraction_override=True,
        verify_cli=True,
        lean_backend_dir=LEAN_BACKEND_DIR,
    )

    # Both runs must pass independent `lean` CLI verification on prelude-only exported files
    assert summary_noabs["cli_verified"] is True, summary_noabs
    assert summary_abs["cli_verified"] is True, summary_abs

    # Control group (abstraction OFF) proves theorems but extracts 0 abstractions
    assert summary_noabs["discovered_defs"] >= 6
    assert summary_noabs["proved_theorems"] >= 15
    assert summary_noabs["abstractions"] == []
    assert summary_noabs["derived_theorems"] == []

    # Experimental group (abstraction ON) achieves the v0.1 milestone:
    # - Extracts >= 1 abstract structure from concrete theorems via anti-unification
    # - Registers >= 2 concrete instances
    # - Proves >= 1 new generic/instantiated derived theorem
    # - Achieves strictly more declarations, dependency edges, and higher total reward
    assert len(summary_abs["abstractions"]) >= 1
    assert len(summary_abs["instances"]) >= 2
    assert len(summary_abs["derived_theorems"]) >= 1
    assert summary_abs["total_declarations"] > summary_noabs["total_declarations"]
    assert summary_abs["dependency_edges"] > summary_noabs["dependency_edges"]
    assert summary_abs["total_reward"] > summary_noabs["total_reward"]

    # Check all reward presets are valid
    for preset_name in ("E00", "E01", "E02", "E03", "E04", "E05", "E06"):
        assert preset_name in REWARD_PRESETS
        ev = RewardEvaluator(preset=preset_name)
        assert isinstance(ev.weights, dict)
