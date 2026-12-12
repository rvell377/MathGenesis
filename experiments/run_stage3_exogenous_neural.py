"""Stage 3 Experiment: Exogenous-Signal-Only Self-Learning (N0 Random vs N1 Neural).

Trains a randomly-initialized policy network strictly on binary exogenous Lean-kernel
acceptance outcomes across multi-generation training worlds (8 states, 2 actions) —
ZERO intrinsic proxy rewards, ZERO pretrained weights, ZERO human math names.

Evaluates frozen weights on strictly held-out worlds:
  1. Same-size unseen worlds (8 states, 10 worlds)
  2. Out-of-size unseen worlds (12 states, 10 worlds)

Usage:
    uv run python experiments/run_stage3_exogenous_neural.py --out-dir runs/stage3_exogenous_neural_v1
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import random
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import torch

from engine.ast_types import apps, const, forall_, prove_decl
from engine.grounded_worlds import (
    FALSE_NAME,
    InventedInvariant,
    TransitionWorld,
    declare_transition_world,
    invent_or_reuse_invariant_proof,
    sample_exogenous_world_tables,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from models.exogenous_neural import (
    ExogenousProofPolicyNet,
    extract_pair_structural_features,
    train_exogenous_policy,
)


def _sample_candidate_pairs(num_states: int, max_pairs: int, rng: random.Random) -> list[tuple[int, int]]:
    pairs = [(s, t) for s in range(num_states) for t in range(num_states) if s != t]
    rng.shuffle(pairs)
    return pairs[:max_pairs]


def _run_world_budgeted(
    *,
    world_seed: int,
    num_states: int,
    num_actions: int,
    max_candidates: int,
    budget: int,
    mode: str,  # "N0_random" | "N1_neural"
    model: ExogenousProofPolicyNet | None,
    epsilon: float,
    out_dir: Path,
    verify_cli: bool = False,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    tables = sample_exogenous_world_tables(num_states=num_states, num_actions=num_actions, seed=world_seed)
    pair_rng = random.Random(world_seed * 13331 + 17)
    sel_rng = random.Random(world_seed * 7919 + 5)
    cand_pairs = _sample_candidate_pairs(num_states, max_candidates, pair_rng)

    collected_feats: list[list[float]] = []
    collected_labels: list[float] = []
    proved = 0
    reused = 0
    attempted = 0
    cli_ok = None
    cli_out = ""

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(f"{mode}_w{world_seed}", "F1", classical_axioms=[], seed=world_seed, reward_weights={}, lean_version="4.24.0")
        world = declare_transition_world(client, db, world_id=1, num_states=num_states, action_tables=tables)
        R = const(world.reach_name)

        feats = [extract_pair_structural_features(world, s, t) for s, t in cand_pairs]
        indices = list(range(len(cand_pairs)))
        selected_idx: list[int] = []

        if mode == "N0_random" or model is None:
            sel_rng.shuffle(indices)
            selected_idx = indices[:budget]
        else:
            scores = model.score_features(feats)
            order = sorted(indices, key=lambda i: scores[i], reverse=True)
            rem = list(order)
            while rem and len(selected_idx) < budget:
                if sel_rng.random() < epsilon:
                    pick = sel_rng.randrange(len(rem))
                else:
                    pick = 0
                selected_idx.append(rem.pop(pick))

        inv_lib: list[InventedInvariant] = []
        inv_counter = [1]
        sol_counter = 1

        for idx in selected_idx:
            s, t = cand_pairs[idx]
            attempted += 1
            goal = forall_(apps(R, const(world.ctor_names[s]), const(world.ctor_names[t])), const(FALSE_NAME), name="h")
            pf, method = invent_or_reuse_invariant_proof(
                client, db, world, s, t, inv_lib, inv_counter, allow_reuse=True
            )
            ok = False
            if pf is not None:
                sol_name = f"MG.S3Sol.{sol_counter:04d}"
                res = client.check_decl(prove_decl(sol_name, goal, pf), commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    sol_counter += 1
                    db.record_declaration("theorem", sol_name, goal, value_ast=pf, used_axioms=[], origin="search")
                    ok = True
                    proved += 1
                    if method == "s2_inv_reuse":
                        reused += 1
            collected_feats.append(feats[idx])
            collected_labels.append(1.0 if ok else 0.0)

        any_axioms = any(d["used_axioms"] for d in db.list_declarations())
        if verify_cli:
            exp = client.export_lean()
            assert exp.get("ok")
            (out_dir / "exported.lean").write_text(exp["source"], encoding="utf-8")
            cli_ok, cli_out = verify_lean_file_cli(exp["source"], lean_backend_dir.resolve())

    return {
        "world_seed": world_seed,
        "num_states": num_states,
        "attempted": attempted,
        "proved": proved,
        "hit_rate": round(proved / max(1, attempted), 4),
        "reused": reused,
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
        "features": collected_feats,
        "labels": collected_labels,
    }


def run_stage3_experiment(
    *,
    train_seeds: list[int],
    eval_same_seeds: list[int],
    eval_oos_seeds: list[int],
    out_dir: Path,
    budget_per_world: int = 6,
    max_candidates: int = 24,
    model_seed: int = 42,
    verify_cli_on_eval: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    torch.manual_seed(model_seed)
    model = ExogenousProofPolicyNet()

    replay_x: list[list[float]] = []
    replay_y: list[float] = []
    train_trajectory: list[dict[str, Any]] = []

    # Phase 1: Multi-generation self-learning on training worlds (exogenous Lean 0/1 signal ONLY)
    n_gens = len(train_seeds)
    for gen, wseed in enumerate(train_seeds):
        eps = 0.35 - 0.30 * (gen / max(1, n_gens - 1))
        w_res = _run_world_budgeted(
            world_seed=wseed,
            num_states=8,
            num_actions=2,
            max_candidates=max_candidates,
            budget=budget_per_world,
            mode="N1_neural" if gen > 0 else "N0_random",
            model=model if gen > 0 else None,
            epsilon=eps,
            out_dir=out_dir / "train" / f"gen{gen:02d}_seed{wseed}",
            verify_cli=False,
            lean_backend_dir=lean_backend_dir,
        )
        replay_x.extend(w_res["features"])
        replay_y.extend(w_res["labels"])
        t_stats = train_exogenous_policy(model, replay_x, replay_y, epochs=15, batch_size=16, lr=3e-3, seed=model_seed + gen * 19)
        train_trajectory.append(
            {
                "gen": gen,
                "world_seed": wseed,
                "attempted": w_res["attempted"],
                "proved": w_res["proved"],
                "hit_rate": w_res["hit_rate"],
                "replay_size": len(replay_y),
                "train_stats": t_stats,
            }
        )

    # Phase 2: Frozen evaluation on strictly unseen worlds (same-size 8st & out-of-size 12st)
    def _eval_split(split_name: str, seeds: list[int], num_states: int) -> dict[str, Any]:
        per_mode: dict[str, list[dict[str, Any]]] = {"N0_random": [], "N1_neural": []}
        for wseed in seeds:
            for m in ("N0_random", "N1_neural"):
                r = _run_world_budgeted(
                    world_seed=wseed,
                    num_states=num_states,
                    num_actions=2,
                    max_candidates=max_candidates,
                    budget=budget_per_world,
                    mode=m,
                    model=model if m == "N1_neural" else None,
                    epsilon=0.0,  # Frozen greedy evaluation
                    out_dir=out_dir / "eval" / split_name / f"seed{wseed}" / m,
                    verify_cli=verify_cli_on_eval,
                    lean_backend_dir=lean_backend_dir,
                )
                r.pop("features", None)
                r.pop("labels", None)
                per_mode[m].append(r)

        agg = {}
        for m in ("N0_random", "N1_neural"):
            tot_att = sum(x["attempted"] for x in per_mode[m])
            tot_prv = sum(x["proved"] for x in per_mode[m])
            agg[m] = {
                "worlds": len(seeds),
                "total_attempted": tot_att,
                "total_proved": tot_prv,
                "hit_rate": round(tot_prv / max(1, tot_att), 4),
                "mean_world_hit_rate": round(sum(x["hit_rate"] for x in per_mode[m]) / max(1, len(seeds)), 4),
                "any_axioms": any(x["any_axioms"] for x in per_mode[m]),
                "all_cli_verified": all(x["cli_verified"] is True for x in per_mode[m]) if verify_cli_on_eval else None,
            }
        paired_wins = sum(
            1 for a, b in zip(per_mode["N1_neural"], per_mode["N0_random"]) if a["proved"] > b["proved"]
        )
        paired_losses = sum(
            1 for a, b in zip(per_mode["N1_neural"], per_mode["N0_random"]) if a["proved"] < b["proved"]
        )
        return {
            "num_states": num_states,
            "seeds": seeds,
            "aggregate": agg,
            "paired_N1_vs_N0": {"wins": paired_wins, "losses": paired_losses, "ties": len(seeds) - paired_wins - paired_losses},
            "worlds": per_mode,
        }

    eval_same = _eval_split("unseen_8st", eval_same_seeds, 8)
    eval_oos = _eval_split("out_of_size_12st", eval_oos_seeds, 12)
    elapsed = round(time.perf_counter() - t0, 3)

    summary = {
        "foundation": "F1",
        "elapsed_sec": elapsed,
        "budget_per_world": budget_per_world,
        "train_worlds": len(train_seeds),
        "train_trajectory": train_trajectory,
        "eval_unseen_8st": eval_same,
        "eval_out_of_size_12st": eval_oos,
    }
    (out_dir / "stage3_summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    lines = [
        "# MathGenesis Stage 3 Report: Exogenous-Signal-Only Neural Self-Learning (`N0_random` vs `N1_neural`)",
        "",
        f"- **Foundation**: `F1` | **Pretrained Weights**: `None` | **Intrinsic Proxy Reward**: `None` (Binary Lean acceptance ONLY)",
        f"- **Training**: `{len(train_seeds)}` exogenous 8-state worlds (`budget={budget_per_world}/world`, elapsed `{elapsed}s`)",
        "",
        "## Held-Out Evaluation (Frozen Policy)",
        "",
        "| Eval Split | Mode | Worlds | Attempted | Proved | Hit Rate | Paired W-L-T (N1 vs N0) | CLI Verify |",
        "|---|---|---:|---:|---:|---:|---|---|",
    ]
    for label, sp in (("Unseen 8-state", eval_same), ("Out-of-Size 12-state", eval_oos)):
        wlt = sp["paired_N1_vs_N0"]
        wlt_s = f"{wlt['wins']}W-{wlt['losses']}L-{wlt['ties']}T"
        for m in ("N0_random", "N1_neural"):
            a = sp["aggregate"][m]
            lines.append(
                f"| {label} | `{m}` | {a['worlds']} | {a['total_attempted']} | {a['total_proved']} "
                f"| {a['hit_rate']*100:.1f}% | {wlt_s if m == 'N1_neural' else '-'} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
            )
    (out_dir / "stage3_report.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Stage 3 exogenous-signal-only self-learning.")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "stage3_exogenous_neural_v1")
    parser.add_argument("--train-worlds", type=int, default=16)
    parser.add_argument("--eval-worlds", type=int, default=10)
    args = parser.parse_args()
    train_seeds = list(range(400, 400 + args.train_worlds))
    eval_same = list(range(500, 500 + args.eval_worlds))
    eval_oos = list(range(550, 550 + args.eval_worlds))
    run_stage3_experiment(
        train_seeds=train_seeds,
        eval_same_seeds=eval_same,
        eval_oos_seeds=eval_oos,
        out_dir=args.out_dir,
        verify_cli_on_eval=True,
    )
    print((args.out_dir / "stage3_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
