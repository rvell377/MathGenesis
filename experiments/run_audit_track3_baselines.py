"""Audit Track 3: Five-Strategy Task-Ordering Baselines Benchmark on Reality-B.

Compares FIVE ordering strategies on the EXACT same unseen evaluation worlds and
full Lv3 unreachability task sets (NO task cherry-picking) across two settings:
  - Reality-B_12st_b4 (eval_num_states=12, eval_step_budget=4)
  - Reality-B_16st_b5 (eval_num_states=16, eval_step_budget=5)

Protocol per seed (2 independent seeds x 30 unseen eval worlds = 60 eval worlds/setting):
  - Train on 24 unseen 8-state Reality-B worlds with train_step_budget=3 using
    strictly binary exogenous Lean outcomes (1 = standalone invariant proved
    within budget, 0 = failed/exceeded).
  - Freeze all learned parameters and evaluate all 5 strategies on the exact
    same 30 unseen eval worlds (full Lv3 task set: up to 12 true + 2 false tasks):
      1. RandomOrder              : random task permutation
      2. StaticHeuristicOrder     : domain-free structural heuristic (ascending
                                    local out-degree / source-target proximity
                                    from extract_pair_structural_features; no learning)
      3. FeatureBucketGreedyOrder : non-neural empirical success-rate table binned
                                    by discrete feature key on train worlds
      4. LinearOrderGuide         : single linear logistic regression (w.x + b)
                                    trained with SGD on the exact same (rx, ry)
      5. MLP_TaskOrderGuide       : PurePythonPolicyMLP (14->32->1) trained on
                                    the exact same (rx, ry)

Independent Lean CLI verification (`verify_lean_file_cli`) is run on the first
10 eval worlds per seed (20/60 eval worlds per setting across all 5 strategies =
100 CLI-verified runs per setting).

Outputs:
  - runs/audit_v32_track3_baselines/summary.json
  - runs/audit_v32_track3_baselines/report.md
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import prove_decl
from engine.contrasting_realities import build_reality_tasks, generate_reality_tables
from engine.grounded_worlds import (
    InventedInvariant,
    declare_transition_world,
    search_invariant_proof,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from models.pure_mlp import (
    FEATURE_DIM,
    PurePythonPolicyMLP,
    _sigmoid,
    extract_pair_structural_features,
)

STRATEGIES = [
    "RandomOrder",
    "StaticHeuristicOrder",
    "FeatureBucketGreedyOrder",
    "LinearOrderGuide",
    "MLP_TaskOrderGuide",
]


def static_heuristic_score(feat: Sequence[float]) -> float:
    """Domain-free structural score (higher = attempt earlier).

    Orders tasks by ascending local out-degree and source-target proximity
    proxy from `extract_pair_structural_features`:
      - f[0]: dst in fwd1_src (1-hop reachable -> penalize heavily)
      - f[1]: dst in fwd2_src (2-hop reachable -> penalize heavily)
      - f[8]: overlap(fwd1_src, bwd1_dst) / |fwd1_src|
      - f[9]: overlap(fwd2_src, bwd1_dst) / |fwd2_src|
      - f[4]: |fwd1_src| / k (local out-degree of src)
      - f[6]: |fwd2_src| / n (2-hop expansion of src)
    """
    proximity_and_degree = (
        2.0 * feat[0]
        + 2.0 * feat[1]
        + 1.0 * feat[8]
        + 1.0 * feat[9]
        + 1.0 * feat[4]
        + 1.0 * feat[6]
    )
    return -proximity_and_degree


class FeatureBucketGreedyModel:
    """Non-neural empirical success-rate table binned by discrete feature key."""

    def __init__(self) -> None:
        self.counts: dict[tuple[int, ...], list[float]] = {}
        self.global_rate: float = 0.5

    @staticmethod
    def _bucket_key(feat: Sequence[float]) -> tuple[int, ...]:
        b_near = 1 if (feat[0] > 0.5 or feat[1] > 0.5) else 0
        b_ovlp = 1 if (feat[8] > 0.0 or feat[9] > 0.0) else 0
        b_deg = min(2, int(round(feat[4] * 2.0)))
        b_ball = min(2, int(feat[6] * 4.0))
        b_self = 1 if feat[12] > 0.5 else 0
        return (b_near, b_ovlp, b_deg, b_ball, b_self)

    def fit(self, features: Sequence[Sequence[float]], labels: Sequence[float]) -> None:
        self.counts.clear()
        total_pos = 0.0
        total_n = 0.0
        for f, y in zip(features, labels):
            key = self._bucket_key(f)
            if key not in self.counts:
                self.counts[key] = [0.0, 0.0]
            self.counts[key][0] += float(y)
            self.counts[key][1] += 1.0
            total_pos += float(y)
            total_n += 1.0
        self.global_rate = (total_pos + 1.0) / (total_n + 2.0)

    def score_features(self, feats: Sequence[Sequence[float]]) -> list[float]:
        out: list[float] = []
        for f in feats:
            key = self._bucket_key(f)
            if key in self.counts:
                pos, cnt = self.counts[key]
                # Empirical Bayes / Laplace-smoothed empirical success rate
                out.append((pos + 1.0 * self.global_rate) / (cnt + 1.0))
            else:
                out.append(self.global_rate)
        return out


class LinearLogisticGuide:
    """Single linear logistic regression (w . x + b) trained via SGD on BCE."""

    def __init__(self, in_dim: int = FEATURE_DIM, seed: int = 42) -> None:
        rng = random.Random(seed)
        scale = math.sqrt(1.0 / in_dim)
        self.in_dim = in_dim
        self.w = [rng.gauss(0.0, scale) for _ in range(in_dim)]
        self.b = 0.0

    def _predict_one(self, x: Sequence[float]) -> float:
        z = self.b
        for i in range(self.in_dim):
            z += self.w[i] * x[i]
        return _sigmoid(z)

    def score_features(self, feats: Sequence[Sequence[float]]) -> list[float]:
        return [self._predict_one(f) for f in feats]

    def train(
        self,
        features: Sequence[Sequence[float]],
        labels: Sequence[float],
        *,
        epochs: int = 18,
        lr: float = 0.05,
        l2: float = 1e-4,
        seed: int = 42,
    ) -> dict[str, float]:
        n = len(features)
        if n < 2:
            return {"samples": float(n), "final_loss": 0.0}
        rng = random.Random(seed)
        idxs = list(range(n))
        final_loss = 0.0
        for _ in range(epochs):
            rng.shuffle(idxs)
            tot_loss = 0.0
            for idx in idxs:
                x = features[idx]
                y = labels[idx]
                p = self._predict_one(x)
                p_clip = min(max(p, 1e-7), 1.0 - 1e-7)
                tot_loss += -(y * math.log(p_clip) + (1.0 - y) * math.log(1.0 - p_clip))
                d_logit = p - y
                self.b -= lr * d_logit
                for i in range(self.in_dim):
                    self.w[i] -= lr * (d_logit * x[i] + l2 * self.w[i])
            final_loss = tot_loss / n
        return {"samples": float(n), "final_loss": round(final_loss, 4)}


def train_models_for_seed(
    *,
    train_seeds: list[int],
    model_seed: int,
    train_step_budget: int,
    out_dir: Path,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> tuple[FeatureBucketGreedyModel, LinearLogisticGuide, PurePythonPolicyMLP, dict[str, Any]]:
    t0 = time.perf_counter()
    bucket_model = FeatureBucketGreedyModel()
    linear_model = LinearLogisticGuide(in_dim=FEATURE_DIM, seed=model_seed)
    mlp_model = PurePythonPolicyMLP(in_dim=FEATURE_DIM, hidden_dim=32, seed=model_seed)

    rx: list[list[float]] = []
    ry: list[float] = []
    any_axioms = False

    for g, ws in enumerate(train_seeds):
        w_dir = out_dir / "train" / f"g{g:02d}_s{ws}"
        w_dir.mkdir(parents=True, exist_ok=True)
        dbp = w_dir / "knowledge.db"
        if dbp.exists():
            dbp.unlink()
        tables = generate_reality_tables(reality="Reality-B", num_states=8, num_actions=3, seed=ws)
        with KnowledgeDB(dbp) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
            assert client.init("F1", classical_axioms=[]).get("ok")
            db.create_run(
                f"T3_tr_{ws}", "F1", classical_axioms=[], seed=ws, reward_weights={}, lean_version="4.24.0"
            )
            world = declare_transition_world(client, db, world_id=1, num_states=8, action_tables=tables)
            tasks, _ = build_reality_tasks(
                world,
                reality="Reality-B",
                seed=ws * 9973 + 41,
                max_lv1_reach=0,
                max_lv2_eq_true=0,
                max_lv2_eq_false=0,
                max_lv3_unreach_true=10,
                max_lv3_unreach_false=2,
            )
            sol_c = 1
            inv_c = [1]
            for task in tasks:
                assert task.src is not None and task.dst is not None
                inv_lib_empty: list[InventedInvariant] = []
                pf, _ = search_invariant_proof(
                    client,
                    db,
                    world,
                    task.src,
                    task.dst,
                    inv_lib_empty,
                    inv_c,
                    allow_reuse=False,
                    step_budget=train_step_budget,
                )
                ok = False
                if pf is not None:
                    res = client.check_decl(prove_decl(f"MG.T3Tr.{sol_c:04d}", task.goal, pf), commit=True)
                    if res.get("used_axioms"):
                        any_axioms = True
                    if res.get("ok") and not res.get("used_axioms"):
                        sol_c += 1
                        ok = True
                rx.append(extract_pair_structural_features(world, task.src, task.dst))
                ry.append(1.0 if ok else 0.0)
            if any(d["used_axioms"] for d in db.list_declarations()):
                any_axioms = True

        # Exact same incremental replay schedule for Linear and MLP
        linear_model.train(rx, ry, epochs=18, lr=0.05, l2=1e-4, seed=model_seed + g * 17)
        mlp_model.train(rx, ry, epochs=18, lr=0.05, l2=1e-4, seed=model_seed + g * 17)

    bucket_model.fit(rx, ry)
    meta = {
        "train_worlds": len(train_seeds),
        "train_samples": len(rx),
        "train_positive_rate": round(sum(ry) / max(1, len(ry)), 4),
        "train_any_axioms": any_axioms,
        "train_wall_time_s": round(time.perf_counter() - t0, 2),
    }
    return bucket_model, linear_model, mlp_model, meta


def eval_single_world(
    *,
    world_seed: int,
    eval_num_states: int,
    eval_step_budget: int,
    strategy: str,
    seed_id: int,
    bucket_model: FeatureBucketGreedyModel,
    linear_model: LinearLogisticGuide,
    mlp_model: PurePythonPolicyMLP,
    w_dir: Path,
    do_cli: bool,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    w_dir.mkdir(parents=True, exist_ok=True)
    dbp = w_dir / "knowledge.db"
    if dbp.exists():
        dbp.unlink()
    tables = generate_reality_tables(
        reality="Reality-B", num_states=eval_num_states, num_actions=3, seed=world_seed
    )
    with KnowledgeDB(dbp) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(
            f"T3_ev_{world_seed}_{strategy}",
            "F1",
            classical_axioms=[],
            seed=world_seed,
            reward_weights={},
            lean_version="4.24.0",
        )
        world = declare_transition_world(
            client, db, world_id=1, num_states=eval_num_states, action_tables=tables
        )
        tasks, truth = build_reality_tasks(
            world,
            reality="Reality-B",
            seed=world_seed * 9973 + 41,
            max_lv1_reach=0,
            max_lv2_eq_true=0,
            max_lv2_eq_false=0,
            max_lv3_unreach_true=12,
            max_lv3_unreach_false=2,
        )

        # Determine ordering of the EXACT SAME full Lv3 task set
        if strategy == "RandomOrder":
            rng = random.Random(world_seed * 31337 + 9 + seed_id * 101)
            ordered_tasks = list(tasks)
            rng.shuffle(ordered_tasks)
        else:
            feats = [extract_pair_structural_features(world, t.src or 0, t.dst or 0) for t in tasks]
            if strategy == "StaticHeuristicOrder":
                scores = [static_heuristic_score(f) for f in feats]
            elif strategy == "FeatureBucketGreedyOrder":
                scores = bucket_model.score_features(feats)
            elif strategy == "LinearOrderGuide":
                scores = linear_model.score_features(feats)
            elif strategy == "MLP_TaskOrderGuide":
                scores = mlp_model.score_features(feats)
            else:
                raise ValueError(f"Unknown strategy: {strategy}")
            order = sorted(range(len(tasks)), key=lambda i: scores[i], reverse=True)
            ordered_tasks = [tasks[i] for i in order]

        inv_lib: list[InventedInvariant] = []
        inv_c = [1]
        sol_c = 1
        true_total = 0
        true_solved = 0
        false_acc = 0
        composes = 0
        cegar_steps = [0]
        any_ax = False

        for task in ordered_tasks:
            assert task.src is not None and task.dst is not None
            is_true = truth[task.task_id]
            if is_true:
                true_total += 1
            pf, method = search_invariant_proof(
                client,
                db,
                world,
                task.src,
                task.dst,
                inv_lib,
                inv_c,
                allow_reuse=True,
                step_budget=eval_step_budget,
                step_counter=cegar_steps,
            )
            if pf is not None:
                res = client.check_decl(prove_decl(f"MG.T3Ev.{sol_c:04d}", task.goal, pf), commit=True)
                if res.get("used_axioms"):
                    any_ax = True
                if res.get("ok") and not res.get("used_axioms"):
                    sol_c += 1
                    db.record_declaration(
                        "theorem",
                        f"MG.T3Ev.{sol_c - 1:04d}",
                        task.goal,
                        value_ast=pf,
                        used_axioms=[],
                        origin="search",
                    )
                    if is_true:
                        true_solved += 1
                        if method == "s2_inv_compose":
                            composes += 1
                    else:
                        false_acc += 1

        if any(d["used_axioms"] for d in db.list_declarations()):
            any_ax = True

        cli_ok = None
        if do_cli:
            exp = client.export_lean()
            assert exp.get("ok")
            cli_ok, _ = verify_lean_file_cli(exp["source"], lean_backend_dir.resolve())

    return {
        "world_seed": world_seed,
        "true_total": true_total,
        "true_solved": true_solved,
        "solve_rate": true_solved / max(1, true_total),
        "false_accepted": false_acc,
        "composes": composes,
        "cegar_steps": cegar_steps[0],
        "invariants": len(inv_lib),
        "any_axioms": any_ax,
        "cli_ok": cli_ok,
    }


def _pairwise_wlt(a_runs: list[dict[str, Any]], b_runs: list[dict[str, Any]]) -> dict[str, Any]:
    w = l = t = 0
    for ra, rb in zip(a_runs, b_runs):
        if ra["true_solved"] > rb["true_solved"]:
            w += 1
        elif ra["true_solved"] < rb["true_solved"]:
            l += 1
        else:
            t += 1
    return {"wlt": f"{w}W-{l}L-{t}T", "wins": w, "losses": l, "ties": t}


def aggregate_setting(
    per_strategy_runs: dict[str, list[dict[str, Any]]],
    *,
    cli_verified_worlds: int,
    total_eval_worlds: int,
    wall_time_s: float,
) -> dict[str, Any]:
    rand_runs = per_strategy_runs["RandomOrder"]
    lin_runs = per_strategy_runs["LinearOrderGuide"]
    rand_mean = sum(r["solve_rate"] for r in rand_runs) / len(rand_runs)
    lin_mean = sum(r["solve_rate"] for r in lin_runs) / len(lin_runs)

    strat_summary: dict[str, Any] = {}
    false_total = 0
    any_ax = False
    cli_all_passed = True

    for s in STRATEGIES:
        runs = per_strategy_runs[s]
        mean_sr = sum(r["solve_rate"] for r in runs) / len(runs)
        pooled_solved = sum(r["true_solved"] for r in runs)
        pooled_total = sum(r["true_total"] for r in runs)
        fa = sum(r["false_accepted"] for r in runs)
        ax = any(r["any_axioms"] for r in runs)
        cli_runs = [r for r in runs if r["cli_ok"] is not None]
        cli_pass = all(r["cli_ok"] is True for r in cli_runs)
        false_total += fa
        any_ax = any_ax or ax
        cli_all_passed = cli_all_passed and cli_pass

        vs_rand = _pairwise_wlt(runs, rand_runs)
        vs_lin = _pairwise_wlt(runs, lin_runs)

        strat_summary[s] = {
            "solve_rate": round(mean_sr, 4),
            "pooled_solved": f"{pooled_solved}/{pooled_total}",
            "delta_vs_random_pt": round((mean_sr - rand_mean) * 100.0, 2),
            "delta_vs_linear_pt": round((mean_sr - lin_mean) * 100.0, 2),
            "wlt_vs_random": vs_rand["wlt"],
            "wlt_vs_linear": vs_lin["wlt"],
            "cegar_steps_total": sum(r["cegar_steps"] for r in runs),
            "cegar_steps_mean": round(sum(r["cegar_steps"] for r in runs) / len(runs), 2),
            "composes_total": sum(r["composes"] for r in runs),
            "composes_mean": round(sum(r["composes"] for r in runs) / len(runs), 2),
            "invariants_mean": round(sum(r["invariants"] for r in runs) / len(runs), 2),
            "false_accepted": fa,
            "any_axioms": ax,
            "cli_verified_runs": sum(1 for r in cli_runs if r["cli_ok"] is True),
            "cli_checked_runs": len(cli_runs),
        }

    # Extra pairwise: MLP vs every other strategy
    mlp_runs = per_strategy_runs["MLP_TaskOrderGuide"]
    mlp_vs_all = {
        other: _pairwise_wlt(mlp_runs, per_strategy_runs[other])["wlt"]
        for other in STRATEGIES
        if other != "MLP_TaskOrderGuide"
    }

    return {
        "total_eval_worlds": total_eval_worlds,
        "cli_verified_worlds": cli_verified_worlds,
        "cli_all_passed": cli_all_passed,
        "false_accepted": false_total,
        "any_axioms": any_ax,
        "wall_time_s": round(wall_time_s, 2),
        "strategies": strat_summary,
        "mlp_vs_all_wlt": mlp_vs_all,
    }


def main() -> None:
    out_dir = ROOT / "runs" / "audit_v32_track3_baselines"
    out_dir.mkdir(parents=True, exist_ok=True)
    t_total = time.perf_counter()

    seed_configs = [
        {
            "seed_id": 0,
            "model_seed": 42,
            "train_seeds": list(range(30000, 30024)),  # 24 train worlds
            "eval_seeds": list(range(31000, 31030)),   # 30 eval worlds
        },
        {
            "seed_id": 1,
            "model_seed": 137,
            "train_seeds": list(range(32000, 32024)),  # 24 train worlds
            "eval_seeds": list(range(33000, 33030)),   # 30 eval worlds
        },
    ]
    cli_sample_per_seed = 10  # >= 10 eval worlds per seed -> 20/60 worlds per setting

    settings = [
        {"name": "Reality-B_12st_b4", "eval_num_states": 12, "eval_step_budget": 4},
        {"name": "Reality-B_16st_b5", "eval_num_states": 16, "eval_step_budget": 5},
    ]

    # 1. Train models once per seed on 24 8-state Reality-B worlds (train_step_budget=3)
    trained_by_seed: list[dict[str, Any]] = []
    for cfg in seed_configs:
        print(
            f"[Track3] Training seed {cfg['seed_id']} (model_seed={cfg['model_seed']}, "
            f"24 x 8-state worlds, budget=3)...",
            flush=True,
        )
        bm, lm, mm, meta = train_models_for_seed(
            train_seeds=cfg["train_seeds"],
            model_seed=cfg["model_seed"],
            train_step_budget=3,
            out_dir=out_dir / f"seed{cfg['seed_id']}",
        )
        print(
            f"  -> samples={meta['train_samples']} pos_rate={meta['train_positive_rate']:.3f} "
            f"any_axioms={meta['train_any_axioms']} ({meta['train_wall_time_s']}s)",
            flush=True,
        )
        trained_by_seed.append(
            {
                "cfg": cfg,
                "bucket_model": bm,
                "linear_model": lm,
                "mlp_model": mm,
                "train_meta": meta,
            }
        )

    # 2. Evaluate all 5 strategies on both settings across both seeds (60 eval worlds/setting)
    settings_results: dict[str, Any] = {}
    for spec in settings:
        sname = spec["name"]
        n_st = spec["eval_num_states"]
        budget = spec["eval_step_budget"]
        t_set = time.perf_counter()
        print(f"[Track3] Evaluating setting {sname} (60 eval worlds x 5 strategies)...", flush=True)

        pooled_runs: dict[str, list[dict[str, Any]]] = {s: [] for s in STRATEGIES}
        per_seed_summaries: list[dict[str, Any]] = []

        for entry in trained_by_seed:
            cfg = entry["cfg"]
            sid = cfg["seed_id"]
            t_sd = time.perf_counter()
            seed_runs: dict[str, list[dict[str, Any]]] = {s: [] for s in STRATEGIES}

            for idx, ws in enumerate(cfg["eval_seeds"]):
                do_cli = idx < cli_sample_per_seed
                for strat in STRATEGIES:
                    res = eval_single_world(
                        world_seed=ws,
                        eval_num_states=n_st,
                        eval_step_budget=budget,
                        strategy=strat,
                        seed_id=sid,
                        bucket_model=entry["bucket_model"],
                        linear_model=entry["linear_model"],
                        mlp_model=entry["mlp_model"],
                        w_dir=out_dir / sname / f"seed{sid}" / f"s{ws}" / strat,
                        do_cli=do_cli,
                    )
                    seed_runs[strat].append(res)
                    pooled_runs[strat].append(res)

            seed_agg = aggregate_setting(
                seed_runs,
                cli_verified_worlds=cli_sample_per_seed,
                total_eval_worlds=len(cfg["eval_seeds"]),
                wall_time_s=time.perf_counter() - t_sd,
            )
            seed_agg["seed_id"] = sid
            seed_agg["model_seed"] = cfg["model_seed"]
            per_seed_summaries.append(seed_agg)
            print(
                f"  -> {sname} seed{sid}: "
                + " | ".join(
                    f"{s}={seed_agg['strategies'][s]['solve_rate']*100:.1f}%"
                    for s in STRATEGIES
                )
                + f" ({seed_agg['wall_time_s']}s)",
                flush=True,
            )

        pooled_agg = aggregate_setting(
            pooled_runs,
            cli_verified_worlds=cli_sample_per_seed * len(seed_configs),
            total_eval_worlds=sum(len(c["eval_seeds"]) for c in seed_configs),
            wall_time_s=time.perf_counter() - t_set,
        )
        pooled_agg["eval_num_states"] = n_st
        pooled_agg["eval_step_budget"] = budget
        pooled_agg["per_seed"] = per_seed_summaries
        settings_results[sname] = pooled_agg

    total_wall_time_s = round(time.perf_counter() - t_total, 2)
    global_false = sum(v["false_accepted"] for v in settings_results.values())
    global_axioms = (
        any(v["any_axioms"] for v in settings_results.values())
        or any(e["train_meta"]["train_any_axioms"] for e in trained_by_seed)
    )
    global_cli_pass = all(v["cli_all_passed"] for v in settings_results.values())

    summary = {
        "experiment": "audit_v32_track3_baselines",
        "reality": "Reality-B",
        "foundation": "F1 (zero Nat, zero axioms)",
        "train_worlds_per_seed": 24,
        "eval_worlds_per_seed": 30,
        "num_seeds": len(seed_configs),
        "total_eval_worlds_per_setting": 60,
        "cli_verified_worlds_per_setting": cli_sample_per_seed * len(seed_configs),
        "global_false_accepted": global_false,
        "global_any_axioms": global_axioms,
        "global_cli_all_passed": global_cli_pass,
        "total_wall_time_s": total_wall_time_s,
        "train_summary": [
            {"seed_id": e["cfg"]["seed_id"], "model_seed": e["cfg"]["model_seed"], **e["train_meta"]}
            for e in trained_by_seed
        ],
        "settings": settings_results,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Write Markdown report
    lines = [
        "# Audit Track 3: Five-Strategy Task-Ordering Baselines Benchmark (`Reality-B`)",
        "",
        f"- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)",
        f"- **Protocol**: 24 train worlds (8-state, `step_budget=3`) x 2 seeds; 30 unseen eval worlds x 2 seeds = **60 eval worlds per setting** on the exact same full Lv3 task sets",
        f"- **Verification**: `false_accepted = {global_false}`, `any_axioms = {global_axioms}`, "
        f"`cli_verified_worlds = {cli_sample_per_seed * len(seed_configs)}/60` per setting (10/30 per seed x 5 strategies = 100 CLI runs/setting, all PASS={global_cli_pass})",
        f"- **Total Wall Time**: `{total_wall_time_s}s`",
        "",
    ]

    for spec in settings:
        sname = spec["name"]
        agg = settings_results[sname]
        lines.extend([
            f"## {sname} (60 Unseen Eval Worlds, `cli_verified_worlds={agg['cli_verified_worlds']}/{agg['total_eval_worlds']}`, `{agg['wall_time_s']}s`)",
            "",
            "| Strategy | Solve% | Pooled | vs Random (pt) | W-L-T vs Random | vs Linear (pt) | W-L-T vs Linear | Mean CEGAR Steps | Total Composes | False Acc |",
            "|---|---:|---|---:|---|---:|---|---:|---:|---:|",
        ])
        for strat in STRATEGIES:
            st = agg["strategies"][strat]
            lines.append(
                f"| `{strat}` | **{st['solve_rate']*100:.2f}%** | {st['pooled_solved']} "
                f"| {st['delta_vs_random_pt']:+.2f} | {st['wlt_vs_random']} "
                f"| {st['delta_vs_linear_pt']:+.2f} | {st['wlt_vs_linear']} "
                f"| {st['cegar_steps_mean']:.2f} | {st['composes_total']} | {st['false_accepted']} |"
            )
        lines.extend([
            "",
            f"- **MLP pairwise W-L-T vs all baselines**: `{agg['mlp_vs_all_wlt']}`",
            "",
            "### Per-Seed Breakdown",
            "",
            "| Seed | RandomOrder | StaticHeuristicOrder | FeatureBucketGreedyOrder | LinearOrderGuide | MLP_TaskOrderGuide | CLI Worlds |",
            "|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for sd in agg["per_seed"]:
            lines.append(
                f"| {sd['seed_id']} (s={sd['model_seed']}) "
                f"| {sd['strategies']['RandomOrder']['solve_rate']*100:.2f}% "
                f"| {sd['strategies']['StaticHeuristicOrder']['solve_rate']*100:.2f}% "
                f"| {sd['strategies']['FeatureBucketGreedyOrder']['solve_rate']*100:.2f}% "
                f"| {sd['strategies']['LinearOrderGuide']['solve_rate']*100:.2f}% "
                f"| **{sd['strategies']['MLP_TaskOrderGuide']['solve_rate']*100:.2f}%** "
                f"| {sd['cli_verified_worlds']}/{sd['total_eval_worlds']} |"
            )
        lines.append("")

    (out_dir / "report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[Track3] Done in {total_wall_time_s}s. Saved to {out_dir}", flush=True)


if __name__ == "__main__":
    main()
