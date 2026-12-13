"""Phase 4 (v4.1 Fix 6) Track 3: High-Power Independent-World Study (1,100 Unique Unseen Worlds).

Directly fixes the v4.0 §4.2 reused-30-world critique by evaluating 10 independent
training seeds (0..9) on strictly disjoint unseen Reality-B worlds per seed:

  - Training data per seed: 24 disjoint `12st_b4` worlds (`10000 + seed*100 .. +23`)
  - Shared validation split: 8 disjoint `12st_b4` worlds (`55000 .. 55007`) for 50-epoch curves
  - Disjoint unseen evaluation worlds per seed (ZERO world reuse across seeds):
      * `12st_b4`: 50 unique worlds/seed (`100000 + seed*1000 + 0..49`) -> 500 unique worlds
      * `16st_b5`: 50 unique worlds/seed (`200000 + seed*1000 + 0..49`) -> 500 unique worlds
      * `24st_b6`: 10 unique worlds/seed (`300000 + seed*1000 + 0..9`)  -> 100 unique worlds
      * Total = 1,100 genuinely unique unseen worlds (1,348 total unique worlds incl. train/val)
  - 5 Strategies on identical fixed task banks per world:
      1. RandomOrder
      2. StaticHeuristicOrder
      3. LinearOrderGuide      (14-dim hand-crafted features)
      4. MLP_TaskOrderGuide    (14-dim hand-crafted features)
      5. MPNN_OrderGuide       (raw transition graph adjacency + one-hot (src, dst), zero hand-crafted features)
  - Statistical rigor on exact per-world paired differences across all 500/500/100 worlds:
      * Pooled solve rate & 10-seed mean +/- std
      * Exact paired W-L-T across independent worlds
      * Paired bootstrap 95% CI (n_boot=5000)
      * Two-sided Wilcoxon signed-rank test (midranks + tie & continuity correction)
  - 50-epoch train/val loss & accuracy learning curves (mean +/- std across 10 seeds)
  - Independent Lean 4.24.0 CLI verification on stratified sample:
      * 2 worlds * 5 strategies * 10 seeds * 2 main settings + 1 * 5 * 10 at 24st_b6 = 250 CLI runs

Outputs:
  - runs/v41_track3_independent/checkpoint_seed_<0..9>.json
  - runs/v41_track3_independent/summary.json
  - runs/v41_track3_independent/report.md
"""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import math
import os
from pathlib import Path
import random
import statistics
import sys
import time
from typing import Any, Sequence

import torch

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
from experiments.run_audit_track3_baselines import static_heuristic_score
from experiments.run_v40_track3_multiseed_gnn import (
    MPNN_OrderGuide,
    TorchLinearOrderGuide,
    TorchMLPOrderGuide,
    build_raw_graph_tensors,
    train_all_models_with_curves,
)
from models.pure_mlp import extract_pair_structural_features

STRATEGIES = [
    "RandomOrder",
    "StaticHeuristicOrder",
    "LinearOrderGuide",
    "MLP_TaskOrderGuide",
    "MPNN_OrderGuide",
]

MODEL_NAMES = (
    "LinearOrderGuide",
    "MLP_TaskOrderGuide",
    "MPNN_OrderGuide",
)

SEEDS = list(range(10))
EPOCHS = 50
VAL_SEEDS = list(range(55000, 55008))

# (setting_name, num_states, step_budget, base_seed_offset, n_worlds_per_seed, cli_worlds_per_seed)
SETTING_SPECS: list[tuple[str, int, int, int, int, int]] = [
    ("12st_b4", 12, 4, 100000, 50, 2),
    ("16st_b5", 16, 5, 200000, 50, 2),
    ("24st_b6", 24, 6, 300000, 10, 1),
]

PAIRWISE_SPECS: list[tuple[str, str, str]] = [
    ("MLP_vs_Linear", "MLP_TaskOrderGuide", "LinearOrderGuide"),
    ("MPNN_vs_Linear", "MPNN_OrderGuide", "LinearOrderGuide"),
    ("MPNN_vs_MLP", "MPNN_OrderGuide", "MLP_TaskOrderGuide"),
    ("MPNN_vs_Random", "MPNN_OrderGuide", "RandomOrder"),
    ("MLP_vs_Random", "MLP_TaskOrderGuide", "RandomOrder"),
    ("Linear_vs_Random", "LinearOrderGuide", "RandomOrder"),
    ("Static_vs_Random", "StaticHeuristicOrder", "RandomOrder"),
    ("MPNN_vs_Static", "MPNN_OrderGuide", "StaticHeuristicOrder"),
    ("MLP_vs_Static", "MLP_TaskOrderGuide", "StaticHeuristicOrder"),
    ("Linear_vs_Static", "LinearOrderGuide", "StaticHeuristicOrder"),
]


def _mean_std(vals: Sequence[float]) -> tuple[float, float]:
    if not vals:
        return 0.0, 0.0
    m = statistics.mean(vals)
    s = statistics.stdev(vals) if len(vals) > 1 else 0.0
    return round(m, 4), round(s, 4)


def paired_wlt(a_runs: Sequence[dict[str, Any]], b_runs: Sequence[dict[str, Any]]) -> dict[str, Any]:
    w = l = t = 0
    for ra, rb in zip(a_runs, b_runs):
        sa, sb = ra["true_solved"], rb["true_solved"]
        if sa > sb:
            w += 1
        elif sa < sb:
            l += 1
        else:
            t += 1
    return {"wins": w, "losses": l, "ties": t, "str": f"{w}W-{l}L-{t}T"}


def paired_bootstrap_ci(
    diffs: Sequence[float],
    *,
    n_boot: int = 5000,
    alpha: float = 0.05,
    rng_seed: int = 20260410,
) -> dict[str, float]:
    n = len(diffs)
    if n == 0:
        return {"mean_diff": 0.0, "ci_low": 0.0, "ci_high": 0.0, "p_boot_gt0": 0.5}
    mean_obs = sum(diffs) / n
    rng = random.Random(rng_seed)
    boot_means: list[float] = []
    gt0 = 0
    for _ in range(n_boot):
        s = 0.0
        for _ in range(n):
            s += diffs[rng.randrange(n)]
        bm = s / n
        boot_means.append(bm)
        if bm > 0.0:
            gt0 += 1
    boot_means.sort()
    lo_idx = max(0, min(n_boot - 1, int(math.floor((alpha / 2.0) * n_boot))))
    hi_idx = max(0, min(n_boot - 1, int(math.ceil((1.0 - alpha / 2.0) * n_boot)) - 1))
    return {
        "mean_diff": round(mean_obs, 6),
        "ci_low": round(boot_means[lo_idx], 6),
        "ci_high": round(boot_means[hi_idx], 6),
        "p_boot_gt0": round(gt0 / n_boot, 4),
    }


def wilcoxon_signed_rank_two_sided(diffs: Sequence[float]) -> dict[str, Any]:
    """Two-sided Wilcoxon signed-rank test (drops zeros, midranks + tie & continuity correction)."""
    nz = [d for d in diffs if abs(d) > 1e-12]
    n = len(nz)
    if n == 0:
        return {
            "n_nonzero": 0,
            "w_plus": 0.0,
            "w_minus": 0.0,
            "z_stat": 0.0,
            "p_value": 1.0,
        }

    # Sort by absolute value to assign midranks
    indexed = sorted(((abs(d), d) for d in nz), key=lambda x: x[0])
    w_plus = 0.0
    w_minus = 0.0
    tie_corr_sum = 0.0

    i = 0
    while i < n:
        j = i + 1
        while j < n and abs(indexed[j][0] - indexed[i][0]) <= 1e-12:
            j += 1
        t = j - i
        # 1-based ranks from i+1 to j -> average rank = (i + 1 + j) / 2
        midrank = 0.5 * (i + 1 + j)
        if t > 1:
            tie_corr_sum += float(t * t * t - t)
        for k in range(i, j):
            if indexed[k][1] > 0.0:
                w_plus += midrank
            else:
                w_minus += midrank
        i = j

    mu = n * (n + 1) / 4.0
    var = (n * (n + 1) * (2 * n + 1)) / 24.0 - tie_corr_sum / 48.0
    if var <= 0.0:
        return {
            "n_nonzero": n,
            "w_plus": round(w_plus, 3),
            "w_minus": round(w_minus, 3),
            "z_stat": 0.0,
            "p_value": 1.0,
        }
    diff_mu = abs(w_plus - mu)
    z_corr = max(0.0, diff_mu - 0.5) / math.sqrt(var)
    p_val = math.erfc(z_corr / math.sqrt(2.0))
    # Preserve sign of direction in z_stat (positive if w_plus > mu)
    z_signed = z_corr if w_plus >= mu else -z_corr
    return {
        "n_nonzero": n,
        "w_plus": round(w_plus, 3),
        "w_minus": round(w_minus, 3),
        "z_stat": round(z_signed, 4),
        "p_value": float(f"{p_val:.4e}") if p_val < 1e-4 else round(p_val, 6),
    }


def collect_exogenous_dataset_fast(
    *,
    client: KernelClient,
    world_seeds: Sequence[int],
    num_states: int,
    step_budget: int,
) -> tuple[list[dict[str, Any]], bool]:
    """Collect strictly exogenous Lean binary outcomes using a persistent KernelClient."""
    dataset: list[dict[str, Any]] = []
    any_axioms = False

    for ws in world_seeds:
        tables = generate_reality_tables(
            reality="Reality-B", num_states=num_states, num_actions=3, seed=ws
        )
        with KnowledgeDB(":memory:") as db:
            assert client.init("F1", classical_axioms=[]).get("ok")
            db.create_run(
                f"v41_t3_ds_{ws}",
                "F1",
                classical_axioms=[],
                seed=ws,
                reward_weights={},
                lean_version="4.24.0",
            )
            world = declare_transition_world(
                client, db, world_id=1, num_states=num_states, action_tables=tables
            )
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
            feats: list[list[float]] = []
            pairs: list[tuple[int, int]] = []
            labels: list[float] = []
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
                    step_budget=step_budget,
                )
                ok = False
                if pf is not None:
                    res = client.check_decl(
                        prove_decl(f"MG.T3Tr.{sol_c:04d}", task.goal, pf), commit=True
                    )
                    if res.get("used_axioms"):
                        any_axioms = True
                    if res.get("ok") and not res.get("used_axioms"):
                        sol_c += 1
                        ok = True
                feats.append(extract_pair_structural_features(world, task.src, task.dst))
                pairs.append((task.src, task.dst))
                labels.append(1.0 if ok else 0.0)
            if any(d["used_axioms"] for d in db.list_declarations()):
                any_axioms = True

        dataset.append({
            "world_seed": ws,
            "num_states": num_states,
            "tables": tables,
            "feats": feats,
            "pairs": pairs,
            "labels": labels,
        })

    return dataset, any_axioms


def _attach_graph_tensors(worlds: list[dict[str, Any]]) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for w in worlds:
        a_fwd, a_bwd = build_raw_graph_tensors(w["num_states"], w["tables"])
        out.append({
            "world_seed": w["world_seed"],
            "num_states": w["num_states"],
            "a_fwd": a_fwd,
            "a_bwd": a_bwd,
            "feats": w["feats"],
            "pairs": [tuple(p) for p in w["pairs"]],
            "labels": w["labels"],
        })
    return out


def eval_single_world_fast(
    *,
    client: KernelClient,
    world_seed: int,
    eval_num_states: int,
    eval_step_budget: int,
    strategy: str,
    seed_id: int,
    linear_model: TorchLinearOrderGuide,
    mlp_model: TorchMLPOrderGuide,
    mpnn_model: MPNN_OrderGuide,
    do_cli: bool,
    cli_export_path: Path | None,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    tables = generate_reality_tables(
        reality="Reality-B", num_states=eval_num_states, num_actions=3, seed=world_seed
    )
    with KnowledgeDB(":memory:") as db:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(
            f"v41_t3_ev_{world_seed}_{strategy}",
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

        if strategy == "RandomOrder":
            rng = random.Random(world_seed * 31337 + 9 + seed_id * 101)
            ordered_tasks = list(tasks)
            rng.shuffle(ordered_tasks)
        elif strategy == "MPNN_OrderGuide":
            pairs = [(t.src or 0, t.dst or 0) for t in tasks]
            scores = mpnn_model.score_world_pairs(world, pairs)
            order = sorted(range(len(tasks)), key=lambda i: scores[i], reverse=True)
            ordered_tasks = [tasks[i] for i in order]
        else:
            feats = [
                extract_pair_structural_features(world, t.src or 0, t.dst or 0) for t in tasks
            ]
            if strategy == "StaticHeuristicOrder":
                scores = [static_heuristic_score(f) for f in feats]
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
        any_ax = False

        for task in ordered_tasks:
            assert task.src is not None and task.dst is not None
            is_true = bool(truth[task.task_id])
            if is_true:
                true_total += 1
            pf, _ = search_invariant_proof(
                client,
                db,
                world,
                task.src,
                task.dst,
                inv_lib,
                inv_c,
                allow_reuse=True,
                step_budget=eval_step_budget,
            )
            if pf is not None:
                res = client.check_decl(
                    prove_decl(f"MG.T3Ev.{sol_c:04d}", task.goal, pf), commit=True
                )
                if res.get("used_axioms"):
                    any_ax = True
                if res.get("ok") and not res.get("used_axioms"):
                    sol_c += 1
                    if is_true:
                        true_solved += 1
                    else:
                        false_acc += 1

        if any(d["used_axioms"] for d in db.list_declarations()):
            any_ax = True

        src_lean = ""
        if do_cli:
            exp = client.export_lean()
            assert exp.get("ok")
            src_lean = exp["source"]
            if cli_export_path is not None:
                cli_export_path.parent.mkdir(parents=True, exist_ok=True)
                cli_export_path.write_text(src_lean, encoding="utf-8")

    cli_ok = None
    if do_cli:
        cli_ok, _ = verify_lean_file_cli(src_lean, lean_backend_dir.resolve())

    return {
        "world_seed": world_seed,
        "true_solved": true_solved,
        "true_total": true_total,
        "solve_rate": round(true_solved / true_total, 6) if true_total else 1.0,
        "false_accepted": false_acc,
        "any_axioms": any_ax,
        "cli_verified": cli_ok,
    }


def run_single_seed_worker(
    seed: int,
    val_worlds_raw: list[dict[str, Any]],
    out_root_str: str,
) -> dict[str, Any]:
    """Train & evaluate one independent seed, checkpointing to disk."""
    torch.set_num_threads(1)
    out_root = Path(out_root_str)
    ckpt_path = out_root / f"checkpoint_seed_{seed}.json"
    if ckpt_path.exists():
        data = json.loads(ckpt_path.read_text(encoding="utf-8"))
        print(f"[v4.1 Track3] Seed {seed}: loaded existing checkpoint {ckpt_path.name}", flush=True)
        return data

    t_s0 = time.perf_counter()
    train_seeds = list(range(10000 + seed * 100, 10000 + seed * 100 + 24))
    model_seed = 42 + seed * 100
    val_worlds = _attach_graph_tensors(val_worlds_raw)

    seed_any_ax = False
    seed_false_acc = 0
    cli_total = 0
    cli_passed = 0

    with KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        train_worlds_raw, tr_ax = collect_exogenous_dataset_fast(
            client=client,
            world_seeds=train_seeds,
            num_states=12,
            step_budget=4,
        )
        seed_any_ax = seed_any_ax or tr_ax
        train_worlds = _attach_graph_tensors(train_worlds_raw)
        n_tr_samples = sum(len(w["labels"]) for w in train_worlds)
        tr_pos_rate = sum(sum(w["labels"]) for w in train_worlds) / max(1, n_tr_samples)

        lin_m, mlp_m, mpnn_m, curves = train_all_models_with_curves(
            train_worlds=train_worlds,
            val_worlds=val_worlds,
            model_seed=model_seed,
            epochs=EPOCHS,
        )

        settings_runs: dict[str, dict[str, list[dict[str, Any]]]] = {}
        settings_means: dict[str, dict[str, float]] = {}

        for s_name, n_st, b_st, base_offset, n_worlds, cli_n in SETTING_SPECS:
            ev_seeds = [base_offset + seed * 1000 + i for i in range(n_worlds)]
            settings_runs[s_name] = {}
            settings_means[s_name] = {}
            for st in STRATEGIES:
                runs: list[dict[str, Any]] = []
                for idx_w, ws in enumerate(ev_seeds):
                    do_cli = idx_w < cli_n
                    cli_path = (
                        out_root / "cli_exports" / f"seed{seed}" / s_name / f"{st}_s{ws}.lean"
                        if do_cli
                        else None
                    )
                    r = eval_single_world_fast(
                        client=client,
                        world_seed=ws,
                        eval_num_states=n_st,
                        eval_step_budget=b_st,
                        strategy=st,
                        seed_id=seed,
                        linear_model=lin_m,
                        mlp_model=mlp_m,
                        mpnn_model=mpnn_m,
                        do_cli=do_cli,
                        cli_export_path=cli_path,
                    )
                    runs.append(r)
                    seed_false_acc += r["false_accepted"]
                    seed_any_ax = seed_any_ax or r["any_axioms"]
                    if do_cli:
                        cli_total += 1
                        if r["cli_verified"] is True:
                            cli_passed += 1
                settings_runs[s_name][st] = runs
                mean_rate = sum(r["solve_rate"] for r in runs) / len(runs)
                settings_means[s_name][st] = round(mean_rate, 6)

    wall_s = round(time.perf_counter() - t_s0, 2)
    payload = {
        "seed": seed,
        "model_seed": model_seed,
        "train_worlds": len(train_seeds),
        "train_samples": n_tr_samples,
        "train_positive_rate": round(tr_pos_rate, 4),
        "wall_time_s": wall_s,
        "any_axioms": seed_any_ax,
        "false_accepted": seed_false_acc,
        "cli_passed": cli_passed,
        "cli_total": cli_total,
        "curves": curves,
        "settings_means": settings_means,
        "settings_runs": settings_runs,
    }
    tmp_path = out_root / f"checkpoint_seed_{seed}.json.tmp"
    tmp_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    tmp_path.replace(ckpt_path)

    msg_parts = [f"Seed {seed} done in {wall_s:.1f}s (CLI {cli_passed}/{cli_total})"]
    for s_name, _, _, _, _, _ in SETTING_SPECS:
        sm = settings_means[s_name]
        msg_parts.append(
            f"{s_name}[Rnd={sm['RandomOrder']*100:.1f}%, St={sm['StaticHeuristicOrder']*100:.1f}%, "
            f"Lin={sm['LinearOrderGuide']*100:.1f}%, MLP={sm['MLP_TaskOrderGuide']*100:.1f}%, "
            f"MPNN={sm['MPNN_OrderGuide']*100:.1f}%]"
        )
    print("[v4.1 Track3] " + " | ".join(msg_parts), flush=True)
    return payload


def verify_world_seed_disjointness() -> dict[str, int]:
    """Assert zero world reuse across train, val, and all 1,100 unseen eval worlds."""
    all_seeds: list[int] = list(VAL_SEEDS)
    eval_seeds: list[int] = []
    for seed in SEEDS:
        all_seeds.extend(range(10000 + seed * 100, 10000 + seed * 100 + 24))
        for _, _, _, base_offset, n_worlds, _ in SETTING_SPECS:
            ev = [base_offset + seed * 1000 + i for i in range(n_worlds)]
            all_seeds.extend(ev)
            eval_seeds.extend(ev)
    assert len(eval_seeds) == len(set(eval_seeds)) == 1100, (
        f"Expected 1100 unique eval worlds, got {len(set(eval_seeds))}/{len(eval_seeds)}"
    )
    assert len(all_seeds) == len(set(all_seeds)), (
        f"World seed overlap detected: {len(set(all_seeds))} unique out of {len(all_seeds)}"
    )
    return {
        "unique_val_worlds": len(VAL_SEEDS),
        "unique_train_worlds": len(SEEDS) * 24,
        "unique_eval_worlds": len(eval_seeds),
        "total_unique_worlds": len(all_seeds),
    }


def main() -> None:
    out_root = ROOT / "runs" / "v41_track3_independent"
    out_root.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()

    disjoint_info = verify_world_seed_disjointness()
    print(
        f"[v4.1 Track3] Verified ZERO world reuse: {disjoint_info['unique_eval_worlds']} unique eval worlds "
        f"({disjoint_info['total_unique_worlds']} total incl. train/val).",
        flush=True,
    )

    val_cache = out_root / "val_12st_b4_cache.json"
    if val_cache.exists():
        val_blob = json.loads(val_cache.read_text(encoding="utf-8"))
        val_worlds_raw = val_blob["worlds"]
        val_any_ax = bool(val_blob["any_axioms"])
        print("[v4.1 Track3] Loaded cached shared 8-world 12st_b4 validation set.", flush=True)
    else:
        print("[v4.1 Track3] Collecting shared 8-world 12st_b4 validation set...", flush=True)
        with KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
            val_worlds_raw, val_any_ax = collect_exogenous_dataset_fast(
                client=client,
                world_seeds=VAL_SEEDS,
                num_states=12,
                step_budget=4,
            )
        val_cache.write_text(
            json.dumps({"any_axioms": val_any_ax, "worlds": val_worlds_raw}),
            encoding="utf-8",
        )

    max_workers = min(5, os.cpu_count() or 1, len(SEEDS))
    print(
        f"[v4.1 Track3] Running {len(SEEDS)} independent seeds ({EPOCHS} epochs each) "
        f"with {max_workers} parallel workers...",
        flush=True,
    )

    seed_payloads_by_id: dict[int, dict[str, Any]] = {}
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        futs = {
            pool.submit(run_single_seed_worker, seed, val_worlds_raw, str(out_root)): seed
            for seed in SEEDS
        }
        for fut in as_completed(futs):
            seed = futs[fut]
            seed_payloads_by_id[seed] = fut.result()

    seed_payloads = [seed_payloads_by_id[s] for s in SEEDS]

    # Global safety & CLI verification counters
    global_any_ax = val_any_ax or any(p["any_axioms"] for p in seed_payloads)
    global_false_acc = sum(p["false_accepted"] for p in seed_payloads)
    cli_passed = sum(p["cli_passed"] for p in seed_payloads)
    cli_total = sum(p["cli_total"] for p in seed_payloads)

    # Aggregate 50-epoch learning curves across 10 seeds
    agg_curves: dict[str, list[dict[str, float]]] = {}
    overfit_summary: dict[str, dict[str, float]] = {}
    for mname in MODEL_NAMES:
        ep_list: list[dict[str, float]] = []
        for ep_idx in range(EPOCHS):
            tr_ls = [p["curves"][mname][ep_idx]["train_loss"] for p in seed_payloads]
            va_ls = [p["curves"][mname][ep_idx]["val_loss"] for p in seed_payloads]
            tr_as = [p["curves"][mname][ep_idx]["train_acc"] for p in seed_payloads]
            va_as = [p["curves"][mname][ep_idx]["val_acc"] for p in seed_payloads]
            m_tl, s_tl = _mean_std(tr_ls)
            m_vl, s_vl = _mean_std(va_ls)
            m_ta, s_ta = _mean_std(tr_as)
            m_va, s_va = _mean_std(va_as)
            ep_list.append({
                "epoch": ep_idx + 1,
                "train_loss_mean": m_tl,
                "train_loss_std": s_tl,
                "val_loss_mean": m_vl,
                "val_loss_std": s_vl,
                "train_acc_mean": m_ta,
                "train_acc_std": s_ta,
                "val_acc_mean": m_va,
                "val_acc_std": s_va,
                "loss_gap_val_minus_train": round(m_vl - m_tl, 4),
                "acc_gap_train_minus_val": round(m_ta - m_va, 4),
            })
        agg_curves[mname] = ep_list
        last = ep_list[-1]
        best_val_ep = min(ep_list, key=lambda d: d["val_loss_mean"])
        overfit_summary[mname] = {
            "final_train_loss": last["train_loss_mean"],
            "final_train_loss_std": last["train_loss_std"],
            "final_val_loss": last["val_loss_mean"],
            "final_val_loss_std": last["val_loss_std"],
            "final_loss_gap": last["loss_gap_val_minus_train"],
            "final_train_acc": last["train_acc_mean"],
            "final_train_acc_std": last["train_acc_std"],
            "final_val_acc": last["val_acc_mean"],
            "final_val_acc_std": last["val_acc_std"],
            "final_acc_gap": last["acc_gap_train_minus_val"],
            "best_val_loss_epoch": best_val_ep["epoch"],
            "best_val_loss": best_val_ep["val_loss_mean"],
        }

    # Aggregate evaluation results & statistical tests across independent worlds
    settings_summary: dict[str, Any] = {}
    for s_idx, (s_name, n_st, b_st, _, n_worlds_per_seed, _) in enumerate(SETTING_SPECS):
        pooled_runs: dict[str, list[dict[str, Any]]] = {st: [] for st in STRATEGIES}
        per_seed_rates: dict[str, list[float]] = {st: [] for st in STRATEGIES}
        for p in seed_payloads:
            for st in STRATEGIES:
                runs = p["settings_runs"][s_name][st]
                pooled_runs[st].extend(runs)
                per_seed_rates[st].append(round(p["settings_means"][s_name][st], 4))

        # Sanity-check exact world-seed alignment across strategies
        ref_ws = [r["world_seed"] for r in pooled_runs[STRATEGIES[0]]]
        assert len(ref_ws) == len(set(ref_ws)) == n_worlds_per_seed * len(SEEDS)
        for st in STRATEGIES[1:]:
            assert [r["world_seed"] for r in pooled_runs[st]] == ref_ws

        strat_stats: dict[str, Any] = {}
        for st in STRATEGIES:
            m_seed, sd_seed = _mean_std(per_seed_rates[st])
            pooled_solved = sum(r["true_solved"] for r in pooled_runs[st])
            pooled_total = sum(r["true_total"] for r in pooled_runs[st])
            pooled_rate = round(pooled_solved / pooled_total, 6) if pooled_total else 1.0
            world_rates = [r["solve_rate"] for r in pooled_runs[st]]
            mean_world_rate, sd_world_rate = _mean_std(world_rates)
            strat_stats[st] = {
                "per_seed_rates": per_seed_rates[st],
                "seed_mean_solve_rate": m_seed,
                "seed_std_solve_rate": sd_seed,
                "pooled_solve_rate": pooled_rate,
                "world_mean_solve_rate": mean_world_rate,
                "world_std_solve_rate": sd_world_rate,
                "pooled": f"{pooled_solved}/{pooled_total}",
                "pooled_solved": pooled_solved,
                "pooled_total": pooled_total,
                "vs_random_wlt": paired_wlt(pooled_runs[st], pooled_runs["RandomOrder"])["str"],
            }

        pairwise_stats: dict[str, Any] = {}
        for p_idx, (pair_name, st_a, st_b) in enumerate(PAIRWISE_SPECS):
            runs_a = pooled_runs[st_a]
            runs_b = pooled_runs[st_b]
            diffs = [ra["solve_rate"] - rb["solve_rate"] for ra, rb in zip(runs_a, runs_b)]
            wlt = paired_wlt(runs_a, runs_b)
            boot = paired_bootstrap_ci(
                diffs, n_boot=5000, alpha=0.05, rng_seed=20260410 + s_idx * 100 + p_idx
            )
            wilc = wilcoxon_signed_rank_two_sided(diffs)
            pairwise_stats[pair_name] = {
                "a": st_a,
                "b": st_b,
                "n_worlds": len(diffs),
                "wlt": wlt["str"],
                "wins": wlt["wins"],
                "losses": wlt["losses"],
                "ties": wlt["ties"],
                "mean_diff": boot["mean_diff"],
                "bootstrap_95ci": [boot["ci_low"], boot["ci_high"]],
                "p_boot_gt0": boot["p_boot_gt0"],
                "wilcoxon_n_nonzero": wilc["n_nonzero"],
                "wilcoxon_w_plus": wilc["w_plus"],
                "wilcoxon_w_minus": wilc["w_minus"],
                "wilcoxon_z": wilc["z_stat"],
                "wilcoxon_p_two_sided": wilc["p_value"],
            }

        settings_summary[s_name] = {
            "num_states": n_st,
            "step_budget": b_st,
            "eval_worlds_per_seed": n_worlds_per_seed,
            "unique_independent_worlds": n_worlds_per_seed * len(SEEDS),
            "strategies": strat_stats,
            "pairwise_tests": pairwise_stats,
        }

    train_meta = [
        {
            "seed": p["seed"],
            "model_seed": p["model_seed"],
            "train_worlds": p["train_worlds"],
            "train_samples": p["train_samples"],
            "train_positive_rate": p["train_positive_rate"],
            "wall_time_s": p["wall_time_s"],
            "final_curves": {mname: p["curves"][mname][-1] for mname in MODEL_NAMES},
        }
        for p in seed_payloads
    ]

    total_wall_s = round(time.perf_counter() - t_start, 2)
    summary = {
        "experiment": "v41_track3_independent",
        "reality": "Reality-B",
        "foundation": "F1 (zero Nat, zero axioms)",
        "seeds": SEEDS,
        "epochs": EPOCHS,
        "train_worlds_per_seed": 24,
        "train_setting": "12st_b4",
        "val_worlds": len(VAL_SEEDS),
        "disjointness_audit": disjoint_info,
        "global_false_accepted": global_false_acc,
        "global_any_axioms": global_any_ax,
        "cli_verified_passed": cli_passed,
        "cli_verified_total": cli_total,
        "cli_all_passed": cli_passed == cli_total,
        "total_wall_time_s": total_wall_s,
        "train_meta": train_meta,
        "overfitting_diagnostics": overfit_summary,
        "learning_curves_mean_std": agg_curves,
        "settings": settings_summary,
    }
    (out_root / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Generate markdown report
    lines = [
        "# MathGenesis v4.1 (Fix 6) Track 3: High-Power Independent-World Study (`Reality-B`)",
        "",
        "- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)",
        f"- **Zero-Reuse Protocol**: 10 independent seeds (`0..9`), trained on 24 disjoint `12st_b4` worlds/seed for {EPOCHS} epochs, evaluated on **strictly disjoint unseen worlds per seed** (`500` unique `12st_b4` + `500` unique `16st_b5` + `100` unique `24st_b6` = **{disjoint_info['unique_eval_worlds']} unique unseen worlds**, zero overlap across seeds or train/val).",
        f"- **Independent Lean 4.24.0 Verification**: `false_accepted = {global_false_acc}`, `any_axioms = {global_any_ax}`, `cli_verified = {cli_passed}/{cli_total}` ({'100% PASS' if cli_passed == cli_total else 'FAIL'} via separate `lean` CLI).",
        f"- **Total Wall Time**: `{total_wall_s}s`",
        "",
        "## 1. Independent-World Lv3 Solve Rates (500 / 500 / 100 Unique Unseen Worlds)",
        "",
        "| Setting | Unique Worlds | Strategy | Pooled Solve Rate | 10-Seed Mean ± Std | Pooled Tasks | Paired vs Random |",
        "|---|---:|---|---:|---:|---:|---|",
    ]
    for s_name, _, _, _, _, _ in SETTING_SPECS:
        ss = settings_summary[s_name]
        n_u = ss["unique_independent_worlds"]
        for st in STRATEGIES:
            d = ss["strategies"][st]
            lines.append(
                f"| `{s_name}` | {n_u} | `{st}` | **{d['pooled_solve_rate']*100:.2f}%** "
                f"| {d['seed_mean_solve_rate']*100:.2f}% ± {d['seed_std_solve_rate']*100:.2f}% "
                f"| {d['pooled']} | {d['vs_random_wlt']} |"
            )

    lines.extend([
        "",
        "## 2. Paired Statistical Tests Across Independent Worlds (Bootstrap 95% CI, n_boot=5000 & Two-Sided Wilcoxon Signed-Rank)",
        "",
        "| Setting | Comparison (A - B) | N Worlds | Paired W-L-T | Mean Diff (pt) | Paired Bootstrap 95% CI (pt) | Wilcoxon z (n_nz) | Wilcoxon p (2-sided) |",
        "|---|---|---:|---|---:|---:|---:|---:|",
    ])
    for s_name, _, _, _, _, _ in SETTING_SPECS:
        pt = settings_summary[s_name]["pairwise_tests"]
        for pair_name, _, _ in PAIRWISE_SPECS:
            r = pt[pair_name]
            ci_lo, ci_hi = r["bootstrap_95ci"]
            p_str = f"{r['wilcoxon_p_two_sided']:.2e}" if r["wilcoxon_p_two_sided"] < 1e-4 else f"{r['wilcoxon_p_two_sided']:.4f}"
            lines.append(
                f"| `{s_name}` | `{pair_name}` | {r['n_worlds']} | {r['wlt']} "
                f"| {r['mean_diff']*100:+.2f}pt | [{ci_lo*100:+.2f}, {ci_hi*100:+.2f}]pt "
                f"| {r['wilcoxon_z']:+.2f} ({r['wilcoxon_n_nonzero']}) | {p_str} |"
            )

    lines.extend([
        "",
        f"## 3. 50-Epoch Learning-Curve & Overfitting Diagnostics (10-Seed Mean ± Std, Shared 8-World Val Split)",
        "",
        "| Model | Ep 50 Train Loss | Ep 50 Val Loss | Loss Gap (Val-Train) | Ep 50 Train Acc | Ep 50 Val Acc | Acc Gap (Train-Val) | Best Val Loss Ep |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for mname in MODEL_NAMES:
        ov = overfit_summary[mname]
        lines.append(
            f"| `{mname}` | {ov['final_train_loss']:.4f} ± {ov['final_train_loss_std']:.4f} "
            f"| {ov['final_val_loss']:.4f} ± {ov['final_val_loss_std']:.4f} "
            f"| {ov['final_loss_gap']:+.4f} "
            f"| {ov['final_train_acc']*100:.2f}% ± {ov['final_train_acc_std']*100:.2f}% "
            f"| {ov['final_val_acc']*100:.2f}% ± {ov['final_val_acc_std']*100:.2f}% "
            f"| {ov['final_acc_gap']*100:+.2f}pt "
            f"| ep {ov['best_val_loss_epoch']} ({ov['best_val_loss']:.4f}) |"
        )

    lines.extend([
        "",
        "### Selected Learning-Curve Checkpoints (Epochs 1, 5, 10, 20, 30, 40, 50)",
        "",
        "| Model | Epoch | Train Loss | Val Loss | Train Acc | Val Acc |",
        "|---|---:|---:|---:|---:|---:|",
    ])
    for mname in MODEL_NAMES:
        for ep in (1, 5, 10, 20, 30, 40, 50):
            c = agg_curves[mname][ep - 1]
            lines.append(
                f"| `{mname}` | {ep} | {c['train_loss_mean']:.4f} ± {c['train_loss_std']:.4f} "
                f"| {c['val_loss_mean']:.4f} ± {c['val_loss_std']:.4f} "
                f"| {c['train_acc_mean']*100:.1f}% ± {c['train_acc_std']*100:.1f}% "
                f"| {c['val_acc_mean']*100:.1f}% ± {c['val_acc_std']*100:.1f}% |"
            )

    (out_root / "report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[v4.1 Track3] ALL DONE in {total_wall_s}s. Saved to {out_root}", flush=True)


if __name__ == "__main__":
    main()
