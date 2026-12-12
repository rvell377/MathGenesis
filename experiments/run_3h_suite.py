"""3-Hour Autonomous Experimental Suite Orchestrator (Tracks 1-5).

Implements docs/PLAN_3HOUR_AUTONOMOUS_SUITE.md with:
  - Pre-registered disjoint seeds across all tracks
  - Per-track checkpoint persistence (checkpoint.json)
  - Soft wall-clock guard (--max-wall-minutes 175) so MASTER_REPORT.md is always produced
  - Zero axioms, zero false acceptances, independent Lean CLI verification
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import torch

from evaluator.novelty_pareto import analyze_h1_run_novelty
from experiments.run_h1_benchmark import H1Config, run_h1_suite
from experiments.run_stage2_grounded import run_stage2_suite
from experiments.run_stage3_exogenous_neural import _run_world_budgeted
from experiments.run_track4_b2_neural import run_track4_b2_neural
from models.exogenous_neural import ExogenousProofPolicyNet, train_exogenous_policy


def _mean_std(vals: list[float]) -> tuple[float, float]:
    if not vals:
        return 0.0, 0.0
    m = sum(vals) / len(vals)
    v = sum((x - m) ** 2 for x in vals) / max(1, len(vals))
    return round(m, 4), round(math.sqrt(v), 4)


def run_track3_curriculum_multiseed(
    *,
    out_dir: Path,
    model_seeds: list[int],
    gens_per_stage: int = 50,  # 50 * 3 = 150 generations!
    eval_worlds_per_size: int = 30,
    budget_per_world: int = 6,
    deadline: float,
) -> dict[str, Any]:
    """150-gen curriculum (8->12->16 states) x multiple seeds -> frozen eval on 8/12/16/24 states."""
    out_dir.mkdir(parents=True, exist_ok=True)
    # Pre-registered training seeds: 3000..3149
    train_schedule: list[tuple[int, int]] = []
    cur_seed = 3000
    for st in (8, 12, 16):
        for _ in range(gens_per_stage):
            train_schedule.append((cur_seed, st))
            cur_seed += 1

    eval_splits_spec = [
        ("unseen_8st", 8, list(range(4000, 4000 + eval_worlds_per_size))),
        ("unseen_12st", 12, list(range(4030, 4030 + eval_worlds_per_size))),
        ("unseen_16st", 16, list(range(4060, 4060 + eval_worlds_per_size))),
        ("oos_24st", 24, list(range(4090, 4090 + eval_worlds_per_size))),
    ]

    seed_reports: list[dict[str, Any]] = []
    for m_seed in model_seeds:
        if time.perf_counter() >= deadline:
            break
        torch.manual_seed(m_seed)
        model = ExogenousProofPolicyNet()
        replay_x: list[list[float]] = []
        replay_y: list[float] = []
        stage_hits: dict[int, list[float]] = {8: [], 12: [], 16: []}
        final_loss = 0.0

        total_gens = len(train_schedule)
        for gen, (wseed, n_st) in enumerate(train_schedule):
            eps = 0.35 - 0.30 * (gen / max(1, total_gens - 1))
            w_res = _run_world_budgeted(
                world_seed=wseed,
                num_states=n_st,
                num_actions=2,
                max_candidates=24,
                budget=budget_per_world,
                mode="N1_neural" if gen > 0 else "N0_random",
                model=model if gen > 0 else None,
                epsilon=eps,
                out_dir=out_dir / f"mseed{m_seed}" / "train" / f"g{gen:03d}",
                verify_cli=False,
            )
            replay_x.extend(w_res["features"])
            replay_y.extend(w_res["labels"])
            stage_hits[n_st].append(w_res["hit_rate"])
            # Train every generation (bounded sliding window of latest 600 exogenous samples)
            t_stats = train_exogenous_policy(
                model, replay_x[-600:], replay_y[-600:],
                epochs=10, batch_size=24, lr=3e-3, seed=m_seed + gen * 17,
            )
            final_loss = t_stats["final_loss"]

        # Frozen evaluation across 8 / 12 / 16 / 24 states (verify CLI on first 5 worlds per split to stay fast)
        eval_out: dict[str, Any] = {}
        for sp_name, n_st, seeds in eval_splits_spec:
            n0_rates, n1_rates = [], []
            wins = losses = 0
            cli_ok_all = True
            any_ax = False
            for idx_w, wseed in enumerate(seeds):
                do_cli = (idx_w < 5)
                r0 = _run_world_budgeted(
                    world_seed=wseed, num_states=n_st, num_actions=2, max_candidates=24,
                    budget=budget_per_world, mode="N0_random", model=None, epsilon=0.0,
                    out_dir=out_dir / f"mseed{m_seed}" / "eval" / sp_name / f"s{wseed}" / "N0",
                    verify_cli=do_cli,
                )
                r1 = _run_world_budgeted(
                    world_seed=wseed, num_states=n_st, num_actions=2, max_candidates=24,
                    budget=budget_per_world, mode="N1_neural", model=model, epsilon=0.0,
                    out_dir=out_dir / f"mseed{m_seed}" / "eval" / sp_name / f"s{wseed}" / "N1",
                    verify_cli=do_cli,
                )
                n0_rates.append(r0["hit_rate"])
                n1_rates.append(r1["hit_rate"])
                if r1["proved"] > r0["proved"]:
                    wins += 1
                elif r1["proved"] < r0["proved"]:
                    losses += 1
                if r0["any_axioms"] or r1["any_axioms"]:
                    any_ax = True
                if do_cli and (r0["cli_verified"] is not True or r1["cli_verified"] is not True):
                    cli_ok_all = False
            eval_out[sp_name] = {
                "num_states": n_st,
                "worlds": len(seeds),
                "N0_hit_rate": round(sum(n0_rates) / len(n0_rates), 4),
                "N1_hit_rate": round(sum(n1_rates) / len(n1_rates), 4),
                "wins": wins,
                "losses": losses,
                "ties": len(seeds) - wins - losses,
                "any_axioms": any_ax,
                "cli_verified_sample": cli_ok_all,
            }

        seed_reports.append(
            {
                "model_seed": m_seed,
                "total_generations": total_gens,
                "total_exogenous_samples": len(replay_y),
                "final_loss": final_loss,
                "train_stage_mean_hit": {
                    str(st): round(sum(hs) / max(1, len(hs)), 4) for st, hs in stage_hits.items()
                },
                "eval": eval_out,
            }
        )
        (out_dir / f"mseed{m_seed}_report.json").write_text(json.dumps(seed_reports[-1], indent=2), encoding="utf-8")

    # Aggregate across model seeds (mean +/- std)
    agg_eval: dict[str, Any] = {}
    for sp_name, n_st, _ in eval_splits_spec:
        n0s = [sr["eval"][sp_name]["N0_hit_rate"] for sr in seed_reports]
        n1s = [sr["eval"][sp_name]["N1_hit_rate"] for sr in seed_reports]
        m0, s0 = _mean_std(n0s)
        m1, s1 = _mean_std(n1s)
        agg_eval[sp_name] = {
            "num_states": n_st,
            "seeds_completed": len(seed_reports),
            "N0_mean": m0,
            "N0_std": s0,
            "N1_mean": m1,
            "N1_std": s1,
            "total_wins": sum(sr["eval"][sp_name]["wins"] for sr in seed_reports),
            "total_losses": sum(sr["eval"][sp_name]["losses"] for sr in seed_reports),
            "total_ties": sum(sr["eval"][sp_name]["ties"] for sr in seed_reports),
            "all_cli_ok": all(sr["eval"][sp_name]["cli_verified_sample"] for sr in seed_reports),
        }

    res = {
        "generations_per_seed": gens_per_stage * 3,
        "model_seeds_completed": [sr["model_seed"] for sr in seed_reports],
        "aggregate_eval": agg_eval,
        "seed_reports": seed_reports,
    }
    (out_dir / "track3_summary.json").write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description="Run 3-hour autonomous experimental suite (Tracks 1-5).")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "suite_3h_v1")
    parser.add_argument("--max-wall-minutes", type=float, default=175.0)
    args = parser.parse_args()

    out_dir = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()
    deadline = t_start + args.max_wall_minutes * 60.0
    ckpt_path = out_dir / "checkpoint.json"
    if ckpt_path.exists():
        checkpoint: dict[str, Any] = json.loads(ckpt_path.read_text(encoding="utf-8"))
        checkpoint.setdefault("tracks", {})
        print(f"[Resume] Loaded existing checkpoint with completed tracks: {list(checkpoint['tracks'].keys())}", flush=True)
    else:
        checkpoint = {"started_at_unix": time.time(), "max_wall_minutes": args.max_wall_minutes, "tracks": {}}

    def _save_ckpt() -> None:
        checkpoint["elapsed_minutes"] = round((time.perf_counter() - t_start) / 60.0, 2)
        ckpt_path.write_text(json.dumps(checkpoint, indent=2, ensure_ascii=False), encoding="utf-8")

    # ---------------- TRACK 1: Stage 1 Large-Sample H1 Phase Diagram ----------------
    t1_dir = out_dir / "track1_h1"
    t1_res: dict[str, Any] = {}
    if "track1a_cliff16_40w" in checkpoint["tracks"]:
        t1_res["cliff16_40worlds"] = checkpoint["tracks"]["track1a_cliff16_40w"]
        print("[Track 1A] Skipped (already in checkpoint).", flush=True)
    elif time.perf_counter() < deadline:
        print("[Track 1A] 40-world H1 (cliff=16, drop_unused_var_laws=True)...", flush=True)
        t1a = run_h1_suite(
            seeds=list(range(1000, 1040)),
            cfg=H1Config(max_exhaustive_cases=16, drop_unused_var_laws=True),
            out_dir=t1_dir / "cliff16_40worlds",
            verify_cli=True,
        )
        t1_res["cliff16_40worlds"] = t1a["aggregate"]
        checkpoint["tracks"]["track1a_cliff16_40w"] = t1a["aggregate"]
        _save_ckpt()

    if "track1b_cliff27_40w" in checkpoint["tracks"]:
        t1_res["cliff27_40worlds"] = checkpoint["tracks"]["track1b_cliff27_40w"]
        print("[Track 1B] Skipped (already in checkpoint).", flush=True)
    elif time.perf_counter() < deadline - 900:
        print("[Track 1B] 40-world H1 (cliff=27, drop_unused_var_laws=True)...", flush=True)
        t1b = run_h1_suite(
            seeds=list(range(1000, 1040)),
            cfg=H1Config(max_exhaustive_cases=27, drop_unused_var_laws=True),
            out_dir=t1_dir / "cliff27_40worlds",
            verify_cli=True,
        )
        t1_res["cliff27_40worlds"] = t1b["aggregate"]
        checkpoint["tracks"]["track1b_cliff27_40w"] = t1b["aggregate"]
        _save_ckpt()

    if "track1c_oos5_20w" in checkpoint["tracks"]:
        t1_res["oos5_cliff25_20worlds"] = checkpoint["tracks"]["track1c_oos5_20w"]
        print("[Track 1C] Skipped (already in checkpoint).", flush=True)
    elif time.perf_counter() < deadline - 900:
        print("[Track 1C] 20-world H1 Out-of-Size n=5 (cliff=25, drop_unused_var_laws=True)...", flush=True)
        t1c = run_h1_suite(
            seeds=list(range(1100, 1120)),
            cfg=H1Config(out_of_size_card=5, max_exhaustive_cases=25, drop_unused_var_laws=True),
            out_dir=t1_dir / "oos5_cliff25_20worlds",
            verify_cli=True,
        )
        t1_res["oos5_cliff25_20worlds"] = t1c["aggregate"]
        checkpoint["tracks"]["track1c_oos5_20w"] = t1c["aggregate"]
        _save_ckpt()

    # ---------------- TRACK 2: Stage 2 Multi-Family Grounded Worlds Scaling ----------------
    t2_res: dict[str, Any] = {}
    if time.perf_counter() < deadline - 600:
        print("[Track 2] Stage 2 Multi-Family Scaling (5 sizes x 3 families x 20 worlds = 300 worlds)...", flush=True)
        base_seed = 2000
        for fam in ("uniform", "local_ring", "irreversible_sink"):
            for n_st, n_act in ((8, 2), (12, 2), (16, 3), (24, 3), (32, 3)):
                if time.perf_counter() >= deadline - 600:
                    break
                seeds = list(range(base_seed, base_seed + 20))
                base_seed += 20
                key_name = f"{fam}_{n_st}st_{n_act}act"
                print(f"  [Track 2] {key_name}...", flush=True)
                s2 = run_stage2_suite(
                    seeds=seeds,
                    num_states=n_st,
                    num_actions=n_act,
                    family=fam,
                    out_dir=out_dir / "track2_stage2" / key_name,
                    verify_cli=True,
                )
                t2_res[key_name] = s2["aggregate"]
        checkpoint["tracks"]["track2_stage2_scaling"] = t2_res
        _save_ckpt()

    # ---------------- TRACK 3: Stage 3 150-Gen Curriculum x 5 Seeds ----------------
    t3_res: dict[str, Any] = {}
    if time.perf_counter() < deadline - 600:
        print("[Track 3] Stage 3 150-Gen Curriculum x 5 Seeds (eval on 8/12/16/24 states x 30 worlds)...", flush=True)
        t3_res = run_track3_curriculum_multiseed(
            out_dir=out_dir / "track3_stage3_150gen",
            model_seeds=[42, 101, 202, 303, 404],
            gens_per_stage=50,
            eval_worlds_per_size=30,
            budget_per_world=6,
            deadline=deadline - 300,
        )
        checkpoint["tracks"]["track3_stage3_150gen"] = t3_res["aggregate_eval"]
        _save_ckpt()

    # ---------------- TRACK 4: Stage 1 x Stage 3 (B2_neural Theory-Fit Filter) ----------------
    t4_res: dict[str, Any] = {}
    if time.perf_counter() < deadline - 300:
        print("[Track 4] Stage 1 x Stage 3 B2_neural (30 train -> 30 eval worlds)...", flush=True)
        t4_res = run_track4_b2_neural(
            train_seeds=list(range(5000, 5030)),
            eval_seeds=list(range(5100, 5130)),
            out_dir=out_dir / "track4_b2_neural",
            cfg=H1Config(max_exhaustive_cases=16, drop_unused_var_laws=True),
            fit_threshold=0.35,
            verify_cli_on_eval=True,
        )
        checkpoint["tracks"]["track4_b2_neural"] = t4_res
        _save_ckpt()

    # ---------------- TRACK 5: Stage 4 Offline Utility x Novelty Pareto Audit & Master Report ----------------
    print("[Track 5] Offline Utility x Novelty Audit & Master Report...", flush=True)
    t5_res: dict[str, Any] = {}
    t1a_dir = t1_dir / "cliff16_40worlds"
    if t1a_dir.exists():
        pareto = analyze_h1_run_novelty(t1a_dir)
        t5_res["cliff16_40worlds"] = {
            "total_theories": pareto["total_theories"],
            "theories_with_nonstandard_laws": pareto["theories_with_nonstandard_laws"],
            "useful_and_nonstandard_count": pareto["useful_and_nonstandard_count"],
        }
    checkpoint["tracks"]["track5_pareto"] = t5_res
    elapsed_min = round((time.perf_counter() - t_start) / 60.0, 2)
    checkpoint["elapsed_minutes"] = elapsed_min
    checkpoint["status"] = "completed"
    _save_ckpt()

    # Build MASTER_REPORT.md
    lines = [
        "# MathGenesis 3-Hour Autonomous Experimental Suite — Master Report",
        "",
        f"- **Total Wall Time**: `{elapsed_min}` minutes | **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)",
        "",
        "## Track 1: Stage 1 Large-Sample H1 Phase Diagram (`B0` vs `B1` vs `B2`, unused-var laws dropped)",
        "",
        "| Suite | Condition | All Solve% | Unseen Props% | Unseen Ops% | OOS% | False Acc | Form(s) | Util(s) | Total(s) | Lib AST | CLI |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    fmt = lambda x: f"{x*100:.1f}%" if isinstance(x, (int, float)) else "N/A"
    for sname, agg in t1_res.items():
        for c in ("B0", "B1", "B2"):
            a = agg[c]
            lines.append(
                f"| `{sname}` | `{c}` | {fmt(a['mean_true_solve_rate_all'])} | {fmt(a['mean_true_solve_rate_unseen_props'])} "
                f"| {fmt(a['mean_true_solve_rate_unseen_ops'])} | {fmt(a['mean_true_solve_rate_out_of_size'])} "
                f"| {a['total_false_accepted']} | {a['mean_formation_sec']:.2f} | {a['mean_utilization_sec']:.2f} "
                f"| {a['mean_total_sec']:.2f} | {a['mean_library_ast_nodes']:.0f} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
            )

    lines.extend([
        "",
        "## Track 2: Stage 2 Multi-Family Grounded Worlds Scaling (`G0` vs `G1` vs `G2`, 20 worlds each)",
        "",
        "| Family & Size | G0 Unreach% | G1 Unreach% | G2 Unreach% | G1->G2 MDL Change | G1->G2 Lean ms Change | G1->G2 Inv Change | CLI |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ])
    for kname, agg in t2_res.items():
        g0, g1, g2 = agg["G0"], agg["G1"], agg["G2"]
        mdl_d = (g2["mean_library_ast_nodes"] - g1["mean_library_ast_nodes"]) / max(1.0, g1["mean_library_ast_nodes"]) * 100.0
        ms_d = (g2["mean_solve_lean_ms"] - g1["mean_solve_lean_ms"]) / max(1e-6, g1["mean_solve_lean_ms"]) * 100.0
        inv_d = (g2["mean_invariants_invented"] - g1["mean_invariants_invented"]) / max(1e-6, g1["mean_invariants_invented"]) * 100.0
        ok = g0["all_cli_verified"] and g1["all_cli_verified"] and g2["all_cli_verified"]
        lines.append(
            f"| `{kname}` | {fmt(g0['mean_unreach_solve_rate'])} | {fmt(g1['mean_unreach_solve_rate'])} "
            f"| {fmt(g2['mean_unreach_solve_rate'])} | {mdl_d:+.1f}% | {ms_d:+.1f}% | {inv_d:+.1f}% | {'PASS' if ok else 'FAIL'} |"
        )

    if t3_res:
        lines.extend([
            "",
            f"## Track 3: Stage 3 150-Gen Curriculum x {len(t3_res['model_seeds_completed'])} Seeds (Exogenous Lean Signal ONLY)",
            "",
            "| Eval Split | N0 Random (mean ± std) | N1 Neural (mean ± std) | Paired W-L-T (across seeds) | CLI Sample |",
            "|---|---|---|---|---|",
        ])
        for sp_name, a in t3_res["aggregate_eval"].items():
            lines.append(
                f"| `{sp_name}` ({a['num_states']}st) | {a['N0_mean']*100:.1f}% ± {a['N0_std']*100:.1f}% "
                f"| **{a['N1_mean']*100:.1f}% ± {a['N1_std']*100:.1f}%** "
                f"| {a['total_wins']}W-{a['total_losses']}L-{a['total_ties']}T | {'PASS' if a['all_cli_ok'] else 'FAIL'} |"
            )

    if t4_res:
        lines.extend([
            "",
            "## Track 4: Stage 1 x Stage 3 (`B2_all` vs `B2_neural` Exogenous Theory-Fit Filter, 30 unseen worlds)",
            "",
            "| Mode | All Solve% | Unseen Ops% | False Acc | Mean Util(s) | Mean Lean Calls | Mean Lean ms | Mean Skipped | CLI |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---|",
        ])
        for m in ("B2_all", "B2_neural"):
            a = t4_res[m]
            lines.append(
                f"| `{m}` | {fmt(a['mean_all_solve_rate'])} | {fmt(a['mean_unseen_ops_solve_rate'])} "
                f"| {a['total_false_accepted']} | {a['mean_util_sec']:.3f} | {a['mean_util_lean_calls']:.1f} "
                f"| {a['mean_util_lean_ms']:.2f} | {a['mean_skipped_by_neural']:.2f} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
            )

    if t5_res:
        lines.extend(["", "## Track 5: Stage 4 Offline Utility x Novelty Audit (Unused-Var Laws Filtered)", ""])
        for k, v in t5_res.items():
            lines.append(
                f"- `{k}`: Total Theories = `{v['total_theories']}`, Non-Standard = `{v['theories_with_nonstandard_laws']}`, Useful & Non-Standard = `{v['useful_and_nonstandard_count']}`"
            )

    (out_dir / "MASTER_REPORT.md").write_text("\n".join(lines), encoding="utf-8")
    (out_dir / "master_summary.json").write_text(json.dumps(checkpoint, indent=2, ensure_ascii=False), encoding="utf-8")
    print((out_dir / "MASTER_REPORT.md").read_text(encoding="utf-8"), flush=True)


if __name__ == "__main__":
    main()
