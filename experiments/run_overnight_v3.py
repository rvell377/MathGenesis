"""MathGenesis Overnight Autonomous Suite v3 (5-8 Hour Pre-Registered Benchmark).

Implements docs/PLAN_OVERNIGHT_SUITE_v3.md with checkpointing, hard wall-time
guard (default 420 min = 7h), strict Foundation-1 / zero-axiom / Lean CLI audit:
  - Track 1: Reality-C Infinite Inductive Large Scale (6 explore + 3 unseen schemas,
             R0/R1/R2/R3 x 5 seeds, binary abstract theorems, multi-op, homomorphisms)
  - Track 2: Budgeted CEGAR Contrasting Realities Scaling (Reality-A/B/D x 8/12/16st
             x 25 worlds x C0/C1/C2, ZERO BFS oracle)
  - Track 3: C3 True Search-Guide (NO cherry-picking, identical full Lv3 task sets:
             Random vs Task_Order vs Full_Step_Guide across 12/16st x 30 worlds x 3 seeds)
             + 300-Gen Exogenous Curriculum x 5 seeds
  - Track 4: Stage 1 Large-Sample H1 Phase Diagram (200 worlds: cliff16 80w + cliff27 60w
             + oos5 60w) + B2_neural (60 train -> 60 eval worlds)
  - Track 5: Model-Theoretic Non-Reducibility Audit + Unified Reality-A/B/C/D Master Report
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from evaluator.novelty_pareto import analyze_h1_run_novelty, audit_directory_non_reducibility
from experiments.run_3h_suite import run_track3_curriculum_multiseed
from experiments.run_contrasting_realities import (
    run_c3_search_guide_benchmark,
    run_single_reality_world,
)
from experiments.run_h1_benchmark import H1Config, run_h1_suite
from experiments.run_reality_c_infinite import run_reality_c_infinite
from experiments.run_track4_b2_neural import run_track4_b2_neural


def _fmt_pct(val: float | None) -> str:
    return f"{val * 100:.1f}%" if isinstance(val, (int, float)) else "N/A"


def run_overnight_v3(
    *,
    out_dir: Path = ROOT / "runs" / "overnight_v3",
    max_wall_minutes: float = 420.0,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()
    deadline = t_start + max_wall_minutes * 60.0
    ckpt_path = out_dir / "checkpoint.json"

    if ckpt_path.exists():
        checkpoint: dict[str, Any] = json.loads(ckpt_path.read_text(encoding="utf-8"))
        checkpoint.setdefault("tracks", {})
        print(f"[Resume] Loaded checkpoint with keys: {list(checkpoint['tracks'].keys())}", flush=True)
    else:
        checkpoint = {
            "started_at_unix": time.time(),
            "max_wall_minutes": max_wall_minutes,
            "tracks": {},
            "timings_min": {},
        }
    checkpoint.setdefault("timings_min", {})

    def _save_ckpt() -> None:
        checkpoint["elapsed_minutes"] = round((time.perf_counter() - t_start) / 60.0, 2)
        ckpt_path.write_text(json.dumps(checkpoint, indent=2, ensure_ascii=False), encoding="utf-8")

    # =========================================================================
    # TRACK 1: Reality-C Infinite Inductive Large-Scale (R0 / R1 / R2 / R3 x 5)
    # =========================================================================
    t1_dir = out_dir / "track1_reality_c"
    if "track1_reality_c" not in checkpoint["tracks"] and time.perf_counter() < deadline - 600:
        t1_t0 = time.perf_counter()
        print("[Track 1] Reality-C Large-Scale Infinite Inductive (6 explore + 3 unseen schemas, R0..R3)...", flush=True)
        explore_sigs = [(0, 1), (0, 2), (0, 1, 1), (0, 1, 2), (0, 2, 2), (0, 1, 1, 1)]
        unseen_sigs = [(0, 3), (0, 1, 1, 2), (0, 2, 2, 1)]

        t1_results: dict[str, Any] = {}
        base_cfgs = {
            "R0_no_induction": dict(allow_induction=False, allow_lemma_reuse=False, allow_auto_lemmas=False, do_abstraction=False, use_var_guide=False),
            "R1_induction_only": dict(allow_induction=True, allow_lemma_reuse=False, allow_auto_lemmas=False, do_abstraction=False, use_var_guide=False),
            "R2_full_abstraction": dict(allow_induction=True, allow_lemma_reuse=True, allow_auto_lemmas=True, do_abstraction=True, use_var_guide=False),
        }
        for cond, kw in base_cfgs.items():
            print(f"  [Track 1] Running {cond}...", flush=True)
            t1_results[cond] = run_reality_c_infinite(
                schemas_sigs=explore_sigs,
                unseen_schemas_sigs=unseen_sigs,
                max_unary_per_type=4,
                max_binary_per_type=4,
                max_bundles=6,
                max_internal_theorems=4,
                out_dir=t1_dir / cond,
                verify_cli=True,
                **kw,
            )

        # R3: Neural Induction Variable Guide across 5 independent seeds
        r3_seeds = [42, 101, 202, 303, 404]
        r3_runs: list[dict[str, Any]] = []
        for ms in r3_seeds:
            if time.perf_counter() >= deadline - 600:
                break
            print(f"  [Track 1] Running R3_neural_guide (seed={ms})...", flush=True)
            r3_runs.append(
                run_reality_c_infinite(
                    schemas_sigs=explore_sigs,
                    unseen_schemas_sigs=unseen_sigs,
                    max_unary_per_type=4,
                    max_binary_per_type=4,
                    max_bundles=6,
                    max_internal_theorems=4,
                    allow_induction=True,
                    allow_lemma_reuse=True,
                    allow_auto_lemmas=True,
                    do_abstraction=True,
                    use_var_guide=True,
                    guide_seed=ms,
                    out_dir=t1_dir / f"R3_seed{ms}",
                    verify_cli=True,
                )
            )
        if r3_runs:
            t1_results["R3_neural_guide_agg"] = {
                "seeds": len(r3_runs),
                "mean_infinite_theorems": round(sum(x["num_infinite_theorems"] for x in r3_runs) / len(r3_runs), 2),
                "mean_auto_lemmas": round(sum(x["num_auto_lemmas"] for x in r3_runs) / len(r3_runs), 2),
                "mean_multi_op_theorems": round(sum(x["num_multi_op_theorems"] for x in r3_runs) / len(r3_runs), 2),
                "mean_existentials": round(sum(x["num_existential_theorems"] for x in r3_runs) / len(r3_runs), 2),
                "mean_homomorphisms": round(sum(x["num_homomorphisms"] for x in r3_runs) / len(r3_runs), 2),
                "mean_abstract_theorems": round(sum(x["num_abstract_theorems"] for x in r3_runs) / len(r3_runs), 2),
                "mean_unseen_transfers": round(sum(x["num_unseen_infinite_transfers"] for x in r3_runs) / len(r3_runs), 2),
                "mean_induction_var_attempts": round(sum(x["induction_var_attempts"] for x in r3_runs) / len(r3_runs), 2),
                "r2_induction_var_attempts": t1_results["R2_full_abstraction"]["induction_var_attempts"],
                "any_axioms": any(x["any_axioms"] for x in r3_runs),
                "all_cli_verified": all(x["cli_verified"] is True for x in r3_runs),
            }

        checkpoint["tracks"]["track1_reality_c"] = t1_results
        checkpoint["timings_min"]["track1_reality_c"] = round((time.perf_counter() - t1_t0) / 60.0, 2)
        _save_ckpt()
        print(f"[Track 1] Done in {checkpoint['timings_min']['track1_reality_c']} min.", flush=True)

    # =========================================================================
    # TRACK 2: Budgeted CEGAR Contrasting Realities Scaling (A/B/D x 8/12/16st)
    # =========================================================================
    t2_dir = out_dir / "track2_cegar_scaling"
    t2_specs = [
        ("8st_b4", 8, 4, 25),
        ("12st_b5", 12, 5, 25),
        ("16st_b6", 16, 6, 25),
    ]
    if "track2_cegar_scaling" not in checkpoint["tracks"] and time.perf_counter() < deadline - 600:
        t2_t0 = time.perf_counter()
        t2_results: dict[str, Any] = {}
        for label, n_st, budget, n_worlds in t2_specs:
            if time.perf_counter() >= deadline - 600:
                break
            print(f"[Track 2] CEGAR Scaling {label} (Reality-A/B/D x {n_worlds} worlds)...", flush=True)
            size_res: dict[str, Any] = {}
            for r_idx, reality in enumerate(("Reality-A", "Reality-B", "Reality-D")):
                base = 9000 + n_st * 100 + r_idx * 50
                seeds = list(range(base, base + n_worlds))
                cond_agg: dict[str, Any] = {}
                for cond in ("C0", "C1", "C2"):
                    runs = [
                        run_single_reality_world(
                            reality=reality,
                            condition=cond,
                            world_seed=s,
                            num_states=n_st,
                            num_actions=3,
                            out_dir=t2_dir / label / reality / cond / f"s{s}",
                            verify_cli=True,
                            invariant_mode="search",
                            step_budget=budget,
                        )
                        for s in seeds
                    ]
                    lv_means = {}
                    for lv in ("Lv1_reach", "Lv2_action_eq", "Lv3_unreach"):
                        vals = [x["levels"][lv]["true_rate"] for x in runs if x["levels"][lv]["true_rate"] is not None]
                        lv_means[lv] = round(sum(vals) / len(vals), 4) if vals else None
                    cond_agg[cond] = {
                        "worlds": len(runs),
                        "levels": lv_means,
                        "false_accepted": sum(sum(x["levels"][lv]["false_accepted"] for lv in x["levels"]) for x in runs),
                        "mean_invariants": round(sum(x["num_invariants_invented"] for x in runs) / len(runs), 2),
                        "mean_inv_reuses": round(sum(x["methods"].get("s2_inv_reuse", 0) for x in runs) / len(runs), 2),
                        "mean_inv_complements": round(sum(x["methods"].get("s2_inv_complement", 0) for x in runs) / len(runs), 2),
                        "mean_inv_composes": round(sum(x["methods"].get("s2_inv_compose", 0) for x in runs) / len(runs), 2),
                        "mean_mdl_ast": round(sum(x["mdl_ast_nodes"] for x in runs) / len(runs), 1),
                        "mean_lean_ms": round(sum(x["solve_lean_ms"] for x in runs) / len(runs), 3),
                        "any_axioms": any(x["any_axioms"] for x in runs),
                        "all_cli_verified": all(x["cli_verified"] is True for x in runs),
                    }
                size_res[reality] = cond_agg
            t2_results[label] = size_res
            checkpoint["tracks"]["track2_cegar_scaling"] = t2_results
            _save_ckpt()
        checkpoint["timings_min"]["track2_cegar_scaling"] = round((time.perf_counter() - t2_t0) / 60.0, 2)
        _save_ckpt()
        print(f"[Track 2] Done in {checkpoint['timings_min']['track2_cegar_scaling']} min.", flush=True)

    # =========================================================================
    # TRACK 3: C3 True Search-Guide (No Cherry-Picking) + 300-Gen Curriculum
    # =========================================================================
    t3_dir = out_dir / "track3_c3_search_guide"
    if "track3a_true_search_guide" not in checkpoint["tracks"] and time.perf_counter() < deadline - 600:
        t3a_t0 = time.perf_counter()
        print("[Track 3A] C3 True Search-Guide (Random vs TaskOrder vs FullStepGuide, 30 worlds x 3 seeds)...", flush=True)
        t3a_res: dict[str, Any] = {}
        guide_specs = [
            ("Reality-B", 12, 4),
            ("Reality-B", 16, 5),
            ("Reality-A", 12, 4),
            ("Reality-D", 12, 4),
        ]
        for reality, n_st, budget in guide_specs:
            if time.perf_counter() >= deadline - 600:
                break
            key = f"{reality}_{n_st}st_b{budget}"
            seed_runs = []
            for s_idx in range(3):
                tr_base = 12000 + s_idx * 100 + n_st * 10
                ev_base = 13000 + s_idx * 100 + n_st * 10
                sr = run_c3_search_guide_benchmark(
                    reality=reality,
                    train_seeds=list(range(tr_base, tr_base + 24)),
                    eval_seeds=list(range(ev_base, ev_base + 30)),
                    eval_num_states=n_st,
                    train_step_budget=3,
                    eval_step_budget=budget,
                    out_dir=t3_dir / key / f"seed{s_idx}",
                    verify_cli_sample=5,
                )
                seed_runs.append(sr)
            t3a_res[key] = {
                "seeds": len(seed_runs),
                "eval_worlds_total": sum(x["eval_worlds"] for x in seed_runs),
                "mean_random_solve": round(sum(x["random_order_solve_rate"] for x in seed_runs) / len(seed_runs), 4),
                "mean_task_order_solve": round(sum(x["neural_guide_solve_rate"] for x in seed_runs) / len(seed_runs), 4),
                "mean_full_step_solve": round(sum(x["full_step_guide_solve_rate"] for x in seed_runs) / len(seed_runs), 4),
                "total_random_composes": sum(x["random_composes"] for x in seed_runs),
                "total_task_order_composes": sum(x["neural_composes"] for x in seed_runs),
                "total_full_step_composes": sum(x["full_step_composes"] for x in seed_runs),
                "total_random_steps": sum(x["random_cegar_steps"] for x in seed_runs),
                "total_full_step_steps": sum(x["full_step_cegar_steps"] for x in seed_runs),
                "task_order_wlt": f"{sum(x['wins'] for x in seed_runs)}W-{sum(x['losses'] for x in seed_runs)}L-{sum(x['ties'] for x in seed_runs)}T",
                "full_step_wlt": f"{sum(x['full_step_wins'] for x in seed_runs)}W-{sum(x['full_step_losses'] for x in seed_runs)}L-{sum(x['full_step_ties'] for x in seed_runs)}T",
                "false_accepted": sum(x["false_accepted"] for x in seed_runs),
                "all_cli_verified": all(x["cli_verified_sample"] is True for x in seed_runs),
            }
        checkpoint["tracks"]["track3a_true_search_guide"] = t3a_res
        checkpoint["timings_min"]["track3a_true_search_guide"] = round((time.perf_counter() - t3a_t0) / 60.0, 2)
        _save_ckpt()
        print(f"[Track 3A] Done in {checkpoint['timings_min']['track3a_true_search_guide']} min.", flush=True)

    if "track3b_300gen_curriculum" not in checkpoint["tracks"] and time.perf_counter() < deadline - 600:
        t3b_t0 = time.perf_counter()
        print("[Track 3B] 300-Gen Exogenous Curriculum x 5 Seeds (eval on 8/12/16/24st)...", flush=True)
        t3b = run_track3_curriculum_multiseed(
            out_dir=out_dir / "track3b_300gen_curriculum",
            model_seeds=[42, 101, 202, 303, 404],
            gens_per_stage=100,  # 100 * 3 = 300 generations!
            eval_worlds_per_size=30,
            budget_per_world=6,
            deadline=deadline - 300,
        )
        checkpoint["tracks"]["track3b_300gen_curriculum"] = t3b["aggregate_eval"]
        checkpoint["timings_min"]["track3b_300gen_curriculum"] = round((time.perf_counter() - t3b_t0) / 60.0, 2)
        _save_ckpt()
        print(f"[Track 3B] Done in {checkpoint['timings_min']['track3b_300gen_curriculum']} min.", flush=True)

    # =========================================================================
    # TRACK 4: Stage 1 Large-Sample H1 (200 worlds) + B2_neural (60 -> 60)
    # =========================================================================
    t4_dir = out_dir / "track4_stage1_200w"
    h1_suites = [
        ("cliff16_80worlds", list(range(2000, 2080)), H1Config(max_exhaustive_cases=16, drop_unused_var_laws=True)),
        ("cliff27_60worlds", list(range(2100, 2160)), H1Config(max_exhaustive_cases=27, drop_unused_var_laws=True)),
        ("oos5_cliff25_60worlds", list(range(2200, 2260)), H1Config(out_of_size_card=5, max_exhaustive_cases=25, drop_unused_var_laws=True)),
    ]
    t4_h1_res: dict[str, Any] = checkpoint["tracks"].get("track4a_h1_200w", {})
    t4a_t0 = time.perf_counter()
    for sname, s_seeds, s_cfg in h1_suites:
        if sname in t4_h1_res:
            continue
        if time.perf_counter() >= deadline - 600:
            print(f"[Track 4A] Skipping {sname} due to wall-time guard.", flush=True)
            break
        print(f"[Track 4A] Running {sname} ({len(s_seeds)} worlds)...", flush=True)
        res = run_h1_suite(
            seeds=s_seeds,
            cfg=s_cfg,
            out_dir=t4_dir / sname,
            verify_cli=True,
        )
        t4_h1_res[sname] = res["aggregate"]
        checkpoint["tracks"]["track4a_h1_200w"] = t4_h1_res
        _save_ckpt()
    if "track4a_h1_200w" not in checkpoint["timings_min"]:
        checkpoint["timings_min"]["track4a_h1_200w"] = round((time.perf_counter() - t4a_t0) / 60.0, 2)
        _save_ckpt()

    if "track4b_b2_neural_60x60" not in checkpoint["tracks"] and time.perf_counter() < deadline - 300:
        t4b_t0 = time.perf_counter()
        print("[Track 4B] B2_neural Exogenous Theory-Fit Filter (60 train -> 60 eval worlds)...", flush=True)
        t4b = run_track4_b2_neural(
            train_seeds=list(range(15000, 15060)),
            eval_seeds=list(range(15100, 15160)),
            out_dir=out_dir / "track4b_b2_neural_60x60",
            cfg=H1Config(max_exhaustive_cases=16, drop_unused_var_laws=True),
            fit_threshold=0.35,
            verify_cli_on_eval=True,
        )
        checkpoint["tracks"]["track4b_b2_neural_60x60"] = t4b
        checkpoint["timings_min"]["track4b_b2_neural_60x60"] = round((time.perf_counter() - t4b_t0) / 60.0, 2)
        _save_ckpt()
        print(f"[Track 4B] Done in {checkpoint['timings_min']['track4b_b2_neural_60x60']} min.", flush=True)

    # =========================================================================
    # TRACK 5: Non-Reducibility Audit + Unified Reality-A/B/C/D Master Report
    # =========================================================================
    t5_t0 = time.perf_counter()
    print("[Track 5] Model-Theoretic Non-Reducibility Audit & Unified Master Report...", flush=True)
    t5_res: dict[str, Any] = {}
    if (t1_dir / "R2_full_abstraction").exists():
        t5_res["reality_c_non_reducibility"] = audit_directory_non_reducibility(t1_dir / "R2_full_abstraction")
    if (t4_dir / "cliff16_80worlds").exists():
        t5_res["h1_cliff16_pareto"] = analyze_h1_run_novelty(t4_dir / "cliff16_80worlds")
        t5_res["h1_cliff16_non_reducibility"] = audit_directory_non_reducibility(t4_dir / "cliff16_80worlds")
    checkpoint["tracks"]["track5_non_reducibility_audit"] = t5_res
    checkpoint["timings_min"]["track5_non_reducibility_audit"] = round((time.perf_counter() - t5_t0) / 60.0, 2)
    _save_ckpt()

    total_min = round((time.perf_counter() - t_start) / 60.0, 2)
    checkpoint["total_wall_minutes"] = total_min
    _save_ckpt()

    # Build Unified Master Report
    lines = [
        "# MathGenesis Overnight Autonomous Suite v3 — Master Report",
        "",
        f"- **Total Wall Time**: `{total_min}` minutes (`{total_min / 60.0:.2f}` hours) | **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO pretrained weights)",
        f"- **Track Timings (min)**: `{checkpoint['timings_min']}`",
        "",
    ]

    # Section 1: Track 1 Reality-C
    t1 = checkpoint["tracks"].get("track1_reality_c", {})
    if t1:
        lines.extend([
            "## Track 1: Reality-C Infinite Inductive Large-Scale (6 Explore + 3 Unseen Infinite Schemas)",
            "",
            "| Condition | Proposals | Infinite Thms | Auto Lemmas | Multi-Op | Existentials | Homomorphisms | Bundles | Abstract Thms | Unseen Inst | Unseen Transfers | Ind Var Attempts | CLI |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        ])
        for cond in ("R0_no_induction", "R1_induction_only", "R2_full_abstraction"):
            if cond in t1:
                r = t1[cond]
                lines.append(
                    f"| `{cond}` | {r['num_proposals']} | **{r['num_infinite_theorems']}** | {r['num_auto_lemmas']} | "
                    f"{r['num_multi_op_theorems']} | {r['num_existential_theorems']} | {r['num_homomorphisms']} | "
                    f"{r['num_cross_type_bundles']} | {r['num_abstract_theorems']} | {r['num_unseen_infinite_instances']} | "
                    f"**{r['num_unseen_infinite_transfers']}** | {r['induction_var_attempts']} | {'PASS' if r['cli_verified'] else 'FAIL'} |"
                )
        if "R3_neural_guide_agg" in t1:
            r3 = t1["R3_neural_guide_agg"]
            lines.append(
                f"| `R3_neural_guide ({r3['seeds']}s)` | - | **{r3['mean_infinite_theorems']}** | {r3['mean_auto_lemmas']} | "
                f"{r3['mean_multi_op_theorems']} | {r3['mean_existentials']} | {r3['mean_homomorphisms']} | "
                f"- | {r3['mean_abstract_theorems']} | - | **{r3['mean_unseen_transfers']}** | "
                f"**{r3['mean_induction_var_attempts']}** (vs R2: {r3['r2_induction_var_attempts']}) | {'PASS' if r3['all_cli_verified'] else 'FAIL'} |"
            )
        lines.append("")

    # Section 2: Track 2 CEGAR Scaling
    t2 = checkpoint["tracks"].get("track2_cegar_scaling", {})
    if t2:
        lines.extend([
            "## Track 2: Budgeted CEGAR Contrasting Realities Scaling (ZERO BFS Oracle, 25 Worlds Each)",
            "",
            "| Size/Budget | Reality | Cond | Lv2 ActionEq% | Lv3 ∞-Unreach% | Mean Invs | Reuses | Complements | Composes | MDL AST | Lean ms | False Acc | CLI |",
            "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        ])
        for label, sres in t2.items():
            for reality, rres in sres.items():
                for cond in ("C0", "C1", "C2"):
                    a = rres[cond]
                    lines.append(
                        f"| `{label}` | `{reality}` | `{cond}` | {_fmt_pct(a['levels']['Lv2_action_eq'])} | "
                        f"**{_fmt_pct(a['levels']['Lv3_unreach'])}** | {a['mean_invariants']:.2f} | "
                        f"{a['mean_inv_reuses']:.2f} | {a['mean_inv_complements']:.2f} | {a['mean_inv_composes']:.2f} | "
                        f"{a['mean_mdl_ast']:.0f} | {a['mean_lean_ms']:.2f} | {a['false_accepted']} | "
                        f"{'PASS' if a['all_cli_verified'] else 'FAIL'} |"
                    )
        lines.append("")

    # Section 3: Track 3 C3 True Search-Guide + 300-Gen Curriculum
    t3a = checkpoint["tracks"].get("track3a_true_search_guide", {})
    if t3a:
        lines.extend([
            "## Track 3A: C3 True Search-Guide (Identical Full Lv3 Task Sets, NO Cherry-Picking, 30 Worlds x 3 Seeds)",
            "",
            "| Suite | Random Solve% | TaskOrder Guide% | FullStep Guide% | Composes (Rnd/Task/Full) | CEGAR Steps (Rnd/Full) | TaskOrder W-L-T | FullStep W-L-T | False Acc | CLI |",
            "|---|---:|---:|---:|---|---|---|---|---:|---|",
        ])
        for k, v in t3a.items():
            lines.append(
                f"| `{k}` | {_fmt_pct(v['mean_random_solve'])} | **{_fmt_pct(v['mean_task_order_solve'])}** | "
                f"**{_fmt_pct(v['mean_full_step_solve'])}** | "
                f"{v['total_random_composes']}/{v['total_task_order_composes']}/{v['total_full_step_composes']} | "
                f"{v['total_random_steps']}/{v['total_full_step_steps']} | {v['task_order_wlt']} | "
                f"{v['full_step_wlt']} | {v['false_accepted']} | {'PASS' if v['all_cli_verified'] else 'FAIL'} |"
            )
        lines.append("")

    t3b = checkpoint["tracks"].get("track3b_300gen_curriculum", {})
    if t3b:
        lines.extend([
            "## Track 3B: 300-Gen Exogenous Curriculum x 5 Seeds (Zero Intrinsic Rewards)",
            "",
            "| Eval Split | N0 Random (mean ± std) | N1 Neural (mean ± std) | Paired W-L-T | CLI |",
            "|---|---|---|---|---|",
        ])
        for sp, r in t3b.items():
            lines.append(
                f"| `{sp}` ({r.get('num_states', '?')}st) | {r['N0_mean']*100:.1f}% ± {r['N0_std']*100:.1f}% | "
                f"**{r['N1_mean']*100:.1f}% ± {r['N1_std']*100:.1f}%** | "
                f"{r['total_wins']}W-{r['total_losses']}L-{r['total_ties']}T | {'PASS' if r['all_cli_ok'] else 'FAIL'} |"
            )
        lines.append("")

    # Section 4: Track 4 Stage 1 200-World + B2_neural
    t4a = checkpoint["tracks"].get("track4a_h1_200w", {})
    if t4a:
        lines.extend([
            "## Track 4A: Stage 1 Large-Sample H1 Phase Diagram (Up to 200 Worlds)",
            "",
            "| Suite | Cond | All Solve% | Unseen Props% | Unseen Ops% | OOS% | False Acc | Total(s) | Lib AST | CLI |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|---|",
        ])
        for sname, agg in t4a.items():
            for cond in ("B0", "B1", "B2"):
                a = agg[cond]
                lines.append(
                    f"| `{sname}` | `{cond}` | {_fmt_pct(a['mean_true_solve_rate_all'])} | "
                    f"{_fmt_pct(a['mean_true_solve_rate_unseen_props'])} | {_fmt_pct(a['mean_true_solve_rate_unseen_ops'])} | "
                    f"{_fmt_pct(a['mean_true_solve_rate_out_of_size'])} | {a['total_false_accepted']} | "
                    f"{a['mean_total_sec']:.2f} | {a['mean_library_ast_nodes']:.0f} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
                )
        lines.append("")

    t4b = checkpoint["tracks"].get("track4b_b2_neural_60x60", {})
    if t4b and "B2_all" in t4b:
        lines.extend([
            "## Track 4B: B2_neural Exogenous Theory-Fit Filter (60 Train -> 60 Unseen Eval Worlds)",
            "",
            "| Mode | All Solve% | Unseen Ops% | False Acc | Mean Util(s) | Lean Calls | Lean ms | Skipped | CLI |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---|",
        ])
        for mode in ("B2_all", "B2_neural"):
            a = t4b[mode]
            lines.append(
                f"| `{mode}` | {_fmt_pct(a['mean_all_solve_rate'])} | {_fmt_pct(a['mean_unseen_ops_solve_rate'])} | "
                f"{a['total_false_accepted']} | {a['mean_util_sec']:.3f} | {a['mean_util_lean_calls']:.1f} | "
                f"{a['mean_util_lean_ms']:.2f} | {a['mean_skipped_by_neural']:.2f} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
            )
        lines.append("")

    # Section 5: Track 5 Non-Reducibility Audit
    t5 = checkpoint["tracks"].get("track5_non_reducibility_audit", {})
    if t5:
        lines.extend([
            "## Track 5: Model-Theoretic Non-Reducibility Audit (Offline Only)",
            "",
        ])
        if "reality_c_non_reducibility" in t5:
            rc = t5["reality_c_non_reducibility"]
            lines.append(
                f"- **Reality-C (Infinite Inductive)**: Total Theories=`{rc['total_theories']}`, "
                f"Reducible to Standard Variety=`{rc['reducible_to_standard_count']}`, "
                f"Genuinely Non-Reducible=`{rc['genuinely_non_reducible_count']}` (`{rc['non_reducible_ratio']*100:.1f}%`)"
            )
        if "h1_cliff16_non_reducibility" in t5:
            h1nr = t5["h1_cliff16_non_reducibility"]
            lines.append(
                f"- **Stage 1 H1 (`cliff16_80worlds`)**: Total Theories=`{h1nr['total_theories']}`, "
                f"Reducible to Standard Variety=`{h1nr['reducible_to_standard_count']}`, "
                f"Genuinely Non-Reducible=`{h1nr['genuinely_non_reducible_count']}` (`{h1nr['non_reducible_ratio']*100:.1f}%`)"
            )
        lines.append("")

    report_text = "\n".join(lines)
    (out_dir / "OVERNIGHT_MASTER_REPORT.md").write_text(report_text, encoding="utf-8")
    (out_dir / "overnight_summary.json").write_text(json.dumps(checkpoint, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\n[DONE] Overnight Suite v3 completed in {total_min} min -> {out_dir / 'OVERNIGHT_MASTER_REPORT.md'}", flush=True)
    return checkpoint


def main() -> None:
    parser = argparse.ArgumentParser(description="Run MathGenesis Overnight Autonomous Suite v3.")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "overnight_v3")
    parser.add_argument("--max-wall-minutes", type=float, default=420.0)
    args = parser.parse_args()
    run_overnight_v3(out_dir=args.out_dir, max_wall_minutes=args.max_wall_minutes)


if __name__ == "__main__":
    main()
