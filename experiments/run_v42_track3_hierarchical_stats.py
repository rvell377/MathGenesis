"""MathGenesis v4.2: Two-Level Hierarchical Bootstrap + Holm-Bonferroni
Re-Analysis of v4.1 Track 3 Independent 1,100-World Data.

Addresses statistical rigor for clustered multi-seed evaluations:
  - Data source: `runs/v41_track3_independent/checkpoint_seed_{0..9}.json`
    (cross-verified against `docs/snapshots/v4_1_2026-12-14/v41_track3_independent_summary.json`),
    covering 10 independent training seeds x (50 + 50 + 10 = 110) independent
    evaluation worlds = 1,100 unique worlds across 3 settings (`12st_b4`,
    `16st_b5`, `24st_b6`) and 5 strategies (`RandomOrder`, `StaticHeuristicOrder`,
    `LinearOrderGuide`, `MLP_TaskOrderGuide`, `MPNN_OrderGuide`).
  - Two-Level Hierarchical Bootstrap (10,000 iterations):
      Level 1: resample the S=10 model seeds with replacement.
      Level 2: within each sampled seed s, resample the W_s paired world
               differences (A - B) with replacement.
      Produces cluster-robust 95% CIs and two-sided hierarchical bootstrap
      p-values accounting for both seed-to-seed and world-to-world variance.
  - Holm-Bonferroni Family-Wise Error Rate (FWER) adjustment across all 10
    pairwise comparisons within each setting (and pooled across all 1,100 worlds).
  - Non-significance is NEVER called a "tie" or equivalence; it is strictly
    reported as "not statistically significant (inconclusive at alpha=0.05)".

Outputs in `--out-dir`:
  - `track3_hierarchical_summary.json`
  - `track3_hierarchical_report.md`
"""
from __future__ import annotations

import argparse
import json
import random
from itertools import combinations
from pathlib import Path
from typing import Any

STRATEGIES: tuple[str, ...] = (
    "MLP_TaskOrderGuide",
    "LinearOrderGuide",
    "MPNN_OrderGuide",
    "StaticHeuristicOrder",
    "RandomOrder",
)

SETTINGS: tuple[str, ...] = ("12st_b4", "16st_b5", "24st_b6")

SHORT_LABELS: dict[str, str] = {
    "MLP_TaskOrderGuide": "MLP",
    "LinearOrderGuide": "Linear",
    "MPNN_OrderGuide": "MPNN",
    "StaticHeuristicOrder": "Static",
    "RandomOrder": "Random",
}


def load_track3_seed_checkpoints(ckpt_dir: Path) -> list[dict[str, Any]]:
    ckpts: list[dict[str, Any]] = []
    for seed in range(10):
        p = ckpt_dir / f"checkpoint_seed_{seed}.json"
        if not p.exists():
            raise FileNotFoundError(f"Missing Track 3 seed checkpoint: {p}")
        ckpts.append(json.loads(p.read_text(encoding="utf-8")))
    return ckpts


def two_level_hierarchical_bootstrap(
    seed_world_diffs: list[list[float]],
    *,
    n_boot: int = 10000,
    rng_seed: int = 20260420,
) -> dict[str, Any]:
    """2-level hierarchical bootstrap over S seeds x W_s paired world differences.

    Level 1: sample S seeds with replacement.
    Level 2: within each sampled seed, sample W_s worlds with replacement.
    """
    n_seeds = len(seed_world_diffs)
    assert n_seeds > 0
    flat = [d for s in seed_world_diffs for d in s]
    n_worlds_total = len(flat)
    obs_mean = sum(flat) / n_worlds_total

    # Per-seed means for seed-level diagnostics
    seed_means = [sum(s) / len(s) for s in seed_world_diffs]
    seed_mean_avg = sum(seed_means) / n_seeds
    seed_var = (
        sum((m - seed_mean_avg) ** 2 for m in seed_means) / (n_seeds - 1)
        if n_seeds > 1
        else 0.0
    )
    seed_std = seed_var**0.5

    # Per-world directional counts (descriptive only, NOT a significance test)
    n_pos = sum(1 for d in flat if d > 1e-12)
    n_neg = sum(1 for d in flat if d < -1e-12)
    n_zero = n_worlds_total - n_pos - n_neg

    rng = random.Random(rng_seed)
    boot_means: list[float] = [0.0] * n_boot
    cnt_le0 = 0
    cnt_ge0 = 0

    for b in range(n_boot):
        total_sum = 0.0
        total_cnt = 0
        for _ in range(n_seeds):
            s_diffs = seed_world_diffs[rng.randrange(n_seeds)]
            w_n = len(s_diffs)
            s_sum = 0.0
            for _ in range(w_n):
                s_sum += s_diffs[rng.randrange(w_n)]
            total_sum += s_sum
            total_cnt += w_n
        bm = total_sum / total_cnt
        boot_means[b] = bm
        if bm <= 0.0:
            cnt_le0 += 1
        if bm >= 0.0:
            cnt_ge0 += 1

    boot_means.sort()
    ci_lo = boot_means[int(0.025 * n_boot)]
    ci_hi = boot_means[min(n_boot - 1, int(0.975 * n_boot))]

    # Exact Phipson-Smyth two-sided bootstrap p-value (never 0)
    p_two_sided = min(1.0, 2.0 * (min(cnt_le0, cnt_ge0) + 1) / (n_boot + 1))

    return {
        "n_seeds": n_seeds,
        "n_worlds_total": n_worlds_total,
        "mean_diff": round(obs_mean, 6),
        "seed_mean_diff": round(seed_mean_avg, 6),
        "seed_std_diff": round(seed_std, 6),
        "hier_boot_95ci": [round(ci_lo, 6), round(ci_hi, 6)],
        "p_unadjusted": round(p_two_sided, 6),
        "world_direction_counts": {
            "a_gt_b": n_pos,
            "a_lt_b": n_neg,
            "equal_world_score": n_zero,
        },
    }


def holm_bonferroni_adjust(p_values: dict[str, float]) -> dict[str, float]:
    """Step-down Holm-Bonferroni FWER-adjusted p-values."""
    m = len(p_values)
    ordered = sorted(p_values.items(), key=lambda kv: kv[1])
    adjusted: dict[str, float] = {}
    running_max = 0.0
    for rank, (key, p) in enumerate(ordered):
        adj = min(1.0, p * (m - rank))
        running_max = max(running_max, adj)
        adjusted[key] = round(running_max, 6)
    return adjusted


def analyze_slice(
    ckpts: list[dict[str, Any]],
    settings_list: tuple[str, ...],
    *,
    n_boot: int,
    seed_offset: int,
) -> dict[str, Any]:
    # Strategy-level summary across seeds & worlds
    strat_summary: dict[str, Any] = {}
    for st in STRATEGIES:
        per_seed_rates: list[float] = []
        all_rates: list[float] = []
        for ck in ckpts:
            s_rates = []
            for sname in settings_list:
                for w in ck["settings_runs"][sname][st]:
                    s_rates.append(float(w["solve_rate"]))
                    all_rates.append(float(w["solve_rate"]))
            per_seed_rates.append(sum(s_rates) / len(s_rates))
        mean_r = sum(all_rates) / len(all_rates)
        seed_m = sum(per_seed_rates) / len(per_seed_rates)
        seed_sd = (
            sum((x - seed_m) ** 2 for x in per_seed_rates) / (len(per_seed_rates) - 1)
        ) ** 0.5
        strat_summary[st] = {
            "n_seeds": len(ckpts),
            "n_worlds": len(all_rates),
            "pooled_mean_solve_rate": round(mean_r, 6),
            "seed_mean_solve_rate": round(seed_m, 6),
            "seed_std_solve_rate": round(seed_sd, 6),
        }

    # All 10 pairwise comparisons
    pairwise_raw: dict[str, dict[str, Any]] = {}
    p_map: dict[str, float] = {}
    for idx, (sa, sb) in enumerate(combinations(STRATEGIES, 2)):
        label = f"{SHORT_LABELS[sa]}_vs_{SHORT_LABELS[sb]}"
        seed_world_diffs: list[list[float]] = []
        for ck in ckpts:
            w_diffs: list[float] = []
            for sname in settings_list:
                runs_a = ck["settings_runs"][sname][sa]
                runs_b = ck["settings_runs"][sname][sb]
                assert len(runs_a) == len(runs_b)
                for ra, rb in zip(runs_a, runs_b):
                    assert ra["world_seed"] == rb["world_seed"]
                    w_diffs.append(float(ra["solve_rate"]) - float(rb["solve_rate"]))
            seed_world_diffs.append(w_diffs)

        res = two_level_hierarchical_bootstrap(
            seed_world_diffs,
            n_boot=n_boot,
            rng_seed=20260420 + seed_offset * 100 + idx,
        )
        res["strategy_a"] = sa
        res["strategy_b"] = sb
        pairwise_raw[label] = res
        p_map[label] = res["p_unadjusted"]

    # Holm-Bonferroni adjustment across all 10 pairwise tests in this family
    p_holm = holm_bonferroni_adjust(p_map)
    for label, res in pairwise_raw.items():
        adj_p = p_holm[label]
        res["p_holm_bonferroni"] = adj_p
        if adj_p < 0.05:
            direction = f"{SHORT_LABELS[res['strategy_a']]} > {SHORT_LABELS[res['strategy_b']]}" if res["mean_diff"] > 0 else f"{SHORT_LABELS[res['strategy_b']]} > {SHORT_LABELS[res['strategy_a']]}"
            res["conclusion"] = f"statistically significant ({direction}; Holm p={adj_p:.6f} < 0.05)"
        else:
            res["conclusion"] = (
                f"not statistically significant (inconclusive; Holm p={adj_p:.6f} >= 0.05; "
                f"NOT evidence of equivalence)"
            )

    return {
        "settings_included": list(settings_list),
        "strategies": strat_summary,
        "pairwise_comparisons": pairwise_raw,
    }


def render_report(summary: dict[str, Any]) -> str:
    lines: list[str] = [
        "# MathGenesis v4.2: Track 3 Two-Level Hierarchical Bootstrap & Holm-Bonferroni Re-Analysis",
        "",
        f"- **Data Source**: `{summary['source_dir']}` (cross-checked against `{summary['snapshot_file']}`)",
        f"- **Cluster Structure**: {summary['n_seeds']} independent training seeds x 110 independent worlds/seed = **{summary['total_worlds']} unique worlds**",
        f"- **Bootstrap Protocol**: {summary['n_boot']:,} iterations (Level 1: resample 10 seeds with replacement; Level 2: resample paired worlds within each sampled seed with replacement)",
        "- **Multiple-Comparison Adjustment**: Holm-Bonferroni step-down FWER adjustment across all 10 pairwise strategy comparisons per family (alpha = 0.05)",
        "- **Interpretation Policy**: Non-significant differences are strictly reported as *inconclusive* (not statistically significant at alpha = 0.05), never as \"ties\" or equivalence.",
        "",
    ]

    for slice_name, sdata in [
        ("Pooled All 1,100 Worlds (12st_b4 + 16st_b5 + 24st_b6)", summary["pooled_1100_worlds"]),
        ("Setting: 12st_b4 (500 worlds = 10 seeds x 50)", summary["per_setting"]["12st_b4"]),
        ("Setting: 16st_b5 (500 worlds = 10 seeds x 50)", summary["per_setting"]["16st_b5"]),
        ("Setting: 24st_b6 (100 worlds = 10 seeds x 10)", summary["per_setting"]["24st_b6"]),
    ]:
        lines.append(f"## {slice_name}")
        lines.append("")
        lines.append("| Strategy | Pooled Mean | Seed Mean +/- Std | Worlds |")
        lines.append("|---|---:|---:|---:|")
        for st in STRATEGIES:
            info = sdata["strategies"][st]
            lines.append(
                f"| {st} | {info['pooled_mean_solve_rate']:.4f} | "
                f"{info['seed_mean_solve_rate']:.4f} +/- {info['seed_std_solve_rate']:.4f} | "
                f"{info['n_worlds']} |"
            )
        lines.append("")
        lines.append(
            "| Pairwise Comparison (A - B) | Mean Diff | Hierarchical 95% CI | Unadjusted p | Holm-Bonferroni p | Conclusion |"
        )
        lines.append("|---|---:|---|---:|---:|---|")
        for label, pw in sdata["pairwise_comparisons"].items():
            lo, hi = pw["hier_boot_95ci"]
            lines.append(
                f"| {label} | {pw['mean_diff']:+.4f} | [{lo:+.4f}, {hi:+.4f}] | "
                f"{pw['p_unadjusted']:.6f} | {pw['p_holm_bonferroni']:.6f} | {pw['conclusion']} |"
            )
        lines.append("")

    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(
        description="MathGenesis v4.2 Track 3 Two-Level Hierarchical Bootstrap + Holm-Bonferroni Re-Analysis"
    )
    parser.add_argument(
        "--ckpt-dir",
        type=str,
        default="runs/v41_track3_independent",
        help="Directory containing checkpoint_seed_0..9.json",
    )
    parser.add_argument(
        "--snapshot-file",
        type=str,
        default="docs/snapshots/v4_1_2026-12-14/v41_track3_independent_summary.json",
        help="Reference v4.1 snapshot summary for cross-verification",
    )
    parser.add_argument(
        "--n-boot",
        type=int,
        default=10000,
        help="Number of 2-level hierarchical bootstrap iterations (default: 10000)",
    )
    parser.add_argument(
        "--out-dir",
        type=str,
        default="runs/v42_track3_hierarchical",
        help="Output directory",
    )
    args = parser.parse_args()

    ckpt_dir = Path(args.ckpt_dir)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    ckpts = load_track3_seed_checkpoints(ckpt_dir)

    # Cross-check pooled solve rates against snapshot if present
    snapshot_verified = False
    snap_path = Path(args.snapshot_file)
    if snap_path.exists():
        snap = json.loads(snap_path.read_text(encoding="utf-8"))
        for sname in SETTINGS:
            for st in STRATEGIES:
                snap_rate = float(snap["settings"][sname]["strategies"][st]["pooled_solve_rate"])
                rates = [
                    float(w["solve_rate"])
                    for ck in ckpts
                    for w in ck["settings_runs"][sname][st]
                ]
                calc_rate = sum(rates) / len(rates)
                assert abs(calc_rate - snap_rate) < 1e-4, (
                    f"Mismatch vs snapshot on {sname}/{st}: {calc_rate} vs {snap_rate}"
                )
        snapshot_verified = True

    per_setting = {
        sname: analyze_slice(ckpts, (sname,), n_boot=args.n_boot, seed_offset=idx + 1)
        for idx, sname in enumerate(SETTINGS)
    }
    pooled_all = analyze_slice(ckpts, SETTINGS, n_boot=args.n_boot, seed_offset=0)

    total_worlds = sum(
        len(ck["settings_runs"][sname][STRATEGIES[0]])
        for ck in ckpts
        for sname in SETTINGS
    )

    summary = {
        "experiment": "v42_track3_hierarchical_stats",
        "source_dir": str(ckpt_dir),
        "snapshot_file": str(snap_path),
        "snapshot_cross_verified": snapshot_verified,
        "n_seeds": len(ckpts),
        "total_worlds": total_worlds,
        "n_boot": args.n_boot,
        "fwer_method": "Holm-Bonferroni (10 pairwise comparisons per family)",
        "pooled_1100_worlds": pooled_all,
        "per_setting": per_setting,
    }

    (out_dir / "track3_hierarchical_summary.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8"
    )
    (out_dir / "track3_hierarchical_report.md").write_text(
        render_report(summary), encoding="utf-8"
    )
    print(
        f"Track 3 hierarchical re-analysis complete ({total_worlds} worlds, "
        f"snapshot_verified={snapshot_verified}). Written to {out_dir}"
    )


if __name__ == "__main__":
    main()
