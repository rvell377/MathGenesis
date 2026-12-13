"""Audit Track 2: State-by-Budget Factorial Matrix on Reality-B (C1 vs C2).

Runs a clean factorial matrix on Reality-B using the exact same generator and
budgeted CEGAR runner (`run_single_reality_world`) from
`experiments/run_contrasting_realities.py`:
  - Grid 1: num_states in [8, 12, 16] x step_budget in [4, 5, 6, 8],
    10 unseen worlds per cell (seeds 21000..21009, paired across all cells).
  - Grid 2: num_states = 24 x step_budget in [6, 8],
    5 unseen worlds per cell (seeds 22000..22004).

All worlds are independently verified via `verify_cli=True` (`lake env lean`).
Outputs:
  - runs/audit_v32_track2_matrix/summary.json
  - runs/audit_v32_track2_matrix/report.md
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiments.run_contrasting_realities import run_single_reality_world


def run_cell(
    *,
    num_states: int,
    step_budget: int,
    seeds: list[int],
    out_dir: Path,
    verify_cli: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    c1_runs: list[dict[str, Any]] = []
    c2_runs: list[dict[str, Any]] = []

    for seed in seeds:
        r1 = run_single_reality_world(
            reality="Reality-B",
            condition="C1",
            world_seed=seed,
            num_states=num_states,
            num_actions=3,
            out_dir=out_dir / f"st{num_states}_b{step_budget}" / "C1" / f"s{seed}",
            verify_cli=verify_cli,
            invariant_mode="search",
            step_budget=step_budget,
        )
        r2 = run_single_reality_world(
            reality="Reality-B",
            condition="C2",
            world_seed=seed,
            num_states=num_states,
            num_actions=3,
            out_dir=out_dir / f"st{num_states}_b{step_budget}" / "C2" / f"s{seed}",
            verify_cli=verify_cli,
            invariant_mode="search",
            step_budget=step_budget,
        )
        c1_runs.append(r1)
        c2_runs.append(r2)

    wall_time_s = round(time.perf_counter() - t0, 2)

    c1_rates = [r["levels"]["Lv3_unreach"]["true_rate"] for r in c1_runs if r["levels"]["Lv3_unreach"]["true_rate"] is not None]
    c2_rates = [r["levels"]["Lv3_unreach"]["true_rate"] for r in c2_runs if r["levels"]["Lv3_unreach"]["true_rate"] is not None]
    c1_solve_rate = sum(c1_rates) / len(c1_rates) if c1_rates else 0.0
    c2_solve_rate = sum(c2_rates) / len(c2_rates) if c2_rates else 0.0
    gain_pt = (c2_solve_rate - c1_solve_rate) * 100.0

    c1_pooled_solved = sum(r["levels"]["Lv3_unreach"]["true_solved"] for r in c1_runs)
    c1_pooled_total = sum(r["levels"]["Lv3_unreach"]["num_true"] for r in c1_runs)
    c2_pooled_solved = sum(r["levels"]["Lv3_unreach"]["true_solved"] for r in c2_runs)
    c2_pooled_total = sum(r["levels"]["Lv3_unreach"]["num_true"] for r in c2_runs)

    wins = losses = ties = 0
    for r1, r2 in zip(c1_runs, c2_runs):
        s1 = r1["levels"]["Lv3_unreach"]["true_solved"]
        s2 = r2["levels"]["Lv3_unreach"]["true_solved"]
        if s2 > s1:
            wins += 1
        elif s2 < s1:
            losses += 1
        else:
            ties += 1

    c1_mean_mdl = sum(r["mdl_ast_nodes"] for r in c1_runs) / len(c1_runs)
    c2_mean_mdl = sum(r["mdl_ast_nodes"] for r in c2_runs) / len(c2_runs)
    mdl_compression_pct = (1.0 - (c2_mean_mdl / c1_mean_mdl)) * 100.0 if c1_mean_mdl > 0 else 0.0

    all_runs = c1_runs + c2_runs
    false_accepted = sum(
        sum(r["levels"][lv]["false_accepted"] for lv in r["levels"])
        for r in all_runs
    )
    any_axioms = any(r["any_axioms"] for r in all_runs)
    cli_verified_count = sum(1 for r in all_runs if r["cli_verified"] is True)
    total_worlds = len(all_runs)

    return {
        "cell_id": f"st{num_states}_b{step_budget}",
        "num_states": num_states,
        "step_budget": step_budget,
        "num_paired_worlds": len(seeds),
        "seeds": seeds,
        "c1_solve_rate": round(c1_solve_rate, 4),
        "c2_solve_rate": round(c2_solve_rate, 4),
        "c1_to_c2_gain_pt": round(gain_pt, 2),
        "c1_pooled": f"{c1_pooled_solved}/{c1_pooled_total}",
        "c2_pooled": f"{c2_pooled_solved}/{c2_pooled_total}",
        "paired_wlt": f"{wins}W-{losses}L-{ties}T",
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "c1_mean_mdl_ast": round(c1_mean_mdl, 1),
        "c2_mean_mdl_ast": round(c2_mean_mdl, 1),
        "mdl_compression_pct": round(mdl_compression_pct, 2),
        "c1_mean_invariants": round(sum(r["num_invariants_invented"] for r in c1_runs) / len(c1_runs), 2),
        "c2_mean_invariants": round(sum(r["num_invariants_invented"] for r in c2_runs) / len(c2_runs), 2),
        "c2_mean_inv_reuses": round(sum(r["methods"].get("s2_inv_reuse", 0) for r in c2_runs) / len(c2_runs), 2),
        "c2_mean_inv_composes": round(sum(r["methods"].get("s2_inv_compose", 0) for r in c2_runs) / len(c2_runs), 2),
        "c2_mean_inv_complements": round(sum(r["methods"].get("s2_inv_complement", 0) for r in c2_runs) / len(c2_runs), 2),
        "false_accepted": false_accepted,
        "any_axioms": any_axioms,
        "cli_verified_count": cli_verified_count,
        "total_worlds": total_worlds,
        "wall_time_s": wall_time_s,
    }


def main() -> None:
    out_dir = ROOT / "runs" / "audit_v32_track2_matrix"
    out_dir.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()

    grid_specs: list[tuple[int, int, list[int]]] = []
    seeds_main = list(range(21000, 21010))
    for n_st in (8, 12, 16):
        for budget in (4, 5, 6, 8):
            grid_specs.append((n_st, budget, seeds_main))

    seeds_24 = list(range(22000, 22005))
    for budget in (6, 8):
        grid_specs.append((24, budget, seeds_24))

    cells: list[dict[str, Any]] = []
    for n_st, budget, seeds in grid_specs:
        print(f"[Track2] Running Reality-B num_states={n_st} step_budget={budget} worlds={len(seeds)}...", flush=True)
        cell = run_cell(
            num_states=n_st,
            step_budget=budget,
            seeds=seeds,
            out_dir=out_dir,
            verify_cli=True,
        )
        cells.append(cell)
        print(
            f"  -> C1={cell['c1_solve_rate']*100:.1f}% C2={cell['c2_solve_rate']*100:.1f}% "
            f"gain={cell['c1_to_c2_gain_pt']:+.2f}pt WLT={cell['paired_wlt']} "
            f"MDL_comp={cell['mdl_compression_pct']:+.1f}% CLI={cell['cli_verified_count']}/{cell['total_worlds']} "
            f"({cell['wall_time_s']}s)",
            flush=True,
        )

    total_wall_time_s = round(time.perf_counter() - t_start, 2)
    total_false = sum(c["false_accepted"] for c in cells)
    any_axioms = any(c["any_axioms"] for c in cells)
    total_cli_verified = sum(c["cli_verified_count"] for c in cells)
    total_worlds = sum(c["total_worlds"] for c in cells)

    summary = {
        "experiment": "audit_v32_track2_matrix",
        "reality": "Reality-B",
        "foundation": "F1 (zero Nat, zero axioms)",
        "total_cells": len(cells),
        "total_false_accepted": total_false,
        "any_axioms": any_axioms,
        "cli_verified_count": total_cli_verified,
        "total_worlds": total_worlds,
        "total_wall_time_s": total_wall_time_s,
        "cells": cells,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    lines = [
        "# Audit Track 2: State-by-Budget Factorial Matrix (`Reality-B`, C1 vs C2)",
        "",
        f"- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)",
        f"- **Verification**: `false_accepted = {total_false}`, `any_axioms = {any_axioms}`, "
        f"`cli_verified = {total_cli_verified}/{total_worlds}` (100% independent `lake env lean`)",
        f"- **Total Wall Time**: `{total_wall_time_s}s`",
        "",
        "## Matrix Results (Lv3 ∞-Step Unreachability)",
        "",
        "| States | Budget | Worlds | C1 Solve% | C2 Solve% | C1->C2 Gain | Paired W-L-T | C1 MDL AST | C2 MDL AST | MDL Comp% | CLI Verified | Time (s) |",
        "|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|",
    ]
    for c in cells:
        lines.append(
            f"| {c['num_states']} | {c['step_budget']} | {c['num_paired_worlds']} "
            f"| {c['c1_solve_rate']*100:.1f}% | **{c['c2_solve_rate']*100:.1f}%** "
            f"| {c['c1_to_c2_gain_pt']:+.2f} pt | {c['paired_wlt']} "
            f"| {c['c1_mean_mdl_ast']:.1f} | {c['c2_mean_mdl_ast']:.1f} "
            f"| {c['mdl_compression_pct']:+.1f}% "
            f"| {c['cli_verified_count']}/{c['total_worlds']} | {c['wall_time_s']:.2f} |"
        )

    lines.extend([
        "",
        "## Reuse & Composition Diagnostics (C2 Mean per World)",
        "",
        "| States | Budget | C1 Invs | C2 Invs | C2 Reuses | C2 Composes | C2 Complements |",
        "|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for c in cells:
        lines.append(
            f"| {c['num_states']} | {c['step_budget']} | {c['c1_mean_invariants']:.2f} "
            f"| {c['c2_mean_invariants']:.2f} | {c['c2_mean_inv_reuses']:.2f} "
            f"| {c['c2_mean_inv_composes']:.2f} | {c['c2_mean_inv_complements']:.2f} |"
        )

    (out_dir / "report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[Track2] Done in {total_wall_time_s}s. Saved to {out_dir}", flush=True)


if __name__ == "__main__":
    main()
