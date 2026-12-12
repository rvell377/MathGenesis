"""Stage 2 Controlled Comparison: Grounded Dynamical Worlds (G0 vs G1 vs G2).

Compares 3 conditions on identical exogenous discrete transition worlds (F1, zero axioms):
  - G0: Bounded step unrolling only (no intermediate concept invention).
  - G1: Intermediate concept (invariant predicate Inv : S -> Prop) invention + Reach.rec, no reuse.
  - G2: Intermediate concept invention + invariant library reuse across safety tasks.

Measures true-task solve rate (reachable vs infinite-step unreachable), zero false
acceptances, wall time, Lean calls/ms, total library AST code length (MDL), and
independent Lean CLI verification.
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

from engine.ast_types import prove_decl
from engine.grounded_worlds import (
    GroundedTask,
    InventedInvariant,
    TransitionWorld,
    build_grounded_world_tasks,
    declare_transition_world,
    invent_or_reuse_invariant_proof,
    prove_reachable_bounded,
    sample_exogenous_world_tables,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from experiments.run_h1_benchmark import MeteredClient


def run_grounded_condition(
    *,
    condition: str,  # "G0" | "G1" | "G2"
    world_seed: int,
    num_states: int,
    num_actions: int,
    out_dir: Path,
    family: str = "uniform",
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    if condition not in ("G0", "G1", "G2"):
        raise ValueError(f"Unknown condition: {condition}")
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    tables = sample_exogenous_world_tables(num_states=num_states, num_actions=num_actions, seed=world_seed, family=family)

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as raw_client:
        client = MeteredClient(raw_client)
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(f"{condition}_wseed{world_seed}", "F1", classical_axioms=[], seed=world_seed, reward_weights={}, lean_version="4.24.0")

        world = declare_transition_world(client, db, world_id=1, num_states=num_states, action_tables=tables)
        tasks, truth = build_grounded_world_tasks(world, seed=world_seed * 9973 + 31, max_reach_tasks=4, max_unreach_tasks=8)
        client.reset_metrics()  # Exclude exogenous world declaration from solver cost

        t0 = time.perf_counter()
        inv_library: list[InventedInvariant] = []
        inv_counter = [1]
        sol_counter = 1
        task_records: list[dict[str, Any]] = []

        for task in tasks:
            c0 = client.calls
            ms0 = client.lean_ms
            t_s = time.perf_counter()
            pf = None
            method = "none"
            status = "unsolved"

            if task.kind == "reachable":
                pf = prove_reachable_bounded(world, task.src, task.dst, max_depth=num_states)
                method = "g0_unroll" if pf is not None else "none"
            elif task.kind == "unreachable":
                if condition in ("G1", "G2"):
                    pf, method = invent_or_reuse_invariant_proof(
                        client, db, world, task.src, task.dst,
                        inv_library, inv_counter,
                        allow_reuse=(condition == "G2"),
                    )

            if pf is not None:
                sol_name = f"MG.GSol.{condition}.{sol_counter:04d}"
                res = client.check_decl(prove_decl(sol_name, task.goal, pf), commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    sol_counter += 1
                    db.record_declaration("theorem", sol_name, task.goal, value_ast=pf, used_axioms=[], origin="search")
                    status = "solved"

            task_records.append(
                {
                    "task_id": task.task_id,
                    "kind": task.kind,
                    "status": status,
                    "method": method,
                    "wall_sec": round(time.perf_counter() - t_s, 6),
                    "lean_calls": client.calls - c0,
                    "lean_ms": round(client.lean_ms - ms0, 4),
                }
            )

        solve_wall_sec = time.perf_counter() - t0
        solve_calls, solve_lean_ms = client.reset_metrics()
        all_decls = db.list_declarations()
        total_ast_nodes = sum(int(d["ast_size"]) for d in all_decls)
        any_axioms = any(d["used_axioms"] for d in all_decls)
        exported = client.export_lean()
        assert exported.get("ok")
        source = exported["source"]
        (out_dir / "exported.lean").write_text(source, encoding="utf-8")

    cli_ok, cli_out = verify_lean_file_cli(source, lean_backend_dir.resolve()) if verify_cli else (None, "not_run")

    def _agg(subset: list[dict[str, Any]]) -> dict[str, Any]:
        tr = [r for r in subset if truth[r["task_id"]]]
        fa = [r for r in subset if not truth[r["task_id"]]]
        ts = sum(1 for r in tr if r["status"] == "solved")
        fs = sum(1 for r in fa if r["status"] == "solved")
        return {
            "num_true": len(tr),
            "true_solved": ts,
            "true_solve_rate": round(ts / len(tr), 4) if tr else None,
            "num_false": len(fa),
            "false_accepted": fs,
        }

    methods: dict[str, int] = {}
    for r in task_records:
        if r["status"] == "solved":
            methods[r["method"]] = methods.get(r["method"], 0) + 1

    return {
        "condition": condition,
        "world_seed": world_seed,
        "num_states": num_states,
        "num_actions": num_actions,
        "num_invented_invariants": len(inv_library),
        "solve_wall_sec": round(solve_wall_sec, 4),
        "solve_lean_calls": solve_calls,
        "solve_lean_ms": round(solve_lean_ms, 3),
        "total_library_ast_nodes": total_ast_nodes,
        "method_counts": methods,
        "all": _agg(task_records),
        "reachable": _agg([r for r in task_records if r["kind"] == "reachable"]),
        "unreachable": _agg([r for r in task_records if r["kind"] == "unreachable"]),
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
    }


def run_stage2_suite(
    *,
    seeds: list[int],
    num_states: int = 8,
    num_actions: int = 2,
    family: str = "uniform",
    out_dir: Path,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    worlds: list[dict[str, Any]] = []
    for s in seeds:
        w = {"seed": s}
        for c in ("G0", "G1", "G2"):
            w[c] = run_grounded_condition(
                condition=c, world_seed=s, num_states=num_states, num_actions=num_actions,
                family=family,
                out_dir=out_dir / f"world_seed{s}" / c, verify_cli=verify_cli, lean_backend_dir=lean_backend_dir,
            )
        worlds.append(w)

    agg: dict[str, Any] = {}
    for c in ("G0", "G1", "G2"):
        r_all = [w[c]["all"]["true_solve_rate"] for w in worlds if w[c]["all"]["true_solve_rate"] is not None]
        r_unr = [w[c]["unreachable"]["true_solve_rate"] for w in worlds if w[c]["unreachable"]["true_solve_rate"] is not None]
        agg[c] = {
            "mean_all_solve_rate": round(sum(r_all) / len(r_all), 4) if r_all else None,
            "mean_unreach_solve_rate": round(sum(r_unr) / len(r_unr), 4) if r_unr else None,
            "total_false_accepted": sum(w[c]["all"]["false_accepted"] for w in worlds),
            "mean_invariants_invented": round(sum(w[c]["num_invented_invariants"] for w in worlds) / len(worlds), 2),
            "mean_solve_lean_calls": round(sum(w[c]["solve_lean_calls"] for w in worlds) / len(worlds), 2),
            "mean_solve_lean_ms": round(sum(w[c]["solve_lean_ms"] for w in worlds) / len(worlds), 3),
            "mean_library_ast_nodes": round(sum(w[c]["total_library_ast_nodes"] for w in worlds) / len(worlds), 1),
            "all_cli_verified": all(w[c]["cli_verified"] is True for w in worlds) if verify_cli else None,
            "any_axioms": any(w[c]["any_axioms"] for w in worlds),
        }

    summary = {"seeds": seeds, "num_states": num_states, "num_actions": num_actions, "aggregate": agg, "worlds": worlds}
    (out_dir / "stage2_summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    lines = [
        "# MathGenesis Stage 2 Report: Grounded Dynamical Worlds (`G0` vs `G1` vs `G2`)",
        "",
        f"- **Foundation**: `F1` (ZERO `Nat`, ZERO domain names, ZERO axioms)",
        f"- **Exogenous Worlds**: `{len(seeds)}` seeds (`{seeds}`), `{num_states}` states, `{num_actions}` actions",
        "",
        "## Aggregate Summary Across Worlds",
        "",
        "| Condition | All True Solve% | Unreach (∞-step) Solve% | False Accepted | Mean Inv Invented | Mean Lean Calls | Mean Lean ms | Mean Lib AST | CLI Verify |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for c in ("G0", "G1", "G2"):
        a = agg[c]
        fmt = lambda x: f"{x*100:.1f}%" if x is not None else "N/A"
        lines.append(
            f"| `{c}` | {fmt(a['mean_all_solve_rate'])} | {fmt(a['mean_unreach_solve_rate'])} "
            f"| {a['total_false_accepted']} | {a['mean_invariants_invented']:.2f} "
            f"| {a['mean_solve_lean_calls']:.1f} | {a['mean_solve_lean_ms']:.2f} "
            f"| {a['mean_library_ast_nodes']:.0f} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
        )
    (out_dir / "stage2_report.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Stage 2 Grounded Dynamical Worlds comparison.")
    parser.add_argument("--seeds", type=int, nargs="+", default=[200, 201, 202, 203, 204, 205, 206, 207, 208, 209])
    parser.add_argument("--num-states", type=int, default=8)
    parser.add_argument("--num-actions", type=int, default=2)
    parser.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "stage2_grounded_10worlds_v1")
    args = parser.parse_args()
    run_stage2_suite(seeds=args.seeds, num_states=args.num_states, num_actions=args.num_actions, out_dir=args.out_dir, verify_cli=True)
    print((args.out_dir / "stage2_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
