"""Contrasting Grounded Realities Experiment Runner (Reality-A vs Reality-B vs Reality-D).

Runs the EXACT SAME domain-free agent across 3 contrasting realities on Foundation-1
(zero Nat, zero axioms, zero pretrained weights) and compares:
  - C0: Concrete unrolling / bounded exhaustive proof only
  - C1: C0 + Intermediate concept (invariant predicate) invention, no reuse
  - C2: C1 + Invariant reuse + Action-law lemma reuse
  - C3: C2 + Exogenous-signal-only neural guidance (budgeted Lv3 / out-of-size 16-state eval)

Records both:
  1. Ceiling Ladder (Lv1 reach, Lv2 action equations, Lv3 ∞-step unreachability, Lv4 out-of-size)
  2. Discovery Genealogy Timeline (step-by-step sequence of impasses, concept inventions, reuses)
"""
from __future__ import annotations

import argparse
from collections import deque
import json
from pathlib import Path
import random
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, app, apps, bvar, const, forall_, lam, prove_decl
from engine.contrasting_realities import (
    RealityTask,
    _compose_action_term,
    build_reality_tasks,
    generate_reality_tables,
    prove_action_eq_exhaustive,
)
from engine.grounded_worlds import (
    FALSE_NAME,
    InventedInvariant,
    TransitionWorld,
    declare_transition_world,
    invent_or_reuse_invariant_proof,
    prove_reachable_bounded,
    search_invariant_proof,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import CONGR_ARG_NAME, EQ_REFL_NAME, EQ_SYMM_NAME, EQ_TRANS_NAME
from experiments.run_h1_benchmark import MeteredClient
from models.pure_mlp import PurePythonPolicyMLP, extract_pair_structural_features


def _prove_action_eq_by_lemmas(
    world: TransitionWorld,
    lhs_seq: tuple[int, ...],
    rhs_seq: tuple[int, ...],
    lemmas: list[tuple[str, tuple[int, ...], tuple[int, ...]]],
    *,
    max_nodes: int = 80,
    max_depth: int = 3,
) -> Term | None:
    """Bounded BFS rewriting over unary action sequences using proved action-equation lemmas."""
    S = const(world.world_name)
    x = bvar(0)
    if lhs_seq == rhs_seq:
        return lam(S, apps(const(EQ_REFL_NAME, [1]), S, _compose_action_term(world, lhs_seq, x)), name="x")
    if not lemmas:
        return None

    def _refl(sq: tuple[int, ...]) -> Term:
        return apps(const(EQ_REFL_NAME, [1]), S, _compose_action_term(world, sq, x))

    def _symm(a: tuple[int, ...], b: tuple[int, ...], h: Term) -> Term:
        return apps(const(EQ_SYMM_NAME, [1]), S, _compose_action_term(world, a, x), _compose_action_term(world, b, x), h)

    def _trans(a: tuple[int, ...], b: tuple[int, ...], c: tuple[int, ...], h1: Term, h2: Term) -> Term:
        return apps(
            const(EQ_TRANS_NAME, [1]), S,
            _compose_action_term(world, a, x), _compose_action_term(world, b, x), _compose_action_term(world, c, x),
            h1, h2,
        )

    def _apply_outer(outer_seq: tuple[int, ...], inner_a: tuple[int, ...], inner_b: tuple[int, ...], pf: Term) -> Term:
        cur_a, cur_b, cur_pf = inner_a, inner_b, pf
        for a_idx in outer_seq:
            act_c = const(world.action_names[a_idx])
            cur_pf = apps(
                const(CONGR_ARG_NAME, [1, 1]), S, S, act_c,
                _compose_action_term(world, cur_a, x), _compose_action_term(world, cur_b, x),
                cur_pf,
            )
            cur_a = cur_a + (a_idx,)
            cur_b = cur_b + (a_idx,)
        return cur_pf

    visited: dict[tuple[int, ...], tuple[int, Term]] = {lhs_seq: (0, _refl(lhs_seq))}
    q: deque[tuple[int, ...]] = deque([lhs_seq])
    while q and len(visited) < max_nodes:
        cur = q.popleft()
        dist, cur_pf = visited[cur]
        if dist >= max_depth:
            continue
        for lem_name, l_s, r_s in lemmas:
            for forward in (True, False):
                pat = l_s if forward else r_s
                rep = r_s if forward else l_s
                plen = len(pat)
                for pos in range(len(cur) - plen + 1):
                    if cur[pos : pos + plen] != pat:
                        continue
                    prefix = cur[:pos]
                    suffix = cur[pos + plen :]
                    nxt = prefix + rep + suffix
                    if len(nxt) > 5 or nxt in visited:
                        continue
                    arg_t = _compose_action_term(world, prefix, x)
                    base_pf = app(const(lem_name), arg_t)
                    if not forward:
                        base_pf = _symm(prefix + l_s, prefix + r_s, base_pf)
                    step_pf = _apply_outer(suffix, prefix + pat, prefix + rep, base_pf)
                    full_pf = step_pf if dist == 0 else _trans(lhs_seq, cur, nxt, cur_pf, step_pf)
                    if nxt == rhs_seq:
                        return lam(S, full_pf, name="x")
                    visited[nxt] = (dist + 1, full_pf)
                    q.append(nxt)
    return None


def run_single_reality_world(
    *,
    reality: str,
    condition: str,  # "C0" | "C1" | "C2"
    world_seed: int,
    num_states: int,
    num_actions: int,
    out_dir: Path,
    verify_cli: bool = True,
    invariant_mode: str = "search",  # "search" (budgeted CEGAR/grammar) | "bfs_oracle" (legacy)
    step_budget: int | None = None,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    tables = generate_reality_tables(reality=reality, num_states=num_states, num_actions=num_actions, seed=world_seed)
    genealogy: list[dict[str, Any]] = []
    step_no = 0

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as raw_client:
        client = MeteredClient(raw_client)
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(f"{reality}_{condition}_s{world_seed}", "F1", classical_axioms=[], seed=world_seed, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)
        db._conn.execute("UPDATE declarations SET origin = 'foundation' WHERE name LIKE 'MG.H.%' OR name LIKE 'MG.Helper.%'")
        db._conn.commit()

        world = declare_transition_world(client, db, world_id=1, num_states=num_states, action_tables=tables)
        tasks, truth = build_reality_tasks(world, reality=reality, seed=world_seed * 9973 + 41)
        # Order tasks by ascending level (Lv1 -> Lv2 -> Lv3) to observe the natural discovery trajectory!
        level_order = {"Lv1_reach": 0, "Lv2_action_eq": 1, "Lv3_unreach": 2}
        tasks.sort(key=lambda t: (level_order[t.level], t.task_id))
        client.reset_metrics()

        t0 = time.perf_counter()
        inv_library: list[InventedInvariant] = []
        inv_counter = [1]
        action_lemmas: list[tuple[str, tuple[int, ...], tuple[int, ...]]] = []
        sol_counter = 1
        task_records: list[dict[str, Any]] = []

        for task in tasks:
            step_no += 1
            c0 = client.calls
            ms0 = client.lean_ms
            pf: Term | None = None
            method = "none"
            status = "unsolved"

            if task.level == "Lv1_reach" and task.src is not None and task.dst is not None:
                pf = prove_reachable_bounded(world, task.src, task.dst, max_depth=num_states)
                method = "c0_unroll" if pf is not None else "none"

            elif task.level == "Lv2_action_eq":
                if condition == "C2" and action_lemmas:
                    rw_pf = _prove_action_eq_by_lemmas(world, task.lhs_seq, task.rhs_seq, action_lemmas)
                    if rw_pf is not None:
                        sol_name = f"MG.RSol.{sol_counter:04d}"
                        rw_res = client.check_decl(prove_decl(sol_name, task.goal, rw_pf), commit=False)
                        if rw_res.get("ok") and not rw_res.get("used_axioms"):
                            pf = rw_pf
                            method = "c2_action_rewrite"
                if pf is None:
                    pf = prove_action_eq_exhaustive(world, task.goal)
                    method = "c0_action_exhaustive"

            elif task.level == "Lv3_unreach" and task.src is not None and task.dst is not None:
                if condition == "C0":
                    genealogy.append({"step": step_no, "level": "Lv3_unreach", "event": "impasse_hit", "task_id": task.task_id})
                else:
                    if invariant_mode == "bfs_oracle":
                        pf, method = invent_or_reuse_invariant_proof(
                            client, db, world, task.src, task.dst,
                            inv_library, inv_counter,
                            allow_reuse=(condition == "C2"),
                        )
                    else:
                        pf, method = search_invariant_proof(
                            client, db, world, task.src, task.dst,
                            inv_library, inv_counter,
                            allow_reuse=(condition == "C2"),
                            step_budget=step_budget,
                        )
                    if method in ("s2_inv_invent", "s2_inv_cegar", "s2_inv_atomic", "s2_inv_compose", "s2_inv_complement"):
                        genealogy.append({
                            "step": step_no, "level": "Lv3_unreach", "event": method,
                            "concept": inv_library[-1].inv_name, "task_id": task.task_id,
                        })
                    elif method == "s2_inv_reuse":
                        genealogy.append({
                            "step": step_no, "level": "Lv3_unreach", "event": "invariant_reused",
                            "task_id": task.task_id,
                        })
                    elif method == "budget_exceeded":
                        genealogy.append({
                            "step": step_no, "level": "Lv3_unreach", "event": "budget_exceeded",
                            "task_id": task.task_id,
                        })

            if pf is not None:
                sol_name = f"MG.RSol.{sol_counter:04d}"
                res = client.check_decl(prove_decl(sol_name, task.goal, pf), commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    sol_counter += 1
                    db.record_declaration("theorem", sol_name, task.goal, value_ast=pf, used_axioms=[], origin="search")
                    status = "solved"
                    if task.level == "Lv2_action_eq":
                        action_lemmas.append((sol_name, task.lhs_seq, task.rhs_seq))
                        genealogy.append({
                            "step": step_no, "level": "Lv2_action_eq",
                            "event": "action_law_reused" if method == "c2_action_rewrite" else "action_law_proved",
                            "concept": sol_name, "lhs_seq": list(task.lhs_seq), "rhs_seq": list(task.rhs_seq),
                        })

            task_records.append({
                "task_id": task.task_id,
                "level": task.level,
                "status": status,
                "method": method,
                "lean_calls": client.calls - c0,
                "lean_ms": round(client.lean_ms - ms0, 4),
            })

        solve_sec = time.perf_counter() - t0
        solve_calls, solve_ms = client.reset_metrics()
        all_decls = db.list_declarations()
        non_found = [d for d in all_decls if d["origin"] != "foundation"]
        mdl_ast = sum(int(d["ast_size"]) for d in non_found)
        any_ax = any(d["used_axioms"] for d in all_decls)
        exp = client.export_lean()
        assert exp.get("ok")
        src = exp["source"]
        (out_dir / "exported.lean").write_text(src, encoding="utf-8")

    cli_ok, cli_out = verify_lean_file_cli(src, lean_backend_dir.resolve()) if verify_cli else (None, "not_run")

    levels_summary: dict[str, Any] = {}
    for lv in ("Lv1_reach", "Lv2_action_eq", "Lv3_unreach"):
        sub = [r for r in task_records if r["level"] == lv]
        tr = [r for r in sub if truth[r["task_id"]]]
        fa = [r for r in sub if not truth[r["task_id"]]]
        ts = sum(1 for r in tr if r["status"] == "solved")
        fs = sum(1 for r in fa if r["status"] == "solved")
        levels_summary[lv] = {
            "num_true": len(tr),
            "true_solved": ts,
            "true_rate": round(ts / len(tr), 4) if tr else None,
            "false_accepted": fs,
        }

    methods: dict[str, int] = {}
    for r in task_records:
        if r["status"] == "solved":
            methods[r["method"]] = methods.get(r["method"], 0) + 1

    return {
        "reality": reality,
        "condition": condition,
        "world_seed": world_seed,
        "num_states": num_states,
        "num_invariants_invented": len(inv_library),
        "num_action_laws_proved": len(action_lemmas),
        "solve_sec": round(solve_sec, 4),
        "solve_lean_calls": solve_calls,
        "solve_lean_ms": round(solve_ms, 3),
        "mdl_ast_nodes": mdl_ast,
        "methods": methods,
        "levels": levels_summary,
        "any_axioms": any_ax,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
        "genealogy": genealogy,
    }


def _run_c3_exogenous_neural_for_reality(
    *,
    reality: str,
    train_seeds: list[int],
    eval_seeds_16st: list[int],
    out_dir: Path,
    budget_per_world: int = 6,
    verify_cli_sample: int = 5,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """C3: Train randomly-initialized neural model on 8-state worlds of `reality`,
    then evaluate frozen weights zero-shot on out-of-size 16-state worlds of `reality`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    model = PurePythonPolicyMLP(seed=42)
    rx: list[list[float]] = []
    ry: list[float] = []

    def _eval_one(wseed: int, n_st: int, use_model: bool, eps: float, w_dir: Path, do_cli: bool) -> tuple[dict[str, Any], list[list[float]], list[float]]:
        w_dir.mkdir(parents=True, exist_ok=True)
        dbp = w_dir / "knowledge.db"
        if dbp.exists():
            dbp.unlink()
        tables = generate_reality_tables(reality=reality, num_states=n_st, num_actions=3, seed=wseed)
        prng = random.Random(wseed * 13331 + 17)
        srng = random.Random(wseed * 7919 + 5)
        pairs = [(s, t) for s in range(n_st) for t in range(n_st) if s != t]
        prng.shuffle(pairs)
        cand = pairs[:24]
        fx, fy = [], []
        proved = 0
        cli_ok = None
        with KnowledgeDB(dbp) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
            assert client.init("F1", classical_axioms=[]).get("ok")
            db.create_run(f"C3_{reality}_{wseed}", "F1", classical_axioms=[], seed=wseed, reward_weights={}, lean_version="4.24.0")
            world = declare_transition_world(client, db, world_id=1, num_states=n_st, action_tables=tables)
            R = const(world.reach_name)
            feats = [extract_pair_structural_features(world, s, t) for s, t in cand]
            idxs = list(range(len(cand)))
            sel: list[int] = []
            if not use_model:
                srng.shuffle(idxs)
                sel = idxs[:budget_per_world]
            else:
                sc = model.score_features(feats)
                rem = sorted(idxs, key=lambda i: sc[i], reverse=True)
                while rem and len(sel) < budget_per_world:
                    sel.append(rem.pop(srng.randrange(len(rem)) if srng.random() < eps else 0))
            inv_lib: list[InventedInvariant] = []
            inv_c = [1]
            sol_c = 1
            for i in sel:
                s, t = cand[i]
                goal = forall_(apps(R, const(world.ctor_names[s]), const(world.ctor_names[t])), const(FALSE_NAME), name="h")
                pf, _ = search_invariant_proof(client, db, world, s, t, inv_lib, inv_c, allow_reuse=True)
                ok = False
                if pf is not None:
                    res = client.check_decl(prove_decl(f"MG.C3S.{sol_c:04d}", goal, pf), commit=True)
                    if res.get("ok") and not res.get("used_axioms"):
                        sol_c += 1
                        db.record_declaration("theorem", f"MG.C3S.{sol_c-1:04d}", goal, value_ast=pf, used_axioms=[], origin="search")
                        ok = True
                        proved += 1
                fx.append(feats[i])
                fy.append(1.0 if ok else 0.0)
            if do_cli:
                exp = client.export_lean()
                assert exp.get("ok")
                cli_ok, _ = verify_lean_file_cli(exp["source"], lean_backend_dir.resolve())
        return {"proved": proved, "attempted": len(sel), "hit_rate": round(proved / max(1, len(sel)), 4), "cli_ok": cli_ok}, fx, fy

    # Train on 8-state worlds
    for g, ws in enumerate(train_seeds):
        eps = 0.35 - 0.30 * (g / max(1, len(train_seeds) - 1))
        _, fx, fy = _eval_one(ws, 8, g > 0, eps, out_dir / "train" / f"g{g:02d}", False)
        rx.extend(fx)
        ry.extend(fy)
        model.train(rx, ry, epochs=18, lr=0.05, seed=42 + g * 13)

    # Zero-shot frozen eval on out-of-size 16-state worlds: Random vs C3_neural
    r0_list, r1_list = [], []
    wins = losses = 0
    cli_all = True
    for idx, ws in enumerate(eval_seeds_16st):
        do_cli = idx < verify_cli_sample
        a0, _, _ = _eval_one(ws, 16, False, 0.0, out_dir / "eval16" / f"s{ws}" / "random", do_cli)
        a1, _, _ = _eval_one(ws, 16, True, 0.0, out_dir / "eval16" / f"s{ws}" / "C3", do_cli)
        r0_list.append(a0["hit_rate"])
        r1_list.append(a1["hit_rate"])
        if a1["proved"] > a0["proved"]:
            wins += 1
        elif a1["proved"] < a0["proved"]:
            losses += 1
        if do_cli and (a0["cli_ok"] is not True or a1["cli_ok"] is not True):
            cli_all = False

    return {
        "reality": reality,
        "train_worlds_8st": len(train_seeds),
        "eval_worlds_16st": len(eval_seeds_16st),
        "random_16st_hit_rate": round(sum(r0_list) / len(r0_list), 4),
        "C3_neural_16st_hit_rate": round(sum(r1_list) / len(r1_list), 4),
        "wins": wins,
        "losses": losses,
        "ties": len(eval_seeds_16st) - wins - losses,
        "cli_verified_sample": cli_all,
    }


def run_c3_search_guide_benchmark(
    *,
    reality: str = "Reality-B",
    train_seeds: list[int] | None = None,
    eval_seeds: list[int] | None = None,
    eval_num_states: int = 12,
    train_step_budget: int = 3,
    eval_step_budget: int = 4,
    out_dir: Path = ROOT / "runs" / "c3_search_guide_v1",
    verify_cli_sample: int = 5,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    """True Search-Guide C3 Benchmark (NO task cherry-picking!).

    Trains a randomly-initialized PurePythonPolicyMLP on 8-state worlds strictly from
    binary exogenous Lean outcomes (1 = standalone invariant closed within tight budget,
    0 = failed/exceeded). Then freezes weights and evaluates on the EXACT SAME FULL SET
    of Lv3 unreachability tasks in unseen 12-state worlds:
      - ``Random_Order``: solves all Lv3 tasks in shuffled order with ``allow_reuse=True``.
      - ``C3_Neural_Guide``: solves the EXACT SAME full task set ordered by the neural
        guide so foundational invariants are discovered first and composed (``P ∪ Q``)
        to break harder tasks within the same ``eval_step_budget``.
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    tr_seeds = list(range(8000, 8016)) if train_seeds is None else list(train_seeds)
    ev_seeds = list(range(8100, 8112)) if eval_seeds is None else list(eval_seeds)

    model = PurePythonPolicyMLP(seed=42)
    step_model = PurePythonPolicyMLP(in_dim=10, hidden_dim=32, seed=137)
    rx: list[list[float]] = []
    ry: list[float] = []
    sx: list[list[float]] = []
    sy: list[float] = []

    # 1. Train on 8-state worlds:
    #    (a) `model`: which pairs close standalone invariants within tight budget
    #    (b) `step_model`: which frontier counterexamples (cur_set & library-aware 10-dim
    #        features) lead to Lean-verified proofs within budget when inv_library is growing
    for g, ws in enumerate(tr_seeds):
        w_dir = out_dir / "train" / f"g{g:02d}"
        w_dir.mkdir(parents=True, exist_ok=True)
        dbp = w_dir / "knowledge.db"
        if dbp.exists():
            dbp.unlink()
        tables = generate_reality_tables(reality=reality, num_states=8, num_actions=3, seed=ws)
        tr_rng = random.Random(ws * 1009 + g)
        with KnowledgeDB(dbp) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
            assert client.init("F1", classical_axioms=[]).get("ok")
            db.create_run(f"C3G_tr_{ws}", "F1", classical_axioms=[], seed=ws, reward_weights={}, lean_version="4.24.0")
            world = declare_transition_world(client, db, world_id=1, num_states=8, action_tables=tables)
            tasks, _ = build_reality_tasks(
                world, reality=reality, seed=ws * 9973 + 41,
                max_lv1_reach=0, max_lv2_eq_true=0, max_lv2_eq_false=0,
                max_lv3_unreach_true=10, max_lv3_unreach_false=2,
            )
            sol_c = 1
            inv_c = [1]
            # (a) Standalone task-order labels
            for task in tasks:
                assert task.src is not None and task.dst is not None
                inv_lib_empty: list[InventedInvariant] = []
                pf, _ = search_invariant_proof(
                    client, db, world, task.src, task.dst, inv_lib_empty, inv_c,
                    allow_reuse=False, step_budget=train_step_budget,
                )
                ok = False
                if pf is not None:
                    res = client.check_decl(prove_decl(f"MG.GTr.{sol_c:04d}", task.goal, pf), commit=True)
                    if res.get("ok") and not res.get("used_axioms"):
                        sol_c += 1
                        ok = True
                rx.append(extract_pair_structural_features(world, task.src, task.dst))
                ry.append(1.0 if ok else 0.0)

            # (b) Growing-library CEGAR frontier traces (epsilon-greedy / random exploration)
            inv_lib_shared: list[InventedInvariant] = []
            for task in tasks:
                assert task.src is not None and task.dst is not None
                trace: list[list[float]] = []

                def _tr_step_scorer(feat: list[float]) -> float:
                    if g == 0 or tr_rng.random() < 0.35 or len(sx) < 8:
                        return tr_rng.random()
                    return step_model.score_features([feat])[0]

                pf, _ = search_invariant_proof(
                    client, db, world, task.src, task.dst, inv_lib_shared, inv_c,
                    allow_reuse=True, step_budget=train_step_budget,
                    step_scorer=_tr_step_scorer, frontier_trace=trace,
                )
                ok = False
                if pf is not None:
                    res = client.check_decl(prove_decl(f"MG.GTrS.{sol_c:04d}", task.goal, pf), commit=True)
                    if res.get("ok") and not res.get("used_axioms"):
                        sol_c += 1
                        ok = True
                # Step-local exogenous credit assignment: steps near a Lean-accepted
                # closure/composition (within last 2 steps) receive 1.0; steps that
                # led to budget exhaustion or long detours receive 0.0.
                n_tr = len(trace)
                for idx_f, fvec in enumerate(trace):
                    sx.append(fvec)
                    near_win = ok and ((n_tr - idx_f) <= 2)
                    sy.append(1.0 if near_win else 0.0)

        model.train(rx, ry, epochs=18, lr=0.05, seed=42 + g * 17)
        if len(sx) >= 6 and len(set(sy)) >= 2:
            step_model.train(sx, sy, epochs=18, lr=0.05, seed=137 + g * 19)

    # 2. Frozen evaluation on EXACT SAME full Lv3 task sets in unseen worlds
    def _step_scorer(feat: list[float]) -> float:
        return step_model.score_features([feat])[0]

    def _solve_full_set(
        ws: int, mode: str, w_dir: Path, do_cli: bool
    ) -> dict[str, Any]:
        # mode: "random_order" | "task_order_guide" | "full_step_guide"
        w_dir.mkdir(parents=True, exist_ok=True)
        dbp = w_dir / "knowledge.db"
        if dbp.exists():
            dbp.unlink()
        tables = generate_reality_tables(reality=reality, num_states=eval_num_states, num_actions=3, seed=ws)
        with KnowledgeDB(dbp) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
            assert client.init("F1", classical_axioms=[]).get("ok")
            db.create_run(f"C3G_ev_{ws}", "F1", classical_axioms=[], seed=ws, reward_weights={}, lean_version="4.24.0")
            world = declare_transition_world(client, db, world_id=1, num_states=eval_num_states, action_tables=tables)
            tasks, truth = build_reality_tasks(
                world, reality=reality, seed=ws * 9973 + 41,
                max_lv1_reach=0, max_lv2_eq_true=0, max_lv2_eq_false=0,
                max_lv3_unreach_true=12, max_lv3_unreach_false=2,
            )
            # Order the EXACT SAME full task list
            if mode in ("task_order_guide", "full_step_guide"):
                feats = [extract_pair_structural_features(world, t.src or 0, t.dst or 0) for t in tasks]
                scores = model.score_features(feats)
                order = sorted(range(len(tasks)), key=lambda i: scores[i], reverse=True)
                ordered_tasks = [tasks[i] for i in order]
            else:
                rng = random.Random(ws * 31337 + 9)
                ordered_tasks = list(tasks)
                rng.shuffle(ordered_tasks)

            inv_lib: list[InventedInvariant] = []
            inv_c = [1]
            sol_c = 1
            true_total = 0
            true_solved = 0
            false_acc = 0
            composes = 0
            cegar_steps = [0]
            for task in ordered_tasks:
                assert task.src is not None and task.dst is not None
                is_true = truth[task.task_id]
                if is_true:
                    true_total += 1
                pf, method = search_invariant_proof(
                    client, db, world, task.src, task.dst, inv_lib, inv_c,
                    allow_reuse=True,
                    step_budget=eval_step_budget,
                    step_scorer=_step_scorer if mode == "full_step_guide" else None,
                    step_counter=cegar_steps,
                )
                if pf is not None:
                    res = client.check_decl(prove_decl(f"MG.GEv.{sol_c:04d}", task.goal, pf), commit=True)
                    if res.get("ok") and not res.get("used_axioms"):
                        sol_c += 1
                        db.record_declaration("theorem", f"MG.GEv.{sol_c-1:04d}", task.goal, value_ast=pf, used_axioms=[], origin="search")
                        if is_true:
                            true_solved += 1
                            if method == "s2_inv_compose":
                                composes += 1
                        else:
                            false_acc += 1
            cli_ok = None
            if do_cli:
                exp = client.export_lean()
                assert exp.get("ok")
                cli_ok, _ = verify_lean_file_cli(exp["source"], lean_backend_dir.resolve())
            return {
                "true_total": true_total,
                "true_solved": true_solved,
                "solve_rate": round(true_solved / max(1, true_total), 4),
                "false_accepted": false_acc,
                "composes": composes,
                "cegar_steps": cegar_steps[0],
                "invariants": len(inv_lib),
                "cli_ok": cli_ok,
            }

    rand_rates, guide_rates, full_rates = [], [], []
    rand_comp = guide_comp = full_comp = 0
    rand_steps = guide_steps = full_steps = 0
    wins = losses = ties = 0
    full_wins = full_losses = full_ties = 0
    full_vs_task_wins = full_vs_task_losses = full_vs_task_ties = 0
    false_total = 0
    cli_all = True
    for idx, ws in enumerate(ev_seeds):
        do_cli = idx < verify_cli_sample
        r0 = _solve_full_set(ws, "random_order", out_dir / "eval" / f"s{ws}" / "random_order", do_cli)
        r1 = _solve_full_set(ws, "task_order_guide", out_dir / "eval" / f"s{ws}" / "task_order_guide", do_cli)
        r2 = _solve_full_set(ws, "full_step_guide", out_dir / "eval" / f"s{ws}" / "full_step_guide", do_cli)
        rand_rates.append(r0["solve_rate"])
        guide_rates.append(r1["solve_rate"])
        full_rates.append(r2["solve_rate"])
        rand_comp += r0["composes"]
        guide_comp += r1["composes"]
        full_comp += r2["composes"]
        rand_steps += r0["cegar_steps"]
        guide_steps += r1["cegar_steps"]
        full_steps += r2["cegar_steps"]
        false_total += r0["false_accepted"] + r1["false_accepted"] + r2["false_accepted"]
        if r1["true_solved"] > r0["true_solved"]:
            wins += 1
        elif r1["true_solved"] < r0["true_solved"]:
            losses += 1
        else:
            ties += 1
        if r2["true_solved"] > r0["true_solved"]:
            full_wins += 1
        elif r2["true_solved"] < r0["true_solved"]:
            full_losses += 1
        else:
            full_ties += 1
        if r2["true_solved"] > r1["true_solved"]:
            full_vs_task_wins += 1
        elif r2["true_solved"] < r1["true_solved"]:
            full_vs_task_losses += 1
        else:
            full_vs_task_ties += 1
        if do_cli and (r0["cli_ok"] is not True or r1["cli_ok"] is not True or r2["cli_ok"] is not True):
            cli_all = False

    res = {
        "reality": reality,
        "train_worlds_8st": len(tr_seeds),
        "eval_worlds": len(ev_seeds),
        "eval_num_states": eval_num_states,
        "eval_step_budget": eval_step_budget,
        "random_order_solve_rate": round(sum(rand_rates) / len(rand_rates), 4),
        "neural_guide_solve_rate": round(sum(guide_rates) / len(guide_rates), 4),
        "full_step_guide_solve_rate": round(sum(full_rates) / len(full_rates), 4),
        "delta_pt": round((sum(guide_rates) - sum(rand_rates)) / len(rand_rates) * 100.0, 2),
        "full_step_delta_pt": round((sum(full_rates) - sum(rand_rates)) / len(rand_rates) * 100.0, 2),
        "full_vs_task_delta_pt": round((sum(full_rates) - sum(guide_rates)) / len(guide_rates) * 100.0, 2),
        "random_composes": rand_comp,
        "neural_composes": guide_comp,
        "full_step_composes": full_comp,
        "random_cegar_steps": rand_steps,
        "neural_cegar_steps": guide_steps,
        "full_step_cegar_steps": full_steps,
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "full_step_wins": full_wins,
        "full_step_losses": full_losses,
        "full_step_ties": full_ties,
        "full_vs_task_wlt": f"{full_vs_task_wins}W-{full_vs_task_losses}L-{full_vs_task_ties}T",
        "false_accepted": false_total,
        "cli_verified_sample": cli_all,
    }
    (out_dir / "c3_search_guide_summary.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    return res


def run_contrasting_realities_experiment(
    *,
    seeds_per_reality: int = 12,
    num_states: int = 8,
    step_budget: int | None = None,
    train_worlds_c3: int = 20,
    eval_worlds_c3: int = 12,
    out_dir: Path,
    verify_cli: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    realities = ["Reality-A", "Reality-B", "Reality-D"]
    summary: dict[str, Any] = {
        "num_states": num_states,
        "step_budget": max(2, num_states // 2) if step_budget is None else step_budget,
        "invariant_mode": "search",
        "realities": {},
        "c3_zero_shot_16st": {},
    }
    sample_genealogies: dict[str, list[dict[str, Any]]] = {}

    for r_idx, reality in enumerate(realities):
        base = 6000 + r_idx * 200
        seeds = list(range(base, base + seeds_per_reality))
        cond_agg: dict[str, Any] = {}
        for cond in ("C0", "C1", "C2"):
            runs = [
                run_single_reality_world(
                    reality=reality, condition=cond, world_seed=s,
                    num_states=num_states, num_actions=3,
                    out_dir=out_dir / reality / cond / f"s{s}",
                    verify_cli=verify_cli,
                    invariant_mode="search",
                    step_budget=step_budget,
                )
                for s in seeds
            ]
            if cond == "C2":
                sample_genealogies[reality] = runs[0]["genealogy"]
            lv_means = {}
            for lv in ("Lv1_reach", "Lv2_action_eq", "Lv3_unreach"):
                vals = [x["levels"][lv]["true_rate"] for x in runs if x["levels"][lv]["true_rate"] is not None]
                lv_means[lv] = round(sum(vals) / len(vals), 4) if vals else None
            cond_agg[cond] = {
                "worlds": len(runs),
                "levels": lv_means,
                "false_accepted": sum(sum(x["levels"][lv]["false_accepted"] for lv in x["levels"]) for x in runs),
                "mean_action_laws": round(sum(x["num_action_laws_proved"] for x in runs) / len(runs), 2),
                "mean_invariants": round(sum(x["num_invariants_invented"] for x in runs) / len(runs), 2),
                "mean_action_rewrites": round(sum(x["methods"].get("c2_action_rewrite", 0) for x in runs) / len(runs), 2),
                "mean_inv_reuses": round(sum(x["methods"].get("s2_inv_reuse", 0) for x in runs) / len(runs), 2),
                "mean_inv_complements": round(sum(x["methods"].get("s2_inv_complement", 0) for x in runs) / len(runs), 2),
                "mean_inv_composes": round(sum(x["methods"].get("s2_inv_compose", 0) for x in runs) / len(runs), 2),
                "mean_lean_ms": round(sum(x["solve_lean_ms"] for x in runs) / len(runs), 3),
                "mean_mdl_ast": round(sum(x["mdl_ast_nodes"] for x in runs) / len(runs), 1),
                "any_axioms": any(x["any_axioms"] for x in runs),
                "all_cli_verified": all(x["cli_verified"] is True for x in runs) if verify_cli else None,
            }
        summary["realities"][reality] = cond_agg

        # C3: Train on 8st, evaluate zero-shot on out-of-size 16st
        tr_seeds = list(range(7000 + r_idx * 200, 7000 + r_idx * 200 + train_worlds_c3))
        ev_seeds = list(range(7100 + r_idx * 200, 7100 + r_idx * 200 + eval_worlds_c3))
        summary["c3_zero_shot_16st"][reality] = _run_c3_exogenous_neural_for_reality(
            reality=reality, train_seeds=tr_seeds, eval_seeds_16st=ev_seeds,
            out_dir=out_dir / reality / "C3_neural",
            verify_cli_sample=min(5, eval_worlds_c3),
        )

    summary["elapsed_sec"] = round(time.perf_counter() - t0, 2)
    summary["sample_genealogies"] = sample_genealogies
    (out_dir / "contrasting_realities_summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    fmt = lambda x: f"{x*100:.1f}%" if isinstance(x, (int, float)) else "N/A"
    lines = [
        "# MathGenesis Contrasting Realities Report (`Reality-A` vs `Reality-B` vs `Reality-D`)",
        "",
        f"- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain names) | **Elapsed**: `{summary['elapsed_sec']}s`",
        "",
        f"## 1. Ceiling Ladder & Emergence Profile (`C0` / `C1` / `C2`, {num_states}-state worlds, budgeted CEGAR `step_budget={summary['step_budget']}`)",
        "",
        "| Reality | Cond | Lv1 Reach% | Lv2 ActionEq% | Lv3 ∞-Unreach% | Mean ActLaws | ActRewrites | Mean Invs | InvReuses | Mean MDL AST | Lean ms | CLI |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for r in realities:
        for c in ("C0", "C1", "C2"):
            a = summary["realities"][r][c]
            lines.append(
                f"| `{r}` | `{c}` | {fmt(a['levels']['Lv1_reach'])} | {fmt(a['levels']['Lv2_action_eq'])} "
                f"| {fmt(a['levels']['Lv3_unreach'])} | {a['mean_action_laws']:.2f} | {a['mean_action_rewrites']:.2f} "
                f"| {a['mean_invariants']:.2f} | {a['mean_inv_reuses']:.2f} | {a['mean_mdl_ast']:.0f} "
                f"| {a['mean_lean_ms']:.2f} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
            )

    lines.extend([
        "",
        "## 2. Lv4 Zero-Shot Out-of-Size Generalization (`C3` Exogenous Neural: 8-state train -> 16-state eval)",
        "",
        "| Reality | Random 16st Hit% | C3 Neural 16st Hit% | Paired W-L-T | CLI Sample |",
        "|---|---:|---:|---|---|",
    ])
    for r in realities:
        c3 = summary["c3_zero_shot_16st"][r]
        lines.append(
            f"| `{r}` | {c3['random_16st_hit_rate']*100:.1f}% | **{c3['C3_neural_16st_hit_rate']*100:.1f}%** "
            f"| {c3['wins']}W-{c3['losses']}L-{c3['ties']}T | {'PASS' if c3['cli_verified_sample'] else 'FAIL'} |"
        )

    lines.extend(["", "## 3. Sample Discovery Genealogy Timelines (`C2`, first world per reality)", ""])
    for r in realities:
        lines.append(f"### `{r}`")
        for ev in sample_genealogies[r][:10]:
            lines.append(f"- Step {ev['step']} (`{ev['level']}`): **{ev['event']}** — `{ {k: v for k, v in ev.items() if k not in ('step', 'level', 'event')} }`")
        lines.append("")

    (out_dir / "contrasting_realities_report.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Contrasting Grounded Realities comparison.")
    parser.add_argument("--seeds-per-reality", type=int, default=15)
    parser.add_argument("--num-states", type=int, default=8)
    parser.add_argument("--step-budget", type=int, default=None)
    parser.add_argument("--train-worlds-c3", type=int, default=24)
    parser.add_argument("--eval-worlds-c3", type=int, default=15)
    parser.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "contrasting_realities_v2_cegar")
    args = parser.parse_args()
    run_contrasting_realities_experiment(
        seeds_per_reality=args.seeds_per_reality,
        num_states=args.num_states,
        step_budget=args.step_budget,
        train_worlds_c3=args.train_worlds_c3,
        eval_worlds_c3=args.eval_worlds_c3,
        out_dir=args.out_dir,
        verify_cli=True,
    )
    print((args.out_dir / "contrasting_realities_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
