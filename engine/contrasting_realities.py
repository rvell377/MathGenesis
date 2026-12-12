"""Contrasting Grounded Realities (Reality-A / Reality-B / Reality-D) on Foundation-1.

Implements docs/PLAN_CONTRASTING_REALITIES.md:
  - Reality-A (`symmetric_space`): reversible (bijective) moves/flips/rotations on
    discrete spatial orbits (e.g. disconnected 2-layer grid / parity-split space).
  - Reality-B (`dissipative_physics`): irreversible one-way cascades into absorbing
    basins / attractors (conservation / monotonicity pressure).
  - Reality-D (`alien_heterogeneous`): non-standard hybrid dynamics mixing broken
    permutations, asymmetric collapses, and non-local warps.

Every reality exposes the EXACT SAME formal interface (TransitionWorld + Lv1..Lv4
tasks: reachability, action-composition equations, infinite-step unreachability,
and out-of-size generalization). Zero domain names or law templates are passed
to the solver.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from itertools import product
import random
from typing import Any

from engine.ast_types import Term, app, apps, bvar, const, forall_, lam
from engine.grounded_worlds import (
    FALSE_NAME,
    TransitionWorld,
    declare_transition_world,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.strict_finite import EQ, REFL, FiniteCarrier, exhaustive_proof


@dataclass(frozen=True)
class RealityTask:
    """Unified public task across Lv1 (reach), Lv2 (action_eq), Lv3 (unreach)."""

    task_id: str
    world_name: str
    reality: str
    level: str  # "Lv1_reach" | "Lv2_action_eq" | "Lv3_unreach"
    goal: Term
    src: int | None = None
    dst: int | None = None
    lhs_seq: tuple[int, ...] = ()  # action indices applied innermost-first: act_{seq[-1]}(...(act_{seq[0]} x))
    rhs_seq: tuple[int, ...] = ()


def generate_reality_tables(
    *,
    reality: str,
    num_states: int,
    num_actions: int = 3,
    seed: int = 0,
) -> list[tuple[int, ...]]:
    """Generate exogenous action tables for Reality-A, Reality-B, or Reality-D."""
    rng = random.Random(seed)
    tables: list[tuple[int, ...]] = []

    if reality == "Reality-A":
        # Symmetric / Reversible discrete space:
        # Split into 2 equal spatial components (even/odd parity or 2 disjoint layers)
        # with bijective moves: cyclic shifts, reflections (involutions), and layer-preserving rotations.
        half = num_states // 2
        # Randomize state labels so the solver cannot guess parity from constructor index!
        perm_labels = list(range(num_states))
        rng.shuffle(perm_labels)
        comp0 = perm_labels[:half]
        comp1 = perm_labels[half:]

        def _make_bijection(mode: int) -> tuple[int, ...]:
            mapping = [0] * num_states
            for comp in (comp0, comp1):
                m = len(comp)
                if m == 0:
                    continue
                if mode == 0:
                    # Cyclic shift +1
                    for i in range(m):
                        mapping[comp[i]] = comp[(i + 1) % m]
                elif mode == 1:
                    # Reflection (involution: f(f(x)) = x)
                    for i in range(m):
                        mapping[comp[i]] = comp[(m - 1 - i) % m]
                else:
                    # Cyclic shift -1 (inverse of mode 0!) or +2
                    step = -1 if m >= 3 else 1
                    for i in range(m):
                        mapping[comp[i]] = comp[(i + step) % m]
            return tuple(mapping)

        for a in range(num_actions):
            tables.append(_make_bijection(a % 3))

    elif reality == "Reality-B":
        # Dissipative / Conservation physics:
        # Random partition into 3 energy levels (high -> mid -> low);
        # actions strictly preserve or decrease level (one-way dissipation + idempotent sinks).
        levels = [rng.randrange(3) for _ in range(num_states)]
        # Guarantee each level has at least 1 state
        for lv in range(min(3, num_states)):
            levels[lv] = lv
        rng.shuffle(levels)
        by_lv = [[s for s in range(num_states) if levels[s] == lv] for lv in range(3)]
        sinks = [rng.choice(by_lv[lv]) for lv in range(3)]

        for a in range(num_actions):
            row = [0] * num_states
            for s in range(num_states):
                lv = levels[s]
                if a == 0:
                    # Local projection toward basin sink (often idempotent!)
                    row[s] = sinks[lv] if rng.random() < 0.65 else rng.choice(by_lv[lv])
                elif lv > 0 and rng.random() < 0.30:
                    # One-way dissipation to lower level (never rises back!)
                    row[s] = rng.choice(by_lv[lv - 1])
                else:
                    row[s] = rng.choice(by_lv[lv])
            tables.append(tuple(row))

    elif reality == "Reality-D":
        # Alien / Non-standard heterogeneous dynamics:
        # Mixes a partial broken permutation, a non-local asymmetric warp, and a skewed collapse.
        for a in range(num_actions):
            if a == 0:
                # Broken cycle with 2 asymmetric shortcuts
                p = list(range(num_states))
                rng.shuffle(p)
                row = [0] * num_states
                for i in range(num_states):
                    row[p[i]] = p[(i + 1) % num_states]
                # Break 2 edges into asymmetric merges
                for _ in range(max(1, num_states // 4)):
                    u = rng.randrange(num_states)
                    v = rng.randrange(num_states)
                    row[u] = v
                tables.append(tuple(row))
            else:
                tables.append(tuple(rng.randrange(num_states) for _ in range(num_states)))
    else:
        raise ValueError(f"Unknown reality: {reality}")

    return tables


def _compose_action_term(world: TransitionWorld, seq: tuple[int, ...], var: Term) -> Term:
    cur = var
    for a_idx in seq:
        cur = app(const(world.action_names[a_idx]), cur)
    return cur


def _eval_action_seq(world: TransitionWorld, seq: tuple[int, ...], state: int) -> int:
    cur = state
    for a_idx in seq:
        cur = world.action_tables[a_idx][cur]
    return cur


def build_reality_tasks(
    world: TransitionWorld,
    *,
    reality: str,
    seed: int,
    max_lv1_reach: int = 4,
    max_lv2_eq_true: int = 6,
    max_lv2_eq_false: int = 2,
    max_lv3_unreach_true: int = 8,
    max_lv3_unreach_false: int = 2,
) -> tuple[list[RealityTask], dict[str, bool]]:
    """Build Lv1 (reach), Lv2 (action composition eq), and Lv3 (∞-step unreach) tasks."""
    rng = random.Random(seed)
    n = world.num_states
    k = len(world.action_tables)
    S = const(world.world_name)
    R = const(world.reach_name)

    tasks: list[RealityTask] = []
    truth: dict[str, bool] = {}
    tid_n = 1

    # --- Lv1 & Lv3: Reachability matrix (private to evaluator!) ---
    reach_pairs: list[tuple[int, int]] = []
    unreach_pairs: list[tuple[int, int]] = []
    for s in range(n):
        seen = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for tbl in world.action_tables:
                v = tbl[u]
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        for t in range(n):
            if s == t:
                continue
            if t in seen:
                reach_pairs.append((s, t))
            else:
                unreach_pairs.append((s, t))

    rng.shuffle(reach_pairs)
    rng.shuffle(unreach_pairs)

    for s, t in reach_pairs[:max_lv1_reach]:
        tid = f"{world.world_name}:L1_{tid_n:03d}"
        tid_n += 1
        goal = apps(R, const(world.ctor_names[s]), const(world.ctor_names[t]))
        tasks.append(RealityTask(tid, world.world_name, reality, "Lv1_reach", goal, src=s, dst=t))
        truth[tid] = True

    for s, t in unreach_pairs[:max_lv3_unreach_true]:
        tid = f"{world.world_name}:L3_{tid_n:03d}"
        tid_n += 1
        goal = forall_(apps(R, const(world.ctor_names[s]), const(world.ctor_names[t])), const(FALSE_NAME), name="h")
        tasks.append(RealityTask(tid, world.world_name, reality, "Lv3_unreach", goal, src=s, dst=t))
        truth[tid] = True

    for s, t in reach_pairs[max_lv1_reach : max_lv1_reach + max_lv3_unreach_false]:
        tid = f"{world.world_name}:L3_{tid_n:03d}"
        tid_n += 1
        goal = forall_(apps(R, const(world.ctor_names[s]), const(world.ctor_names[t])), const(FALSE_NAME), name="h")
        tasks.append(RealityTask(tid, world.world_name, reality, "Lv3_unreach", goal, src=s, dst=t))
        truth[tid] = False

    # --- Lv2: Action-composition equations ∀ x : S, seq1(x) = seq2(x) (len 0..3) ---
    seqs: list[tuple[int, ...]] = [()]
    for length in (1, 2, 3):
        for comb in product(range(k), repeat=length):
            seqs.append(comb)

    sig_map: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    seq_sigs: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for sq in seqs:
        sig = tuple(_eval_action_seq(world, sq, st) for st in range(n))
        sig_map.setdefault(sig, []).append(sq)
        seq_sigs.append((sq, sig))

    true_eq_pairs: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for grp in sig_map.values():
        if len(grp) >= 2:
            # Prefer shortest representative on RHS, non-trivial compositions on LHS
            grp_sorted = sorted(grp, key=lambda s: (len(s), s))
            base = grp_sorted[0]
            for other in grp_sorted[1:]:
                if len(other) >= 2:
                    true_eq_pairs.append((other, base))
    rng.shuffle(true_eq_pairs)

    for lhs_s, rhs_s in true_eq_pairs[:max_lv2_eq_true]:
        tid = f"{world.world_name}:L2_{tid_n:03d}"
        tid_n += 1
        lhs_t = _compose_action_term(world, lhs_s, bvar(0))
        rhs_t = _compose_action_term(world, rhs_s, bvar(0))
        goal = forall_(S, apps(const(EQ, [1]), S, lhs_t, rhs_t), name="x")
        tasks.append(RealityTask(tid, world.world_name, reality, "Lv2_action_eq", goal, lhs_seq=lhs_s, rhs_seq=rhs_s))
        truth[tid] = True

    # False action-equation traps
    rng.shuffle(seq_sigs)
    false_added = 0
    for i in range(min(len(seq_sigs), 20)):
        if false_added >= max_lv2_eq_false:
            break
        for j in range(i + 1, min(len(seq_sigs), 20)):
            if false_added >= max_lv2_eq_false:
                break
            sq1, sg1 = seq_sigs[i]
            sq2, sg2 = seq_sigs[j]
            if sg1 != sg2 and len(sq1) >= 1 and len(sq2) >= 1:
                tid = f"{world.world_name}:L2_{tid_n:03d}"
                tid_n += 1
                lhs_t = _compose_action_term(world, sq1, bvar(0))
                rhs_t = _compose_action_term(world, sq2, bvar(0))
                goal = forall_(S, apps(const(EQ, [1]), S, lhs_t, rhs_t), name="x")
                tasks.append(RealityTask(tid, world.world_name, reality, "Lv2_action_eq", goal, lhs_seq=sq1, rhs_seq=sq2))
                truth[tid] = False
                false_added += 1

    return tasks, truth


def prove_action_eq_exhaustive(world: TransitionWorld, goal: Term) -> Term:
    """Prove ``∀ x : S, seq1(x) = seq2(x)`` by finite case split on S.rec.{0}."""
    carrier = FiniteCarrier(world.world_name, list(world.ctor_names))
    return exhaustive_proof(goal, carrier)
