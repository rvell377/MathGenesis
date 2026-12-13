"""Stage 2: Grounded Dynamical Worlds (Discrete State-Transition Systems),
Inductive Reachability (MG.Reach.*), Intermediate Concept (Invariant Predicate)
Invention, and Generic Reachability Induction on Data-Free Foundation-1.

No human mathematical names ("parity", "energy", "orbit") or Nat are used.
Unreachability over arbitrarily many steps (Not (Reach s0 s_bad)) cannot be proved
by bounded step unrolling (B0); it forces the agent to invent an intermediate
predicate ``Inv : S -> Prop``, prove its transition preservation via ``S.rec``,
and apply generic induction via ``Reach.rec``.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import random
from typing import Any

from engine.ast_types import (
    PROP,
    TYPE0,
    Term,
    app,
    apps,
    arrow,
    bvar,
    const,
    define_decl,
    forall_,
    inductive_decl,
    lam,
    prove_decl,
    shift_bvars,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.strict_finite import commit

TRUE_NAME = "MG.F1.True"
TRUE_INTRO = "MG.F1.True.intro"
FALSE_NAME = "MG.F1.False"


@dataclass(frozen=True)
class TransitionWorld:
    """An exogenous discrete dynamical world declared in Lean F1."""

    world_name: str
    num_states: int
    ctor_names: list[str]
    action_names: list[str]
    action_tables: list[tuple[int, ...]]
    reach_name: str
    reach_refl_name: str
    reach_step_names: list[str]


@dataclass(frozen=True)
class GroundedTask:
    """Public grounded task (NO ground-truth label exposed to solver)."""

    task_id: str
    world_name: str
    kind: str  # "reachable" | "unreachable"
    src: int
    dst: int
    goal: Term


@dataclass(frozen=True)
class InventedInvariant:
    """An agent-invented intermediate predicate Inv : S -> Prop and its proved preservation lemmas."""

    inv_name: str
    world_name: str
    mask: tuple[bool, ...]  # True -> MG.F1.True, False -> MG.F1.False
    pres_names: list[str]  # One preservation theorem per action


def declare_transition_world(
    client: KernelClient,
    db: KnowledgeDB,
    *,
    world_id: int,
    num_states: int,
    action_tables: list[tuple[int, ...]],
) -> TransitionWorld:
    """Declare state carrier S, transition actions T_0..T_{k-1}, and inductive Reach relation."""
    w_name = f"MG.World.{world_id:04d}"
    S = const(w_name)
    ctors = [f"{w_name}.s{i}" for i in range(num_states)]
    commit(client, db, inductive_decl(w_name, TYPE0, [(c, S) for c in ctors]), origin="search")

    action_names: list[str] = []
    for a_idx, table in enumerate(action_tables):
        if len(table) != num_states:
            raise ValueError("Action table length must match num_states")
        a_name = f"{w_name}.act{a_idx}"
        minors = [const(ctors[table[i]]) for i in range(num_states)]
        val = lam(S, apps(const(f"{w_name}.rec", [1]), lam(S, S), *minors, bvar(0)))
        commit(client, db, define_decl(a_name, arrow(S, S), val), origin="search")
        action_names.append(a_name)

    r_name = f"MG.Reach.{world_id:04d}"
    R = const(r_name)
    r_ty = arrow(S, arrow(S, PROP))
    refl_name = f"{r_name}.refl"
    r_ctors: list[tuple[str, Term]] = [
        (refl_name, forall_(S, apps(R, bvar(0), bvar(0)), name="x"))
    ]
    step_names: list[str] = []
    for a_idx, a_name in enumerate(action_names):
        s_name = f"{r_name}.step{a_idx}"
        step_names.append(s_name)
        # ∀ (x y : S) (h : R (act x) y), R x y
        s_ty = forall_(
            S,
            forall_(
                S,
                forall_(apps(R, app(const(a_name), bvar(1)), bvar(0)), apps(R, bvar(2), bvar(1)), name="h"),
                name="y",
            ),
            name="x",
        )
        r_ctors.append((s_name, s_ty))

    commit(client, db, inductive_decl(r_name, r_ty, r_ctors), origin="search")
    return TransitionWorld(
        world_name=w_name,
        num_states=num_states,
        ctor_names=ctors,
        action_names=action_names,
        action_tables=action_tables,
        reach_name=r_name,
        reach_refl_name=refl_name,
        reach_step_names=step_names,
    )


def sample_exogenous_world_tables(
    *,
    num_states: int,
    num_actions: int,
    seed: int,
    family: str = "uniform",
) -> list[tuple[int, ...]]:
    """Sample an exogenous discrete dynamical system from one of 3 domain-free families.

    Families:
      - ``uniform``: unconstrained uniform random action maps.
      - ``local_ring``: local-neighborhood transitions on a 1D ring with random barriers/shifts.
      - ``irreversible_sink``: dissipative maps where subsets contract into absorbing attractors.
    """
    rng = random.Random(seed)
    tables: list[tuple[int, ...]] = []
    if family == "uniform":
        for _ in range(num_actions):
            tables.append(tuple(rng.randrange(num_states) for _ in range(num_states)))
    elif family == "local_ring":
        # Random local-step actions with 1-2 random barriers (splitting state space organically)
        barriers = {rng.randrange(num_states) for _ in range(max(1, num_states // 6))}
        for _ in range(num_actions):
            row: list[int] = []
            for s in range(num_states):
                if s in barriers:
                    row.append(s)
                else:
                    delta = rng.choice((-2, -1, 0, 1, 2))
                    nxt = (s + delta) % num_states
                    # Prevent jumping across a barrier directly
                    row.append(s if nxt in barriers and rng.random() < 0.7 else nxt)
            tables.append(tuple(row))
    elif family == "irreversible_sink":
        # Partition into 2-3 random basins with occasional one-way leaks between basins
        n_basins = 2 if num_states < 16 else 3
        basin = [rng.randrange(n_basins) for _ in range(num_states)]
        members = [[s for s in range(num_states) if basin[s] == b] for b in range(n_basins)]
        for _ in range(num_actions):
            row = []
            for s in range(num_states):
                b = basin[s]
                # One-way cascade: higher basin may leak to lower basin, never reverse
                if b > 0 and rng.random() < 0.15 and members[b - 1]:
                    row.append(rng.choice(members[b - 1]))
                else:
                    row.append(rng.choice(members[b]))
            tables.append(tuple(row))
    else:
        raise ValueError(f"Unknown world family: {family}")
    return tables


def build_grounded_world_tasks(
    world: TransitionWorld,
    *,
    seed: int,
    max_reach_tasks: int = 4,
    max_unreach_tasks: int = 6,
) -> tuple[list[GroundedTask], dict[str, bool]]:
    """Build reachability and infinite-step unreachability tasks with private ground truth."""
    rng = random.Random(seed)
    n = world.num_states
    R = const(world.reach_name)

    # Compute exact reachability matrix (evaluator ground truth only!)
    reachable_pairs: list[tuple[int, int]] = []
    unreachable_pairs: list[tuple[int, int]] = []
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
                reachable_pairs.append((s, t))
            else:
                unreachable_pairs.append((s, t))

    rng.shuffle(reachable_pairs)
    rng.shuffle(unreachable_pairs)

    tasks: list[GroundedTask] = []
    truth: dict[str, bool] = {}
    idx = 1

    # Positive reachability tasks
    for s, t in reachable_pairs[:max_reach_tasks]:
        tid = f"{world.world_name}:G{idx:03d}"
        idx += 1
        goal = apps(R, const(world.ctor_names[s]), const(world.ctor_names[t]))
        tasks.append(GroundedTask(tid, world.world_name, "reachable", s, t, goal))
        truth[tid] = True

    # True unreachability tasks: Reach s t -> False
    for s, t in unreachable_pairs[:max_unreach_tasks]:
        tid = f"{world.world_name}:G{idx:03d}"
        idx += 1
        goal = forall_(apps(R, const(world.ctor_names[s]), const(world.ctor_names[t])), const(FALSE_NAME), name="h")
        tasks.append(GroundedTask(tid, world.world_name, "unreachable", s, t, goal))
        truth[tid] = True

    # False unreachability traps (to ensure Lean rejects invalid invariant claims!)
    for s, t in reachable_pairs[max_reach_tasks : max_reach_tasks + 2]:
        tid = f"{world.world_name}:G{idx:03d}"
        idx += 1
        goal = forall_(apps(R, const(world.ctor_names[s]), const(world.ctor_names[t])), const(FALSE_NAME), name="h")
        tasks.append(GroundedTask(tid, world.world_name, "unreachable", s, t, goal))
        truth[tid] = False

    rng.shuffle(tasks)
    return tasks, truth


def prove_reachable_bounded(world: TransitionWorld, src: int, dst: int, *, max_depth: int = 12) -> Term | None:
    """B0 solver: bounded step unrolling for Reach src dst. Cannot prove Not (Reach s0 s_bad)."""
    if src == dst:
        return app(const(world.reach_refl_name), const(world.ctor_names[src]))
    parent: dict[int, tuple[int, int]] = {}  # state -> (prev_state, action_idx)
    q: deque[tuple[int, int]] = deque([(src, 0)])
    visited = {src}
    found = False
    while q:
        u, d = q.popleft()
        if d >= max_depth:
            continue
        for a_idx, tbl in enumerate(world.action_tables):
            v = tbl[u]
            if v not in visited:
                visited.add(v)
                parent[v] = (u, a_idx)
                if v == dst:
                    found = True
                    break
                q.append((v, d + 1))
        if found:
            break
    if not found:
        return None
    # Reconstruct path src -> ... -> dst
    path: list[tuple[int, int]] = []  # (state, action_idx)
    cur = dst
    while cur != src:
        prev, a_idx = parent[cur]
        path.append((prev, a_idx))
        cur = prev
    path.reverse()

    dst_c = const(world.ctor_names[dst])
    pf: Term = app(const(world.reach_refl_name), dst_c)
    for st, a_idx in reversed(path):
        pf = apps(const(world.reach_step_names[a_idx]), const(world.ctor_names[st]), dst_c, pf)
    return pf


def _build_invariant_induction_proof(
    world: TransitionWorld,
    inv: InventedInvariant,
    src: int,
    dst: int,
) -> Term:
    """Prove ``Reach src dst -> False`` via generic ``Reach.rec`` using invented predicate ``Inv``."""
    S = const(world.world_name)
    R = const(world.reach_name)
    Inv = const(inv.inv_name)
    src_c = const(world.ctor_names[src])
    dst_c = const(world.ctor_names[dst])

    # motive: fun (x y : S) (h : R x y) => Inv x -> Inv y
    motive = lam(
        S,
        lam(
            S,
            lam(apps(R, bvar(1), bvar(0)), forall_(app(Inv, bvar(2)), app(Inv, bvar(2)), name="hx"), name="h"),
            name="y",
        ),
        name="x",
    )
    refl_case = lam(S, lam(app(Inv, bvar(0)), bvar(0), name="hx"), name="x")
    step_cases: list[Term] = []
    for a_name, pres_name in zip(world.action_names, inv.pres_names):
        A_c = const(a_name)
        P_c = const(pres_name)
        sc = lam(
            S,
            lam(
                S,
                lam(
                    apps(R, app(A_c, bvar(1)), bvar(0)),
                    lam(
                        forall_(app(Inv, app(A_c, bvar(2))), app(Inv, bvar(2)), name="hx"),
                        lam(app(Inv, bvar(3)), app(bvar(1), apps(P_c, bvar(4), bvar(0))), name="hx"),
                        name="ih",
                    ),
                    name="hsub",
                ),
                name="y",
            ),
            name="x",
        )
        step_cases.append(sc)

    return lam(
        apps(R, src_c, dst_c),
        app(apps(const(f"{world.reach_name}.rec"), motive, refl_case, *step_cases, src_c, dst_c, bvar(0)), const(TRUE_INTRO)),
        name="h",
    )


def _commit_invariant_predicate(
    client: KernelClient,
    db: KnowledgeDB,
    world: TransitionWorld,
    mask: tuple[bool, ...],
    inv_library: list[InventedInvariant],
    inv_counter: list[int],
) -> InventedInvariant:
    """Declare ``Inv : S -> Prop`` and prove action preservation in Lean F1."""
    S = const(world.world_name)
    inv_id = inv_counter[0]
    inv_counter[0] += 1
    inv_name = f"MG.Inv.{inv_id:04d}"
    minors = [const(TRUE_NAME if b else FALSE_NAME) for b in mask]
    inv_val = lam(S, apps(const(f"{world.world_name}.rec", [1]), lam(S, PROP), *minors, bvar(0)))
    commit(client, db, define_decl(inv_name, arrow(S, PROP), inv_val), origin="abstraction")
    Inv = const(inv_name)

    pres_names: list[str] = []
    for a_idx, a_name in enumerate(world.action_names):
        A_c = const(a_name)
        pres_name = f"MG.Pres.{inv_id:04d}_{a_idx}"
        pres_ty = forall_(S, forall_(app(Inv, bvar(0)), app(Inv, app(A_c, bvar(1))), name="hx"), name="x")
        m_pres = lam(S, forall_(app(Inv, bvar(0)), app(Inv, app(A_c, bvar(1))), name="hx"), name="x")
        case_proofs: list[Term] = []
        for i in range(world.num_states):
            ci = const(world.ctor_names[i])
            if mask[i]:
                case_proofs.append(lam(app(Inv, ci), const(TRUE_INTRO), name="_"))
            else:
                tgt_ty = app(Inv, app(A_c, ci))
                case_proofs.append(
                    lam(app(Inv, ci), apps(const("MG.F1.False.rec", [0]), lam(const(FALSE_NAME), tgt_ty, name="_"), bvar(0)), name="hf")
                )
        pres_val = lam(S, apps(const(f"{world.world_name}.rec", [0]), m_pres, *case_proofs, bvar(0)), name="x")
        commit(client, db, prove_decl(pres_name, pres_ty, pres_val), origin="abstraction")
        pres_names.append(pres_name)

    inv_obj = InventedInvariant(inv_name=inv_name, world_name=world.world_name, mask=mask, pres_names=pres_names)
    inv_library.append(inv_obj)
    return inv_obj


def _is_mask_preserved(world: TransitionWorld, mask: tuple[bool, ...]) -> bool:
    for tbl in world.action_tables:
        for u, in_set in enumerate(mask):
            if in_set and not mask[tbl[u]]:
                return False
    return True


def extract_cegar_frontier_features(
    world: TransitionWorld,
    cand_v: int,
    cur_set: set[int],
    same_world_invs: list[InventedInvariant],
    dst: int,
) -> list[float]:
    """Extract state-set & library-aware features for a CEGAR frontier candidate ``cand_v``.

    Strictly bounded local (<= 2-hop) features — NEVER runs full-graph BFS:
      0: direct library composition gain (|Q \\ cur_set| / n) if cand_v in Q
      1: 1-hop library reachability (max |Q \\ cur_set| / n for Q hit in 1 step from cand_v)
      2: 2-hop library reachability (max |Q \\ cur_set| / n for Q hit in 2 steps from cand_v)
      3: fraction of 1-hop transitions from cand_v that stay inside cur_set ∪ {cand_v}
      4: 1-hop fan-out (new states outside cur_set ∪ {cand_v}) normalized by num_actions
      5: 1.0 if cand_v has a self-loop else 0.0
      6: 1.0 if dst is in 1-hop forward neighbors of cand_v else 0.0
      7: 1.0 if dst is in 2-hop forward neighbors of cand_v else 0.0
      8: in-degree of cand_v normalized by (n * k)
      9: |cur_set| / n (progress ratio)
    """
    n = float(max(1, world.num_states))
    k = float(max(1, len(world.action_tables)))
    valid_invs = [inv for inv in same_world_invs if not inv.mask[dst]]

    def _max_gain(states: set[int]) -> float:
        best = 0
        for inv in valid_invs:
            if any(inv.mask[s] for s in states):
                g = sum(1 for i, b in enumerate(inv.mask) if b and i not in cur_set)
                if g > best:
                    best = g
        return best / n

    fwd1 = {tbl[cand_v] for tbl in world.action_tables}
    fwd2 = set(fwd1)
    for u in fwd1:
        for tbl in world.action_tables:
            fwd2.add(tbl[u])

    in_deg = sum(1 for tbl in world.action_tables for x in tbl if x == cand_v)
    expanded = cur_set | {cand_v}
    stay_inside = sum(1 for tbl in world.action_tables if tbl[cand_v] in expanded) / k
    new_out = len(fwd1 - expanded) / k

    return [
        _max_gain({cand_v}),
        _max_gain(fwd1),
        _max_gain(fwd2),
        stay_inside,
        new_out,
        1.0 if cand_v in fwd1 else 0.0,
        1.0 if dst in fwd1 else 0.0,
        1.0 if dst in fwd2 else 0.0,
        in_deg / (n * k),
        len(cur_set) / n,
    ]


def search_invariant_proof(
    client: KernelClient,
    db: KnowledgeDB,
    world: TransitionWorld,
    src: int,
    dst: int,
    inv_library: list[InventedInvariant],
    inv_counter: list[int],
    *,
    allow_reuse: bool = True,
    step_budget: int | None = None,
    step_scorer: Any | None = None,
    step_counter: list[int] | None = None,
    frontier_trace: list[list[float]] | None = None,
) -> tuple[Term | None, str]:
    """Budgeted counterexample-guided grammar search for invariant ``Inv : S -> Prop``.

    Unlike the legacy BFS oracle compiler (``invent_or_reuse_invariant_proof``), this
    function NEVER runs unconstrained full-graph BFS. Under a finite ``step_budget``:
      1. Direct reuse of a verified invariant ``Q`` in ``inv_library`` (if ``allow_reuse``).
      2. Complement reuse ``¬Q`` when preserved (naturally captures reversible orbits).
      3. Zero-step atomic grammar predicates (action fixed-point sets and action images).
      4. Counterexample-guided refinement (CEGAR) from ``{src}``, where each step either
         composes with a library invariant ``P ∪ Q`` (when ``allow_reuse``) or absorbs a
         single counterexample transition (optionally guided by ``step_scorer``), failing
         cleanly with ``budget_exceeded`` if the budget is exhausted.
    """
    n = world.num_states
    budget = max(2, n // 2) if step_budget is None else step_budget
    same_world_invs = [inv for inv in inv_library if inv.world_name == world.world_name]

    # 1) Direct library reuse
    if allow_reuse:
        for inv in same_world_invs:
            if inv.mask[src] and not inv.mask[dst]:
                return _build_invariant_induction_proof(world, inv, src, dst), "s2_inv_reuse"

        # 2) Complement reuse (¬Q): preserved automatically in reversible/partitioned spaces
        for inv in same_world_invs:
            comp_mask = tuple(not b for b in inv.mask)
            if comp_mask[src] and not comp_mask[dst] and _is_mask_preserved(world, comp_mask):
                comp_inv = _commit_invariant_predicate(client, db, world, comp_mask, inv_library, inv_counter)
                return _build_invariant_induction_proof(world, comp_inv, src, dst), "s2_inv_complement"

    # 3) Atomic grammar predicates (fixed points & images of single actions)
    atomic_candidates: list[tuple[bool, ...]] = []
    for tbl in world.action_tables:
        fp_mask = tuple(tbl[i] == i for i in range(n))
        img_set = set(tbl)
        img_mask = tuple(i in img_set for i in range(n))
        atomic_candidates.append(fp_mask)
        atomic_candidates.append(img_mask)

    for mask in atomic_candidates:
        if mask[src] and not mask[dst] and _is_mask_preserved(world, mask):
            inv_obj = _commit_invariant_predicate(client, db, world, mask, inv_library, inv_counter)
            return _build_invariant_induction_proof(world, inv_obj, src, dst), "s2_inv_atomic"

    # 4) Budgeted CEGAR refinement with optional library composition (P ∪ Q) & neural frontier guide
    cur_set: set[int] = {src}
    steps = 0
    used_composition = False

    while True:
        # Collect preservation counterexamples: v = act_a(u) ∉ cur_set for u ∈ cur_set
        frontier: list[int] = []
        seen_f: set[int] = set()
        for u in sorted(cur_set):
            for tbl in world.action_tables:
                v = tbl[u]
                if v not in cur_set and v not in seen_f:
                    seen_f.add(v)
                    frontier.append(v)

        if not frontier:
            mask = tuple(i in cur_set for i in range(n))
            inv_obj = _commit_invariant_predicate(client, db, world, mask, inv_library, inv_counter)
            tag = "s2_inv_compose" if used_composition else "s2_inv_cegar"
            return _build_invariant_induction_proof(world, inv_obj, src, dst), tag

        if dst in frontier:
            return None, "refuted_reachable"

        if steps >= budget:
            return None, "budget_exceeded"

        steps += 1
        if step_counter is not None:
            step_counter[0] += 1

        # Pick which frontier counterexample to resolve next
        if step_scorer is not None and len(frontier) > 1:
            scored: list[tuple[float, int, list[float]]] = []
            for v in frontier:
                feat = extract_cegar_frontier_features(world, v, cur_set, same_world_invs, dst)
                sc = float(step_scorer(feat))
                scored.append((sc, v, feat))
            scored.sort(key=lambda x: x[0], reverse=True)
            counterexample = scored[0][1]
            if frontier_trace is not None:
                frontier_trace.append(scored[0][2])
        else:
            counterexample = frontier[0]
            if frontier_trace is not None and len(frontier) > 1:
                frontier_trace.append(extract_cegar_frontier_features(world, counterexample, cur_set, same_world_invs, dst))

        # If reuse is allowed, try composing with a verified library invariant Q containing counterexample
        composed = False
        if allow_reuse:
            best_q: InventedInvariant | None = None
            best_gain = 0
            for inv in same_world_invs:
                if inv.mask[counterexample] and not inv.mask[dst]:
                    gain = sum(1 for i, b in enumerate(inv.mask) if b and i not in cur_set)
                    if gain > best_gain:
                        best_gain = gain
                        best_q = inv
            if best_q is not None:
                for i, b in enumerate(best_q.mask):
                    if b:
                        cur_set.add(i)
                used_composition = True
                composed = True

        if not composed:
            cur_set.add(counterexample)


def invent_or_reuse_invariant_proof(
    client: KernelClient,
    db: KnowledgeDB,
    world: TransitionWorld,
    src: int,
    dst: int,
    inv_library: list[InventedInvariant],
    inv_counter: list[int],
    *,
    allow_reuse: bool = True,
) -> tuple[Term | None, str]:
    """Legacy BFS-oracle compiler for ``Reach src dst -> False`` (retained for baseline comparison).

    Note: Computes the exact forward-reachable closure via unconstrained Python BFS and
    compiles it into a Lean predicate + ``Reach.rec`` proof. Use ``search_invariant_proof``
    for budgeted grammar/CEGAR discovery without an unconstrained BFS oracle.
    """
    if allow_reuse:
        for inv in inv_library:
            if inv.world_name == world.world_name and inv.mask[src] and not inv.mask[dst]:
                return _build_invariant_induction_proof(world, inv, src, dst), "s2_inv_reuse"

    closed_set = {src}
    q = deque([src])
    while q:
        u = q.popleft()
        for tbl in world.action_tables:
            v = tbl[u]
            if v not in closed_set:
                closed_set.add(v)
                q.append(v)

    if dst in closed_set:
        return None, "none"

    mask = tuple(i in closed_set for i in range(world.num_states))
    inv_obj = _commit_invariant_predicate(client, db, world, mask, inv_library, inv_counter)
    return _build_invariant_induction_proof(world, inv_obj, src, dst), "s2_inv_invent"
