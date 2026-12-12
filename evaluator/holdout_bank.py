"""Holdout Task Bank & Isomorphism Deduplication for H1 Evaluation.

Strictly isolated in ``evaluator/``:
  - Canonicalizes finite function tables modulo full carrier permutations S_n so
    isomorphic operations never leak across exploration and holdout splits.
  - Builds 3 independent holdout splits (RESEARCH_PROTOCOL.md Section 5):
      1. ``unseen_props``: unseen equations on known exploration operations
      2. ``unseen_ops``: equations on non-isomorphic unseen operations (same sizes 2..3)
      3. ``out_of_size``: equations on unseen operations of larger cardinality (e.g. n=4)
  - Computes ground-truth labels via exhaustive finite evaluation ONLY for offline
    scoring; public ``HoldoutTask`` payloads handed to solvers never contain labels.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations, product
import random
from typing import Any

from engine.ast_types import Term, apps, bvar, const, forall_
from engine.strict_finite import EQ, FiniteCarrier, TableOperation, essential_arguments, evaluate
from engine.structural_search import key, terms


def canonical_table(table: tuple[int, ...], n: int, arity: int) -> tuple[int, ...]:
    """Return lexicographically minimal conjugate table under all permutations of {0..n-1}."""
    best: tuple[int, ...] | None = None
    for perm in permutations(range(n)):
        inv = [0] * n
        for i, p in enumerate(perm):
            inv[p] = i
        if arity == 1:
            cand = tuple(inv[table[perm[x]]] for x in range(n))
        elif arity == 2:
            cand = tuple(
                inv[table[perm[x] * n + perm[y]]]
                for x in range(n)
                for y in range(n)
            )
        else:
            raise ValueError(f"Unsupported arity for canonical_table: {arity}")
        if best is None or cand < best:
            best = cand
    assert best is not None
    return best


def _extract_eq_parts(goal: Term) -> tuple[int, Term, Term] | None:
    nv = 0
    cur = goal
    while cur.get("tag") == "forall":
        nv += 1
        cur = cur["body"]
    if cur.get("tag") != "app":
        return None
    rhs = cur["arg"]
    cur = cur["fn"]
    if cur.get("tag") != "app":
        return None
    lhs = cur["arg"]
    cur = cur["fn"]
    if cur.get("tag") != "app":
        return None
    head = cur["fn"]
    if head.get("tag") == "const" and head["name"] == EQ:
        return nv, lhs, rhs
    return None


def _used_bvars(term: Term) -> set[int]:
    out: set[int] = set()

    def _walk(node: Term, depth: int) -> None:
        tag = node["tag"]
        if tag == "bvar":
            if node["idx"] >= depth:
                out.add(node["idx"] - depth)
        elif tag == "app":
            _walk(node["fn"], depth)
            _walk(node["arg"], depth)
        elif tag in ("lam", "forall"):
            _walk(node["binderType"], depth)
            _walk(node["body"], depth + 1)

    _walk(term, 0)
    return out


def canonical_equation_key(goal: Term) -> str:
    """Alpha-invariant, symmetry-invariant (lhs=rhs == rhs=lhs) key for an equational goal."""
    parts = _extract_eq_parts(goal)
    if parts is None:
        return key(goal)
    nv, lhs, rhs = parts
    kl, kr = key(lhs), key(rhs)
    pair = (kl, kr) if kl <= kr else (kr, kl)
    return f"eq:v{nv}:{pair[0]}=={pair[1]}"


def has_unused_variable(goal: Term) -> bool:
    parts = _extract_eq_parts(goal)
    if parts is None:
        return False
    nv, lhs, rhs = parts
    used = _used_bvars(lhs) | _used_bvars(rhs)
    return len(used) < nv


@dataclass(frozen=True)
class HoldoutOpSpec:
    """An unseen finite operation specification (to be declared in the solver's kernel)."""

    op_id: str
    carrier_size: int
    arity: int
    table: tuple[int, ...]
    canonical_sig: tuple[int, ...]


@dataclass(frozen=True)
class HoldoutTask:
    """Public task handed to B0/B1/B2 solvers (NO ground-truth label!)."""

    task_id: str
    split: str  # "unseen_props" | "unseen_ops" | "out_of_size"
    carrier_name: str
    carrier_size: int
    op_name: str
    op_arity: int
    num_vars: int
    goal: Term
    eq_key: str
    unused_var: bool


@dataclass(frozen=True)
class HoldoutBank:
    """Complete holdout suite: public tasks + private ground-truth map for evaluator only."""

    unseen_ops: list[HoldoutOpSpec]
    out_of_size_ops: list[HoldoutOpSpec]
    tasks: list[HoldoutTask]
    ground_truth: dict[str, bool]  # task_id -> True iff equation holds on all assignments
    exploration_canonical_ops: set[tuple[int, int, tuple[int, ...]]]


def _sample_disjoint_ops(
    n: int,
    arity: int,
    count: int,
    *,
    rng: random.Random,
    forbidden: set[tuple[int, int, tuple[int, ...]]],
    candidate_budget: int = 256,
    prefix: str = "MG.HoldOp",
    start_idx: int = 1,
) -> list[HoldoutOpSpec]:
    cells = n ** arity
    space = n ** cells
    ranks: list[int] = []
    seen_ranks: set[int] = set()
    budget = min(space, candidate_budget)
    while len(ranks) < budget:
        r = rng.randrange(space)
        if r not in seen_ranks:
            seen_ranks.add(r)
            ranks.append(r)

    chosen: list[HoldoutOpSpec] = []
    local_canon: set[tuple[int, int, tuple[int, ...]]] = set()
    for rank in ranks:
        digits = []
        tmp = rank
        for _ in range(cells):
            digits.append(tmp % n)
            tmp //= n
        table = tuple(digits)
        if not essential_arguments(table, n, arity):
            continue
        if arity == 1 and table == tuple(range(n)):
            continue
        ct = canonical_table(table, n, arity)
        full_sig = (n, arity, ct)
        if full_sig in forbidden or full_sig in local_canon:
            continue
        local_canon.add(full_sig)
        op_id = f"{prefix}.{start_idx + len(chosen):04d}"
        chosen.append(HoldoutOpSpec(op_id=op_id, carrier_size=n, arity=arity, table=table, canonical_sig=ct))
        if len(chosen) >= count:
            break
    return chosen


def _generate_candidate_tasks_for_op(
    *,
    split: str,
    carrier: FiniteCarrier,
    op: TableOperation,
    var_counts: list[int],
    max_term_size: int,
    max_terms_per_v: int,
    max_true: int,
    max_false: int,
    excluded_keys: set[str],
    rng: random.Random,
    task_counter: list[int],
) -> tuple[list[HoldoutTask], dict[str, bool]]:
    """Build balanced true/false holdout equation tasks without leaking ground-truth into HoldoutTask."""
    T = const(carrier.name)
    n = len(carrier.constructors)
    true_tasks: list[HoldoutTask] = []
    false_tasks: list[HoldoutTask] = []
    truth: dict[str, bool] = {}
    local_keys: set[str] = set()

    for nv in var_counts:
        per_v_true_cap = max(1, (max_true + len(var_counts) - 1) // len(var_counts))
        per_v_false_cap = max(1, (max_false + len(var_counts) - 1) // len(var_counts))
        v_true_added = 0
        v_false_added = 0
        cand_terms = terms([bvar(i) for i in range(nv)], [(const(op.name), op.arity)], max_size=max_term_size, max_terms=max_terms_per_v)
        assignments = list(product(range(n), repeat=nv))
        sigs: list[tuple[int, ...]] = [
            tuple(evaluate(t, xs, carrier, {op.name: op}) for xs in assignments)
            for t in cand_terms
        ]
        # True pairs: distinct terms with identical truth-table signature
        buckets: dict[tuple[int, ...], list[Term]] = {}
        for t, s in zip(cand_terms, sigs):
            buckets.setdefault(s, []).append(t)

        true_pairs: list[tuple[Term, Term]] = []
        for group in buckets.values():
            if len(group) >= 2:
                base = group[0]
                for other in group[1:]:
                    true_pairs.append((other, base))
        rng.shuffle(true_pairs)

        for lhs, rhs in true_pairs:
            if len(true_tasks) >= max_true or v_true_added >= per_v_true_cap:
                break
            goal = apps(const(EQ, [1]), T, lhs, rhs)
            for _ in range(nv):
                goal = forall_(T, goal)
            ek = canonical_equation_key(goal)
            if ek in excluded_keys or ek in local_keys:
                continue
            local_keys.add(ek)
            tid = f"T{task_counter[0]:05d}"
            task_counter[0] += 1
            true_tasks.append(
                HoldoutTask(tid, split, carrier.name, n, op.name, op.arity, nv, goal, ek, has_unused_variable(goal))
            )
            truth[tid] = True
            v_true_added += 1

        # False pairs: terms with different signatures (to verify zero false acceptances!)
        if len(false_tasks) < max_false and v_false_added < per_v_false_cap and len(cand_terms) >= 2:
            indices = list(range(len(cand_terms)))
            rng.shuffle(indices)
            for idx_i in range(min(len(indices), 25)):
                if len(false_tasks) >= max_false or v_false_added >= per_v_false_cap:
                    break
                i = indices[idx_i]
                for idx_j in range(idx_i + 1, min(len(indices), 25)):
                    if len(false_tasks) >= max_false or v_false_added >= per_v_false_cap:
                        break
                    j = indices[idx_j]
                    if sigs[i] == sigs[j]:
                        continue
                    goal = apps(const(EQ, [1]), T, cand_terms[i], cand_terms[j])
                    for _ in range(nv):
                        goal = forall_(T, goal)
                    ek = canonical_equation_key(goal)
                    if ek in excluded_keys or ek in local_keys:
                        continue
                    local_keys.add(ek)
                    tid = f"T{task_counter[0]:05d}"
                    task_counter[0] += 1
                    false_tasks.append(
                        HoldoutTask(tid, split, carrier.name, n, op.name, op.arity, nv, goal, ek, has_unused_variable(goal))
                    )
                    truth[tid] = False
                    v_false_added += 1

    combined = true_tasks + false_tasks
    rng.shuffle(combined)
    return combined, truth


def build_holdout_bank(
    *,
    exploration_carriers: list[FiniteCarrier],
    exploration_ops: list[tuple[FiniteCarrier, TableOperation]],
    exploration_proved_goals: list[Term],
    holdout_seed: int,
    unseen_ops_per_size: int = 3,
    out_of_size_card: int = 4,
    out_of_size_ops_count: int = 4,
    max_true_per_op: int = 4,
    max_false_per_op: int = 2,
    out_of_size_carrier_name: str = "MG.Type.0003",
) -> HoldoutBank:
    """Build an isomorphism-disjoint holdout bank across all 3 evaluation splits."""
    rng = random.Random(holdout_seed)
    exp_canon: set[tuple[int, int, tuple[int, ...]]] = set()
    for carrier, op in exploration_ops:
        n = len(carrier.constructors)
        exp_canon.add((n, op.arity, canonical_table(op.table, n, op.arity)))
    forbidden_canon = set(exp_canon)

    excluded_keys = {canonical_equation_key(g) for g in exploration_proved_goals}
    all_tasks: list[HoldoutTask] = []
    all_truth: dict[str, bool] = {}
    counter = [1]

    # Split 1: Unseen propositions on known exploration ops (larger term size / up to 3 vars)
    for carrier, op in exploration_ops:
        var_cs = [1, 2] if op.arity == 1 else [2, 3]
        ts, tr = _generate_candidate_tasks_for_op(
            split="unseen_props",
            carrier=carrier,
            op=op,
            var_counts=var_cs,
            max_term_size=6,
            max_terms_per_v=80,
            max_true=max_true_per_op,
            max_false=max_false_per_op,
            excluded_keys=excluded_keys,
            rng=rng,
            task_counter=counter,
        )
        all_tasks.extend(ts)
        all_truth.update(tr)

    # Split 2: Unseen non-isomorphic operations on same exploration carrier sizes
    unseen_op_specs: list[HoldoutOpSpec] = []
    next_op_idx = 1
    for carrier in exploration_carriers:
        n = len(carrier.constructors)
        for arity in (1, 2):
            sampled = _sample_disjoint_ops(
                n, arity, unseen_ops_per_size,
                rng=rng, forbidden=forbidden_canon, candidate_budget=256,
                prefix="MG.HoldOp", start_idx=next_op_idx,
            )
            next_op_idx += len(sampled)
            unseen_op_specs.extend(sampled)
            for spec in sampled:
                forbidden_canon.add((n, arity, spec.canonical_sig))
                op_obj = TableOperation(spec.op_id, arity, spec.table)
                var_cs = [1, 2] if arity == 1 else [2, 3]
                ts, tr = _generate_candidate_tasks_for_op(
                    split="unseen_ops",
                    carrier=carrier,
                    op=op_obj,
                    var_counts=var_cs,
                    max_term_size=5,
                    max_terms_per_v=60,
                    max_true=max_true_per_op,
                    max_false=max_false_per_op,
                    excluded_keys=set(),
                    rng=rng,
                    task_counter=counter,
                )
                all_tasks.extend(ts)
                all_truth.update(tr)

    # Split 3: Out-of-size finite carrier (e.g. n = 4, up to 3 variables -> 4^3 = 64 cases!)
    oos_carrier = FiniteCarrier(
        out_of_size_carrier_name,
        [f"{out_of_size_carrier_name}.c{i}" for i in range(out_of_size_card)],
    )
    oos_specs: list[HoldoutOpSpec] = []
    for arity in (1, 2):
        sampled = _sample_disjoint_ops(
            out_of_size_card, arity, out_of_size_ops_count,
            rng=rng, forbidden=forbidden_canon, candidate_budget=512,
            prefix="MG.OOSOp", start_idx=next_op_idx,
        )
        next_op_idx += len(sampled)
        oos_specs.extend(sampled)
        for spec in sampled:
            op_obj = TableOperation(spec.op_id, arity, spec.table)
            var_cs = [1, 2] if arity == 1 else [2, 3]
            ts, tr = _generate_candidate_tasks_for_op(
                split="out_of_size",
                carrier=oos_carrier,
                op=op_obj,
                var_counts=var_cs,
                max_term_size=5,
                max_terms_per_v=50,
                max_true=max_true_per_op,
                max_false=max_false_per_op,
                excluded_keys=set(),
                rng=rng,
                task_counter=counter,
            )
            all_tasks.extend(ts)
            all_truth.update(tr)

    return HoldoutBank(
        unseen_ops=unseen_op_specs,
        out_of_size_ops=oos_specs,
        tasks=all_tasks,
        ground_truth=all_truth,
        exploration_canonical_ops=exp_canon,
    )
