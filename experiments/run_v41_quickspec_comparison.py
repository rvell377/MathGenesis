"""MathGenesis v4.1 Fix 5: Direct Head-to-Head Comparison Against a Faithful
QuickSpec 2 / Hipster-Style Theory Exploration Baseline across 18 Schemas
(6 Standard + 12 Developer-Isolated Unknown Hash-Generated Schemas) under
3 Matched Wall-Clock Budgets (5s, 15s, 30s per schema).

Directly addresses v4.0 External Review §6 ("先行研究と同等条件での比較") and
§9 ("人間が知らない数学的世界での探索"):
  1. 18 Infinite Inductive Schemas:
     - 6 Standard Reality-C Schemas:
       (0,1), (0,2), (0,1,1), (0,1,2), (0,2,2), (0,1,1,1)
     - 12 Developer-Isolated Unknown Schemas deterministically generated from
       sha256("v41_developer_isolated_unknown_worlds_2026:<counter>") with
       2..5 constructors, arities in {0, 1, 2, 3}, >=1 nullary and >=1 recursive,
       strictly disjoint from the 6 standard schemas.
  2. Exact Shared Environment (Same Carriers, Same Synthesized Ops, Same
     zero-axiom Lean 4.24.0 F1 Kernel, Pre-Registered Frozen Held-Out Bank):
     - For each schema, synthesize unary/binary recursive ops once and freeze
       a held-out bank of complex valid equations (size 6-11, up to 25/schema)
       BEFORE running any system.
  3. Three Systems under Matched Wall-Clock Budgets (5s, 15s, 30s):
     - QuickSpec_Hipster_Baseline:
       Faithful QuickSpec 2 bottom-up term enumeration with observational
       equivalence-class pruning + congruence redundancy filtering + Hipster
       routine structural induction (T.rec.{0}) & proved-lemma rewriting.
       NO impasse subgoal lemma invention, NO generalization, NO concept phi.
     - MathGenesis_v3_Gen:
       Same candidate stream + structural induction + proved-lemma rewriting +
       impasse-driven subgoal lemma invention + common-subterm generalization (R2b).
       NO v4.0 concept invention.
     - MathGenesis_v4_Concept:
       MathGenesis_v3_Gen + v4.0 autonomous behavioral invariant-map concept
       invention (phi, Ker, factorization, congruence, induction-free rewriting),
       with concept invention time billed strictly inside the same wall-clock budget.
  4. Independent Lean 4.24.0 CLI Re-Verification:
     - 100% of exported Lean files (all 18 schemas x 3 systems) re-verified by
       separate `lean` CLI with `used_axioms == []` and `false_accepted == 0`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import tempfile
import time
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, app, apps, arrow, bvar, const, define_decl, lam, prove_decl
from engine.concept_invention import (
    HeldOutEquation,
    InventedConcept,
    detect_behavioral_partition,
    formalize_and_prove_concept,
    generate_heldout_equations,
    prove_by_concept_rewriting,
)
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    SymTerm,
    _build_eq_goal_ast,
    _generalize_common_subterms,
    _normalize_subgoal,
    _sym_reduce,
    _sym_size,
    _sym_subst,
    _sym_vars,
    declare_infinite_schema,
    enumerate_closed_samples,
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.strict_finite import commit


STANDARD_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 2),
    (0, 1, 1),
    (0, 1, 2),
    (0, 2, 2),
    (0, 1, 1, 1),
]

UNKNOWN_SEED = "v41_developer_isolated_unknown_worlds_2026"

SYSTEM_NAMES: tuple[str, ...] = (
    "QuickSpec_Hipster_Baseline",
    "MathGenesis_v3_Gen",
    "MathGenesis_v4_Concept",
)


def generate_unknown_schemas(count: int = 12) -> list[tuple[int, ...]]:
    """Deterministically generate ``count`` developer-isolated unknown schemas."""
    std_set = set(STANDARD_SCHEMAS)
    unknown: list[tuple[int, ...]] = []
    counter = 0
    while len(unknown) < count:
        h = hashlib.sha256(f"{UNKNOWN_SEED}:{counter}".encode("utf-8")).digest()
        counter += 1
        n_ctors = 2 + (h[0] % 4)  # 2..5 constructors
        arities = tuple(sorted(h[1 + i] % 4 for i in range(n_ctors)))  # in {0,1,2,3}
        if 0 not in arities or not any(a >= 1 for a in arities):
            continue
        if arities in std_set or arities in unknown:
            continue
        unknown.append(arities)
    return unknown


def _sym_op_names(t: SymTerm) -> set[str]:
    out: set[str] = set()
    if t[0] == "var":
        return out
    if t[0] == "op":
        out.add(t[1])
    for a in t[2]:
        out.update(_sym_op_names(a))
    return out


def _filter_relevant_lemmas(
    lemmas: list[ProvedEquation],
    lhs: SymTerm,
    rhs: SymTerm,
) -> list[ProvedEquation]:
    target_ops = _sym_op_names(lhs) | _sym_op_names(rhs)
    if not target_ops:
        return lemmas[:32]
    relevant: list[ProvedEquation] = []
    for lem in lemmas:
        l_ops = _sym_op_names(lem.lhs_sym) | _sym_op_names(lem.rhs_sym)
        if l_ops <= target_ops:
            relevant.append(lem)
    return relevant


def _replay_ops_in_fresh_kernel(
    client: KernelClient,
    db: KnowledgeDB,
    schema_name: str,
    arity_sig: tuple[int, ...],
    ops_template: list[RecursiveOp],
) -> tuple[InfiniteSchema, list[RecursiveOp]]:
    """Declare the exact same schema and ops in a fresh Lean F1 kernel."""
    schema = declare_infinite_schema(client, db, name=schema_name, arity_sig=arity_sig)
    T = const(schema.name)
    replayed: list[RecursiveOp] = []
    for op in ops_template:
        op_type = arrow(T, T) if op.arity == 1 else arrow(T, arrow(T, T))
        commit(client, db, define_decl(op.name, op_type, op.decl_value), origin="search")
        replayed.append(op)
    return schema, replayed


def build_frozen_heldout_bank(
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    *,
    max_per_schema: int = 25,
    min_total_size: int = 6,
    max_total_size: int = 11,
) -> list[HeldOutEquation]:
    """Build a frozen, pre-registered held-out bank of complex valid equations
    (size 6-11, up to 25 per schema) round-robin across the schema's binary ops.
    """
    bops = [o for o in ops if o.arity == 2]
    per_op_pools: list[list[HeldOutEquation]] = []
    for op in bops:
        eqs = generate_heldout_equations(
            schema,
            op,
            min_total_size=min_total_size,
            max_total_size=max_total_size,
            max_term_size=7,
            max_equations=15,
        )
        per_op_pools.append(eqs)

    bank: list[HeldOutEquation] = []
    seen: set[tuple[int, SymTerm, SymTerm]] = set()
    idx = 0
    while len(bank) < max_per_schema:
        added_any = False
        for pool in per_op_pools:
            if idx < len(pool):
                eq = pool[idx]
                k1 = (eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                k2 = (eq.num_vars, eq.rhs_sym, eq.lhs_sym)
                if k1 not in seen and k2 not in seen:
                    seen.add(k1)
                    bank.append(eq)
                    added_any = True
                    if len(bank) >= max_per_schema:
                        break
        if not added_any:
            break
        idx += 1
    return bank


# ---------------------------------------------------------------------------
# Faithful QuickSpec 2 Bottom-Up Equivalence-Class Term Generator
# ---------------------------------------------------------------------------


def quickspec2_generate_candidates(
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    *,
    target_ops: list[RecursiveOp],
    max_size: int,
    nv: int,
    samples: list[SymTerm],
    deadline: float,
    max_reps_per_size: int = 90,
    max_candidates: int = 60,
) -> list[tuple[int, SymTerm, SymTerm, Term]]:
    """Faithful QuickSpec 2 bottom-up term enumeration with observational
    equivalence-class pruning.

    At each size ``s = 1..max_size``:
      - Builds terms of size ``s`` ONLY from canonical equivalence-class
        representatives of strictly smaller sizes.
      - Evaluates each term on ground sample assignments ``assigns``.
      - If the observational signature is new, registers it as the smallest
        canonical representative for its class.
      - If the observational signature collides with an existing representative
        ``rep``, emits the minimal candidate equation ``t = rep`` (skipping
        definitional tautologies and unused-variable inflation).
    """
    ops_map = {o.name: o for o in ops}
    sub_samples = samples[: (5 if nv == 1 else (3 if nv == 2 else 2))]
    assigns = list(product(sub_samples, repeat=nv))

    reps_by_size: dict[int, list[SymTerm]] = {s: [] for s in range(1, max_size + 1)}
    sig_to_rep: dict[tuple[SymTerm, ...], SymTerm] = {}
    candidates: list[tuple[int, SymTerm, SymTerm, Term]] = []
    seen_eq: set[tuple[int, SymTerm, SymTerm]] = set()

    # Keep small constructors (arity 0, 1, 2) to avoid combinatorial explosion on arity-3
    base_ctors = [i for i, a in enumerate(schema.arity_sig) if a == 0][:2]
    unary_ctors = [i for i, a in enumerate(schema.arity_sig) if a == 1][:2]
    binary_ctors = [i for i, a in enumerate(schema.arity_sig) if a == 2][:1]

    def _eval_sig(t: SymTerm) -> tuple[SymTerm, ...]:
        return tuple(
            _sym_reduce(_sym_subst(t, {f"v{i}": xs[i] for i in range(nv)}), ops_map)
            for xs in assigns
        )

    def _process_term(t: SymTerm, size: int) -> bool:
        """Returns True if candidate cap reached or deadline exceeded."""
        if time.perf_counter() >= deadline or len(candidates) >= max_candidates:
            return True
        sig = _eval_sig(t)
        if sig not in sig_to_rep:
            sig_to_rep[sig] = t
            if len(reps_by_size[size]) < max_reps_per_size:
                reps_by_size[size].append(t)
            return False
        rep = sig_to_rep[sig]
        if t == rep:
            return False
        if _sym_reduce(t, ops_map) == _sym_reduce(rep, ops_map):
            return False
        # Require at least one target op to appear in the equation
        eq_ops = _sym_op_names(t) | _sym_op_names(rep)
        if not any(o.name in eq_ops for o in target_ops):
            return False
        nnv, nl, nr = _normalize_subgoal(t, rep)
        if nnv == 0 or nnv > 3 or nl == nr:
            return False
        k1 = (nnv, nl, nr)
        k2 = (nnv, nr, nl)
        if k1 in seen_eq or k2 in seen_eq:
            return False
        seen_eq.add(k1)
        goal_ast = _build_eq_goal_ast(schema, nnv, nl, nr)
        candidates.append((nnv, nl, nr, goal_ast))
        return len(candidates) >= max_candidates

    # Size 1: variables + base constructors
    for i in range(nv):
        if _process_term(("var", f"v{i}"), 1):
            return candidates
    for c_idx in base_ctors:
        if _process_term(("ctor", c_idx, ()), 1):
            return candidates

    # Bottom-up size 2..max_size using ONLY canonical representatives
    for s in range(2, max_size + 1):
        if time.perf_counter() >= deadline or len(candidates) >= max_candidates:
            break
        # Unary ops & unary constructors: 1 + (s-1)
        prev = reps_by_size[s - 1]
        for op in target_ops:
            if op.arity == 1:
                for a0 in prev:
                    if _process_term(("op", op.name, (a0,)), s):
                        return candidates
        for c_idx in unary_ctors:
            for a0 in prev:
                if _process_term(("ctor", c_idx, (a0,)), s):
                    return candidates
        # Binary ops & binary constructors: 1 + s1 + s2 = s
        if s >= 3:
            for s1 in range(1, s - 1):
                s2 = s - 1 - s1
                r1 = reps_by_size[s1]
                r2 = reps_by_size[s2]
                if not r1 or not r2:
                    continue
                for op in target_ops:
                    if op.arity == 2:
                        for a0 in r1:
                            for a1 in r2:
                                if _process_term(("op", op.name, (a0, a1)), s):
                                    return candidates
                if len(target_ops) == 1:
                    for c_idx in binary_ctors:
                        for a0 in r1[:15]:
                            for a1 in r2[:15]:
                                if _process_term(("ctor", c_idx, (a0, a1)), s):
                                    return candidates

    return candidates


# ---------------------------------------------------------------------------
# Timed Exploration Engine for All 3 Systems
# ---------------------------------------------------------------------------


@dataclass
class TimedEvent:
    t_sec: float
    kind: str  # "theorem" | "concept"
    eq: ProvedEquation | None = None
    concept: InventedConcept | None = None
    kernel_calls: int = 0
    induction_attempts: int = 0


def run_system_on_schema(
    system_name: str,
    schema_idx: int,
    schema_name: str,
    arity_sig: tuple[int, ...],
    ops_template: list[RecursiveOp],
    heldout_bank: list[HeldOutEquation],
    budgets: tuple[int, ...],
    lean_export_path: Path,
    *,
    verify_cli: bool = True,
) -> dict[str, Any]:
    """Run one system on one schema in an isolated Lean 4.24.0 F1 kernel up to
    ``max(budgets)`` seconds, taking exact anytime snapshots at each budget and
    evaluating the frozen held-out bank at each snapshot.
    """
    max_budget = float(max(budgets))
    use_auto_lemmas = system_name in ("MathGenesis_v3_Gen", "MathGenesis_v4_Concept")
    use_generalization = system_name in ("MathGenesis_v3_Gen", "MathGenesis_v4_Concept")
    use_concept_invention = system_name == "MathGenesis_v4_Concept"

    with tempfile.TemporaryDirectory() as td:
        db = KnowledgeDB(Path(td) / f"{system_name}_s{schema_idx}.db")
        try:
            with KernelClient() as client:
                client.init(foundation="F1")
                ensure_f1_eq_helpers(client, db)
                schema, ops = _replay_ops_in_fresh_kernel(
                    client, db, schema_name, arity_sig, ops_template
                )
                ops_map = {o.name: o for o in ops}
                samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)

                # --- START WALL-CLOCK TIMER ---
                t0 = time.perf_counter()
                deadline = t0 + max_budget

                proved_eqs: list[ProvedEquation] = []
                proved_keys: set[tuple[int, SymTerm, SymTerm]] = set()
                tried_auto_keys: set[tuple[int, SymTerm, SymTerm]] = set()
                invented_concepts: list[InventedConcept] = []
                events: list[TimedEvent] = []

                kernel_calls = 0
                effort_counter = [0]
                next_thm_id = 1
                next_auto_id = 1
                next_concept_id = 1
                concept_theorems_count = 0

                def _elapsed() -> float:
                    return time.perf_counter() - t0

                def _record_eq(eq: ProvedEquation) -> None:
                    proved_eqs.append(eq)
                    proved_keys.add((eq.num_vars, eq.lhs_sym, eq.rhs_sym))
                    events.append(
                        TimedEvent(
                            t_sec=_elapsed(),
                            kind="theorem",
                            eq=eq,
                            kernel_calls=kernel_calls,
                            induction_attempts=effort_counter[0],
                        )
                    )

                # Phase A (MathGenesis_v4_Concept only): Behavioral Concept Invention
                # Billed strictly inside the wall-clock budget!
                if use_concept_invention:
                    bops = [o for o in ops if o.arity == 2]
                    for op in bops:
                        if time.perf_counter() >= deadline:
                            break
                        for side in ("left", "right"):
                            if time.perf_counter() >= deadline:
                                break
                            part = detect_behavioral_partition(
                                schema, op, side=side, max_depth=3, max_samples=12
                            )
                            if not part.triggered:
                                continue
                            if time.perf_counter() >= deadline:
                                break
                            pre_decls = len(db.list_declarations())
                            concept = formalize_and_prove_concept(
                                client,
                                db,
                                schema,
                                op,
                                part,
                                concept_id=next_concept_id,
                                max_candidates=6000,
                            )
                            post_decls = len(db.list_declarations())
                            kernel_calls += max(1, post_decls - pre_decls)
                            if concept is None:
                                continue
                            next_concept_id += 1
                            invented_concepts.append(concept)
                            concept_theorems_count += len(concept.laws)
                            events.append(
                                TimedEvent(
                                    t_sec=_elapsed(),
                                    kind="concept",
                                    concept=concept,
                                    kernel_calls=kernel_calls,
                                    induction_attempts=effort_counter[0],
                                )
                            )
                            for peq in concept.proved_equations:
                                k1 = (peq.num_vars, peq.lhs_sym, peq.rhs_sym)
                                k2 = (peq.num_vars, peq.rhs_sym, peq.lhs_sym)
                                if k1 not in proved_keys and k2 not in proved_keys:
                                    _record_eq(peq)

                # Phase B: Anytime Bottom-Up QuickSpec 2 Exploration + Inductive Proving
                # Progressive size schedule: single-op size 4 -> 5 -> 6 -> multi-op size 5 -> single-op size 7
                stage_specs: list[tuple[str, int, int]] = [
                    ("single", 4, 2),
                    ("single", 5, 3),
                    ("single", 6, 3),
                    ("pairs", 5, 2),
                    ("single", 7, 3),
                ]

                open_conjectures: list[tuple[int, SymTerm, SymTerm, Term]] = []
                seen_proposed: set[tuple[int, SymTerm, SymTerm]] = set()

                def _try_prove_candidate(
                    nv: int,
                    lhs_sym: SymTerm,
                    rhs_sym: SymTerm,
                    goal_ast: Term,
                    failed_subgoals: list[tuple[SymTerm, SymTerm]] | None,
                ) -> bool:
                    nonlocal kernel_calls, next_thm_id
                    if time.perf_counter() >= deadline:
                        return False
                    k1 = (nv, lhs_sym, rhs_sym)
                    k2 = (nv, rhs_sym, lhs_sym)
                    if k1 in proved_keys or k2 in proved_keys:
                        return True

                    rel_lemmas = _filter_relevant_lemmas(proved_eqs, lhs_sym, rhs_sym)

                    # QuickSpec 2 redundancy pruning: skip if already derivable without induction
                    # (Wait: if derivable without induction from existing proved lemmas, QuickSpec
                    # does not emit it as a new law; for fairness, we only skip if it's a 0-induction
                    # consequence of ALREADY proved lemmas when rel_lemmas is non-empty.)
                    if rel_lemmas:
                        red_pf, _ = prove_equation_by_induction(
                            schema,
                            ops_map,
                            nv,
                            lhs_sym,
                            rhs_sym,
                            rel_lemmas,
                            allow_induction=False,
                        )
                        if red_pf is not None:
                            return True

                    pf: Term | None = None
                    method = "unsolved"

                    # For v4_Concept, try induction-free concept rewriting first
                    if use_concept_invention and invented_concepts:
                        eq_ops = _sym_op_names(lhs_sym) | _sym_op_names(rhs_sym)
                        for concept in invented_concepts:
                            if concept.op.name in eq_ops:
                                c_pf, c_m = prove_by_concept_rewriting(
                                    concept, nv, lhs_sym, rhs_sym
                                )
                                if c_pf is not None:
                                    pf, method = c_pf, c_m
                                    break

                    if pf is None:
                        pf, method = prove_equation_by_induction(
                            schema,
                            ops_map,
                            nv,
                            lhs_sym,
                            rhs_sym,
                            rel_lemmas,
                            allow_induction=True,
                            failed_subgoals=failed_subgoals,
                            effort_counter=effort_counter,
                        )

                    if pf is None or time.perf_counter() >= deadline:
                        return False

                    thm_name = f"MG.D.{next_thm_id:04d}"
                    kernel_calls += 1
                    res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
                    if res.get("ok") and not res.get("used_axioms"):
                        db.record_declaration(
                            "theorem",
                            thm_name,
                            goal_ast,
                            value_ast=pf,
                            used_axioms=[],
                            origin="search",
                        )
                        _record_eq(
                            ProvedEquation(
                                thm_name,
                                schema.name,
                                nv,
                                lhs_sym,
                                rhs_sym,
                                goal_ast,
                                method,
                            )
                        )
                        next_thm_id += 1
                        return True
                    return False

                for mode, max_sz, max_nv in stage_specs:
                    if time.perf_counter() >= deadline:
                        break

                    # Generate fresh QuickSpec 2 candidates for this stage
                    stage_cands: list[tuple[int, SymTerm, SymTerm, Term]] = []
                    if mode == "single":
                        for op in ops:
                            if time.perf_counter() >= deadline:
                                break
                            for nv in range(1, max_nv + 1):
                                if time.perf_counter() >= deadline:
                                    break
                                cands = quickspec2_generate_candidates(
                                    schema,
                                    ops,
                                    target_ops=[op],
                                    max_size=max_sz,
                                    nv=nv,
                                    samples=samples,
                                    deadline=deadline,
                                    max_candidates=24,
                                )
                                for c in cands:
                                    k1 = (c[0], c[1], c[2])
                                    k2 = (c[0], c[2], c[1])
                                    if k1 not in seen_proposed and k2 not in seen_proposed:
                                        seen_proposed.add(k1)
                                        stage_cands.append(c)
                    else:
                        # Multi-op pairs
                        bops = [o for o in ops if o.arity == 2]
                        uops = [o for o in ops if o.arity == 1]
                        pairs: list[list[RecursiveOp]] = []
                        for u in uops[:2]:
                            for b in bops[:3]:
                                pairs.append([u, b])
                        for i in range(min(3, len(bops))):
                            for j in range(i + 1, min(4, len(bops))):
                                pairs.append([bops[i], bops[j]])
                        for pair in pairs:
                            if time.perf_counter() >= deadline:
                                break
                            cands = quickspec2_generate_candidates(
                                schema,
                                ops,
                                target_ops=pair,
                                max_size=max_sz,
                                nv=2,
                                samples=samples,
                                deadline=deadline,
                                max_candidates=16,
                            )
                            for c in cands:
                                k1 = (c[0], c[1], c[2])
                                k2 = (c[0], c[2], c[1])
                                if k1 not in seen_proposed and k2 not in seen_proposed:
                                    seen_proposed.add(k1)
                                    stage_cands.append(c)

                    open_conjectures.extend(stage_cands)

                    # Multi-round proving on open conjectures (Hipster re-tries when new lemmas arrive;
                    # MathGenesis also performs impasse subgoal invention + R2b generalization)
                    for _rnd in range(3):
                        if time.perf_counter() >= deadline:
                            break
                        new_proved = 0
                        still_open: list[tuple[int, SymTerm, SymTerm, Term]] = []
                        failed_subgoals: list[tuple[SymTerm, SymTerm]] = []

                        for cand in open_conjectures:
                            if time.perf_counter() >= deadline:
                                still_open.append(cand)
                                continue
                            ok = _try_prove_candidate(
                                cand[0],
                                cand[1],
                                cand[2],
                                cand[3],
                                failed_subgoals if use_auto_lemmas else None,
                            )
                            if ok:
                                new_proved += 1
                            else:
                                still_open.append(cand)

                        open_conjectures = still_open

                        # MathGenesis impasse-driven subgoal lemma invention + R2b generalization
                        auto_added = 0
                        if use_auto_lemmas and failed_subgoals and time.perf_counter() < deadline:
                            expanded: list[tuple[SymTerm, SymTerm]] = []
                            for rl, rr in failed_subgoals[:40]:
                                expanded.append((rl, rr))
                                if use_generalization:
                                    expanded.extend(_generalize_common_subterms(rl, rr))

                            for rl, rr in expanded:
                                if time.perf_counter() >= deadline or auto_added >= 10:
                                    break
                                lnv, nl, nr = _normalize_subgoal(rl, rr)
                                if lnv == 0 or lnv > 3 or nl == nr:
                                    continue
                                if _sym_size(nl) + _sym_size(nr) > 9:
                                    continue
                                ak1 = (lnv, nl, nr)
                                ak2 = (lnv, nr, nl)
                                if ak1 in proved_keys or ak2 in proved_keys or ak1 in tried_auto_keys:
                                    continue
                                tried_auto_keys.add(ak1)
                                # Fast ground-sample counterexample filter
                                is_false = False
                                for xs in product(samples[:4], repeat=lnv):
                                    env = {f"v{i}": xs[i] for i in range(lnv)}
                                    if _sym_reduce(_sym_subst(nl, env), ops_map) != _sym_reduce(
                                        _sym_subst(nr, env), ops_map
                                    ):
                                        is_false = True
                                        break
                                if is_false:
                                    continue
                                rel_lemmas = _filter_relevant_lemmas(proved_eqs, nl, nr)
                                l_pf, l_method = prove_equation_by_induction(
                                    schema,
                                    ops_map,
                                    lnv,
                                    nl,
                                    nr,
                                    rel_lemmas,
                                    allow_induction=True,
                                    effort_counter=effort_counter,
                                )
                                if l_pf is None or time.perf_counter() >= deadline:
                                    continue
                                l_goal = _build_eq_goal_ast(schema, lnv, nl, nr)
                                l_name = f"MG.AL.{next_auto_id:04d}"
                                kernel_calls += 1
                                l_res = client.check_decl(
                                    prove_decl(l_name, l_goal, l_pf), commit=True
                                )
                                if l_res.get("ok") and not l_res.get("used_axioms"):
                                    db.record_declaration(
                                        "theorem",
                                        l_name,
                                        l_goal,
                                        value_ast=l_pf,
                                        used_axioms=[],
                                        origin="search",
                                    )
                                    _record_eq(
                                        ProvedEquation(
                                            l_name,
                                            schema.name,
                                            lnv,
                                            nl,
                                            nr,
                                            l_goal,
                                            f"auto_lemma:{l_method}",
                                        )
                                    )
                                    next_auto_id += 1
                                    auto_added += 1

                        if new_proved == 0 and auto_added == 0:
                            break

                wall_time_used = min(_elapsed(), max_budget)

                # --- EXOGENOUS HELD-OUT EVALUATION AT EACH BUDGET SNAPSHOT ---
                budget_results: dict[str, dict[str, Any]] = {}
                prev_state_sig: tuple[int, int] | None = None
                prev_solved_ids: set[int] = set()
                prev_solved_by_concept: set[int] = set()
                eval_thm_id = 1

                for b in sorted(budgets):
                    b_float = float(b)
                    eqs_at_b = [ev.eq for ev in events if ev.kind == "theorem" and ev.t_sec <= b_float and ev.eq is not None]
                    concepts_at_b = [
                        ev.concept for ev in events if ev.kind == "concept" and ev.t_sec <= b_float and ev.concept is not None
                    ]
                    events_at_b = [ev for ev in events if ev.t_sec <= b_float]
                    kc_at_b = events_at_b[-1].kernel_calls if events_at_b else 0
                    ind_at_b = events_at_b[-1].induction_attempts if events_at_b else 0

                    state_sig = (len(eqs_at_b), len(concepts_at_b))
                    if prev_state_sig == state_sig:
                        solved_ids = set(prev_solved_ids)
                        solved_by_concept = set(prev_solved_by_concept)
                    else:
                        solved_ids = set(prev_solved_ids)
                        solved_by_concept = set(prev_solved_by_concept)
                        for eq_idx, heq in enumerate(heldout_bank):
                            if eq_idx in solved_ids:
                                continue
                            pf: Term | None = None
                            used_concept = False
                            if use_concept_invention and concepts_at_b:
                                h_ops = _sym_op_names(heq.lhs_sym) | _sym_op_names(heq.rhs_sym)
                                for c in concepts_at_b:
                                    if c.op.name in h_ops:
                                        c_pf, _ = prove_by_concept_rewriting(
                                            c, heq.num_vars, heq.lhs_sym, heq.rhs_sym
                                        )
                                        if c_pf is not None:
                                            pf = c_pf
                                            used_concept = True
                                            break
                            if pf is None:
                                rel_lemmas = _filter_relevant_lemmas(eqs_at_b, heq.lhs_sym, heq.rhs_sym)
                                pf, _ = prove_equation_by_induction(
                                    schema,
                                    ops_map,
                                    heq.num_vars,
                                    heq.lhs_sym,
                                    heq.rhs_sym,
                                    rel_lemmas,
                                    allow_induction=True,
                                )
                            if pf is not None:
                                # Verify held-out proof in the Lean 4.24.0 F1 kernel!
                                is_final_budget = b == max(budgets)
                                eval_name = f"MG.HO.{b:02d}.{eval_thm_id:04d}"
                                eval_thm_id += 1
                                res = client.check_decl(
                                    prove_decl(eval_name, heq.goal_ast, pf),
                                    commit=is_final_budget,
                                )
                                if res.get("ok") and not res.get("used_axioms"):
                                    if is_final_budget:
                                        db.record_declaration(
                                            "theorem",
                                            eval_name,
                                            heq.goal_ast,
                                            value_ast=pf,
                                            used_axioms=[],
                                            origin="search",
                                        )
                                    solved_ids.add(eq_idx)
                                    if used_concept:
                                        solved_by_concept.add(eq_idx)

                        prev_state_sig = state_sig
                        prev_solved_ids = set(solved_ids)
                        prev_solved_by_concept = set(solved_by_concept)

                    n_ho = len(heldout_bank)
                    # Total Lean-proved discovery theorems (equations + concept congruence/other laws)
                    concept_non_eq_laws = sum(
                        sum(1 for law in c.laws.values() if law.lhs_sym is None or law.rhs_sym is None)
                        for c in concepts_at_b
                    )
                    budget_results[str(b)] = {
                        "budget_sec": b,
                        "wall_time_used": round(min(wall_time_used, b_float), 3),
                        "discovery_theorems": len(eqs_at_b) + concept_non_eq_laws,
                        "discovery_equations": len(eqs_at_b),
                        "concepts_formalized": len(concepts_at_b),
                        "heldout_solved": len(solved_ids),
                        "heldout_solved_by_concept": len(solved_by_concept),
                        "heldout_total": n_ho,
                        "heldout_solve_rate": round(len(solved_ids) / n_ho, 4) if n_ho else 0.0,
                        "kernel_calls": kc_at_b,
                        "induction_attempts": ind_at_b,
                    }

                # Falsification sanity check (sample-falsified equations must NEVER be accepted)
                false_tested = 0
                false_accepted = 0
                v0, v1 = ("var", "v0"), ("var", "v1")
                for op in [o for o in ops if o.arity == 2][:2]:
                    for fl, fr in [
                        (("op", op.name, (v0, v1)), v0),
                        (("op", op.name, (v0, v1)), ("op", op.name, (v1, v0))),
                    ]:
                        # Only test equations that are actually false on samples
                        is_false = False
                        for xs in product(samples[:4], repeat=2):
                            env = {"v0": xs[0], "v1": xs[1]}
                            if _sym_reduce(_sym_subst(fl, env), ops_map) != _sym_reduce(
                                _sym_subst(fr, env), ops_map
                            ):
                                is_false = True
                                break
                        if not is_false:
                            continue
                        false_tested += 1
                        f_pf: Term | None = None
                        if use_concept_invention:
                            for c in invented_concepts:
                                if c.op.name == op.name:
                                    f_pf, _ = prove_by_concept_rewriting(c, 2, fl, fr)
                                    if f_pf is not None:
                                        break
                        if f_pf is None:
                            f_pf, _ = prove_equation_by_induction(
                                schema, ops_map, 2, fl, fr, proved_eqs, allow_induction=True
                            )
                        if f_pf is not None:
                            fg = _build_eq_goal_ast(schema, 2, fl, fr)
                            fres = client.check_decl(
                                prove_decl(f"MG.False.{false_tested:04d}", fg, f_pf),
                                commit=False,
                            )
                            if fres.get("ok"):
                                false_accepted += 1

                # Check DB axiom cleanliness
                decls = db.list_declarations()
                any_axioms = any(bool(d.get("used_axioms")) for d in decls)

                # Export Lean file and verify via independent Lean CLI
                exp = client.export_lean()
                assert exp.get("ok"), exp
                lean_src = exp["source"]
                lean_export_path.parent.mkdir(parents=True, exist_ok=True)
                lean_export_path.write_text(lean_src, encoding="utf-8")
                cli_ok = False
                cli_err = ""
                if verify_cli:
                    cli_ok, cli_out = verify_lean_file_cli(lean_src, timeout=90.0)
                    if not cli_ok:
                        cli_err = cli_out[:400]

                return {
                    "system": system_name,
                    "wall_time_used": round(wall_time_used, 3),
                    "total_decls": len(decls),
                    "any_axioms": any_axioms,
                    "false_tested": false_tested,
                    "false_accepted": false_accepted,
                    "cli_verified": cli_ok,
                    "cli_error": cli_err,
                    "lean_export_file": str(lean_export_path),
                    "by_budget": budget_results,
                }
        finally:
            db.close()


# ---------------------------------------------------------------------------
# Aggregation & Markdown Report Generation
# ---------------------------------------------------------------------------


def _aggregate_subset(
    checkpoints: list[dict[str, Any]],
    budgets: tuple[int, ...],
) -> dict[str, Any]:
    out: dict[str, Any] = {"num_schemas": len(checkpoints), "by_budget": {}}
    for b in budgets:
        bk = str(b)
        b_entry: dict[str, Any] = {"systems": {}, "paired_wlt": {}}
        for sys_name in SYSTEM_NAMES:
            ho_solved = sum(cp["systems"][sys_name]["by_budget"][bk]["heldout_solved"] for cp in checkpoints)
            ho_total = sum(cp["systems"][sys_name]["by_budget"][bk]["heldout_total"] for cp in checkpoints)
            ho_concept = sum(cp["systems"][sys_name]["by_budget"][bk]["heldout_solved_by_concept"] for cp in checkpoints)
            disc = sum(cp["systems"][sys_name]["by_budget"][bk]["discovery_theorems"] for cp in checkpoints)
            concepts = sum(cp["systems"][sys_name]["by_budget"][bk]["concepts_formalized"] for cp in checkpoints)
            kcalls = sum(cp["systems"][sys_name]["by_budget"][bk]["kernel_calls"] for cp in checkpoints)
            inds = sum(cp["systems"][sys_name]["by_budget"][bk]["induction_attempts"] for cp in checkpoints)
            wtime = sum(cp["systems"][sys_name]["by_budget"][bk]["wall_time_used"] for cp in checkpoints)
            b_entry["systems"][sys_name] = {
                "discovery_theorems": disc,
                "concepts_formalized": concepts,
                "heldout_solved": ho_solved,
                "heldout_solved_by_concept": ho_concept,
                "heldout_total": ho_total,
                "heldout_solve_rate": round(ho_solved / ho_total, 4) if ho_total else 0.0,
                "kernel_calls": kcalls,
                "induction_attempts": inds,
                "total_wall_time_sec": round(wtime, 2),
                "mean_wall_time_sec": round(wtime / len(checkpoints), 2) if checkpoints else 0.0,
            }

        # Paired W-L-T on held-out solved count per schema
        pairs = [
            ("MathGenesis_v4_Concept", "QuickSpec_Hipster_Baseline"),
            ("MathGenesis_v4_Concept", "MathGenesis_v3_Gen"),
            ("MathGenesis_v3_Gen", "QuickSpec_Hipster_Baseline"),
        ]
        for a, c in pairs:
            w = l = t = 0
            for cp in checkpoints:
                sa = cp["systems"][a]["by_budget"][bk]["heldout_solved"]
                sc = cp["systems"][c]["by_budget"][bk]["heldout_solved"]
                if sa > sc:
                    w += 1
                elif sa < sc:
                    l += 1
                else:
                    t += 1
            b_entry["paired_wlt"][f"{a}_vs_{c}"] = {"wins": w, "losses": l, "ties": t}
        out["by_budget"][bk] = b_entry
    return out


def render_report(summary: dict[str, Any]) -> str:
    budgets = tuple(summary["budgets"])
    lines: list[str] = []
    lines.append("# MathGenesis v4.1 Fix 5: Head-to-Head vs QuickSpec 2 / Hipster Baseline\n")
    lines.append(f"- **Foundation**: `F1` (zero classical axioms, `any_axioms = {summary['any_axioms']}`)")
    lines.append(
        f"- **Independent Lean 4.24.0 CLI Verification**: "
        f"`{summary['cli_verified_files']} / {summary['total_exported_files']}` files passed "
        f"(`all_cli_verified = {summary['all_cli_verified']}`)"
    )
    lines.append(
        f"- **Falsification Check**: `false_tested = {summary['false_tested']}`, "
        f"`false_accepted = {summary['false_accepted']}`"
    )
    lines.append(
        f"- **Schemas**: `{summary['total_schemas']}` total "
        f"(`{summary['num_standard']}` standard + `{summary['num_unknown']}` developer-isolated unknown from `sha256(\"{UNKNOWN_SEED}\")`)"
    )
    lines.append(f"- **Matched Wall-Clock Budgets**: `{budgets}` seconds per schema")
    lines.append(f"- **Total Held-Out Complex Equations (size 6–11)**: `{summary['total_heldout_equations']}`")
    lines.append(f"- **Total Elapsed Time**: `{summary['elapsed_sec']:.1f}s`\n")

    for split_key, split_title in [
        ("all_18", "All 18 Schemas (6 Standard + 12 Unknown)"),
        ("standard_6", "6 Standard Reality-C Schemas"),
        ("unknown_12", "12 Developer-Isolated Unknown Hash-Generated Schemas"),
    ]:
        sub = summary["aggregates"][split_key]
        lines.append(f"## {split_title}\n")
        lines.append(
            "| Budget | System | Proved Discovery Thms | Concepts (`phi`) | Held-Out Solved | Held-Out Rate | Kernel Calls | Ind Attempts | Mean Wall Time |"
        )
        lines.append("|---:|---|---:|---:|---:|---:|---:|---:|---:|")
        for b in budgets:
            bk = str(b)
            for s in SYSTEM_NAMES:
                m = sub["by_budget"][bk]["systems"][s]
                lines.append(
                    f"| {b}s | `{s}` | {m['discovery_theorems']} | {m['concepts_formalized']} | "
                    f"{m['heldout_solved']}/{m['heldout_total']} | **{m['heldout_solve_rate']*100:.1f}%** | "
                    f"{m['kernel_calls']} | {m['induction_attempts']} | {m['mean_wall_time_sec']:.2f}s |"
                )
        lines.append("")
        lines.append(f"### Paired Win-Loss-Tie (Held-Out Solved per Schema — {split_title})\n")
        lines.append("| Budget | Comparison | Wins | Losses | Ties |")
        lines.append("|---:|---|---:|---:|---:|")
        for b in budgets:
            bk = str(b)
            for comp, wlt in sub["by_budget"][bk]["paired_wlt"].items():
                lines.append(
                    f"| {b}s | `{comp}` | {wlt['wins']} | {wlt['losses']} | {wlt['ties']} |"
                )
        lines.append("")

    # Per-schema breakdown at max budget
    max_b = str(max(budgets))
    lines.append(f"## Per-Schema Breakdown at {max_b}s Budget\n")
    lines.append(
        "| # | Group | Arity Sig | Ops | HeldOut | QuickSpec+Hipster | MG v3_Gen | MG v4_Concept | Concepts | CLI OK |"
    )
    lines.append("|---:|---|---|---:|---:|---:|---:|---:|---:|:---:|")
    for cp in summary["per_schema"]:
        qs = cp["systems"]["QuickSpec_Hipster_Baseline"]["by_budget"][max_b]
        v3 = cp["systems"]["MathGenesis_v3_Gen"]["by_budget"][max_b]
        v4 = cp["systems"]["MathGenesis_v4_Concept"]["by_budget"][max_b]
        all_ok = all(cp["systems"][s]["cli_verified"] for s in SYSTEM_NAMES)
        lines.append(
            f"| {cp['schema_idx']} | {cp['group']} | `{tuple(cp['arity_sig'])}` | {cp['num_ops']} | "
            f"{cp['heldout_count']} | {qs['heldout_solved']} ({qs['discovery_theorems']} thms) | "
            f"{v3['heldout_solved']} ({v3['discovery_theorems']} thms) | "
            f"**{v4['heldout_solved']}** ({v4['discovery_theorems']} thms) | "
            f"{v4['concepts_formalized']} | {'PASS' if all_ok else 'FAIL'} |"
        )
    lines.append("")
    return "\n".join(lines) + "\n"


def run_experiment(
    *,
    out_dir: Path,
    budgets: tuple[int, ...] = (5, 15, 30),
    max_unary: int = 3,
    max_binary: int = 5,
    max_heldout_per_schema: int = 25,
    limit_schemas: int | None = None,
    resume: bool = True,
    verify_cli: bool = True,
) -> dict[str, Any]:
    t_start = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    lean_dir = out_dir / "lean_exports"
    lean_dir.mkdir(parents=True, exist_ok=True)

    unknown_schemas = generate_unknown_schemas(12)
    all_specs: list[tuple[str, tuple[int, ...]]] = [
        ("standard", s) for s in STANDARD_SCHEMAS
    ] + [("unknown", s) for s in unknown_schemas]
    if limit_schemas is not None:
        all_specs = all_specs[:limit_schemas]

    checkpoints: list[dict[str, Any]] = []

    for idx, (group, sig) in enumerate(all_specs):
        cp_path = out_dir / f"checkpoint_{idx:02d}.json"
        if resume and cp_path.exists():
            cp = json.loads(cp_path.read_text(encoding="utf-8"))
            if cp.get("arity_sig") == list(sig) and cp.get("budgets") == list(budgets):
                print(f"[schema {idx:02d}/{len(all_specs)-1:02d}] Loaded cached checkpoint {cp_path.name} ({group} {sig})", flush=True)
                checkpoints.append(cp)
                continue

        sc_t0 = time.perf_counter()
        schema_name = f"MG.S{idx:02d}"
        print(f"[schema {idx:02d}/{len(all_specs)-1:02d}] Setup {group} {sig} ...", flush=True)

        # Shared setup: synthesize ops and freeze held-out bank ONCE before any system runs
        with tempfile.TemporaryDirectory() as td:
            db = KnowledgeDB(Path(td) / f"setup_{idx}.db")
            try:
                with KernelClient() as client:
                    client.init(foundation="F1")
                    ensure_f1_eq_helpers(client, db)
                    schema = declare_infinite_schema(client, db, name=schema_name, arity_sig=sig)
                    ops = synthesize_grammar_ops(
                        client,
                        db,
                        schema,
                        max_unary=max_unary,
                        max_binary=max_binary,
                        start_op_id=1,
                    )
                    heldout_bank = build_frozen_heldout_bank(
                        schema,
                        ops,
                        max_per_schema=max_heldout_per_schema,
                        min_total_size=6,
                        max_total_size=11,
                    )
            finally:
                db.close()

        print(
            f"  -> ops={len(ops)} (binary={sum(1 for o in ops if o.arity==2)}), "
            f"frozen_heldout={len(heldout_bank)}",
            flush=True,
        )

        sys_results: dict[str, Any] = {}
        for sys_name in SYSTEM_NAMES:
            export_path = lean_dir / f"schema_{idx:02d}_{sys_name}.lean"
            res = run_system_on_schema(
                sys_name,
                idx,
                schema_name,
                sig,
                ops,
                heldout_bank,
                budgets,
                export_path,
                verify_cli=verify_cli,
            )
            sys_results[sys_name] = res
            bmax = res["by_budget"][str(max(budgets))]
            print(
                f"  [{sys_name}] {max(budgets)}s: disc={bmax['discovery_theorems']} "
                f"concepts={bmax['concepts_formalized']} "
                f"heldout={bmax['heldout_solved']}/{bmax['heldout_total']} "
                f"cli={res['cli_verified']} wall={res['wall_time_used']}s",
                flush=True,
            )

        cp = {
            "schema_idx": idx,
            "group": group,
            "schema_name": schema_name,
            "arity_sig": list(sig),
            "budgets": list(budgets),
            "num_ops": len(ops),
            "num_binary_ops": sum(1 for o in ops if o.arity == 2),
            "heldout_count": len(heldout_bank),
            "elapsed_sec": round(time.perf_counter() - sc_t0, 2),
            "systems": sys_results,
        }
        cp_path.write_text(json.dumps(cp, indent=2), encoding="utf-8")
        checkpoints.append(cp)

    std_cps = [c for c in checkpoints if c["group"] == "standard"]
    unk_cps = [c for c in checkpoints if c["group"] == "unknown"]

    total_files = len(checkpoints) * len(SYSTEM_NAMES)
    cli_verified_files = sum(
        1 for c in checkpoints for s in SYSTEM_NAMES if c["systems"][s]["cli_verified"]
    )
    any_axioms = any(
        c["systems"][s]["any_axioms"] for c in checkpoints for s in SYSTEM_NAMES
    )
    false_tested = sum(
        c["systems"][s]["false_tested"] for c in checkpoints for s in SYSTEM_NAMES
    )
    false_accepted = sum(
        c["systems"][s]["false_accepted"] for c in checkpoints for s in SYSTEM_NAMES
    )

    summary: dict[str, Any] = {
        "version": "v4.1-fix5",
        "foundation": "F1",
        "unknown_seed": UNKNOWN_SEED,
        "budgets": list(budgets),
        "total_schemas": len(checkpoints),
        "num_standard": len(std_cps),
        "num_unknown": len(unk_cps),
        "total_heldout_equations": sum(c["heldout_count"] for c in checkpoints),
        "any_axioms": any_axioms,
        "false_tested": false_tested,
        "false_accepted": false_accepted,
        "total_exported_files": total_files,
        "cli_verified_files": cli_verified_files,
        "all_cli_verified": cli_verified_files == total_files,
        "elapsed_sec": round(time.perf_counter() - t_start, 2),
        "aggregates": {
            "all_18": _aggregate_subset(checkpoints, budgets),
            "standard_6": _aggregate_subset(std_cps, budgets),
            "unknown_12": _aggregate_subset(unk_cps, budgets),
        },
        "per_schema": checkpoints,
    }

    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (out_dir / "report.md").write_text(render_report(summary), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(
        description="MathGenesis v4.1 Fix 5: QuickSpec 2 / Hipster Head-to-Head Comparison"
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=ROOT / "runs" / "v41_quickspec_comparison",
    )
    parser.add_argument("--budgets", type=str, default="5,15,30")
    parser.add_argument("--max-unary", type=int, default=3)
    parser.add_argument("--max-binary", type=int, default=5)
    parser.add_argument("--max-heldout", type=int, default=25)
    parser.add_argument("--limit-schemas", type=int, default=None)
    parser.add_argument("--no-resume", action="store_true")
    parser.add_argument("--no-cli", action="store_true")
    args = parser.parse_args()

    budgets = tuple(int(x.strip()) for x in args.budgets.split(",") if x.strip())
    summary = run_experiment(
        out_dir=args.out_dir,
        budgets=budgets,
        max_unary=args.max_unary,
        max_binary=args.max_binary,
        max_heldout_per_schema=args.max_heldout,
        limit_schemas=args.limit_schemas,
        resume=not args.no_resume,
        verify_cli=not args.no_cli,
    )
    print(
        f"\nDONE: {summary['total_schemas']} schemas, "
        f"cli={summary['cli_verified_files']}/{summary['total_exported_files']}, "
        f"axioms={summary['any_axioms']}, false_accepted={summary['false_accepted']}, "
        f"elapsed={summary['elapsed_sec']}s",
        flush=True,
    )


if __name__ == "__main__":
    main()
