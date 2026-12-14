"""MathGenesis v4.2: Level-3 Cross-Grammar Benchmark (n=60 Schemas across
G1_left_rec, G2_right_rec, G3_nested_accum) vs QuickSpec-2-Faithful under
Matched TOTAL Wall-Clock Budgets (Discovery + Held-Out Proving Combined).

Compares three systems on identical frozen operations and held-out equation
banks under a strict TOTAL wall-clock deadline (`--total-budget-sec`, default
15.0s per schema per method):
  1. QuickSpec_2_Faithful:
     Bottom-up term enumeration with equational BackgroundTheoryNormalizer
     (oriented + ordered-symmetric rewrite rules & congruence closure) pruning
     redundant terms and laws before keeping them, + routine structural
     induction & proved-lemma rewriting. NO impasse auto-lemmas, NO R2b
     generalization, NO concept invention.
  2. MG_v3_Gen:
     Same candidate stream + BackgroundTheoryNormalizer + structural induction
     + impasse-driven subgoal lemma invention + common-subterm generalization
     (R2b). NO concept invention.
  3. MG_v4_Concept:
     MG_v3_Gen + autonomous behavioral invariant-map concept invention
     (`try_invent_concept_l3`), strictly billed inside the same TOTAL wall-clock
     budget.

Outputs in `--out-dir`:
  - `checkpoints.jsonl` (resumable per-schema checkpointing)
  - `cli_exports/<schema_id>_<system>.lean`
  - `level3_quickspec_summary.json`
  - `level3_quickspec_report.md`
"""
from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from itertools import product
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, arrow, const, define_decl, prove_decl
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    SymTerm,
    _build_eq_goal_ast,
    _generalize_common_subterms,
    _normalize_subgoal,
    _sym_size,
    declare_infinite_schema,
    enumerate_closed_samples,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.level3_grammars import (
    ALL_GRAMMARS,
    GRAMMAR_G1,
    GRAMMAR_G2,
    GRAMMAR_G3,
    BackgroundTheoryNormalizer,
    Level3Concept,
    Level3HeldOutEq,
    Level3Op,
    _sym_subst_l3,
    generate_heldout_bank_l3,
    generate_level3_schema_suite,
    prove_equation_l3,
    quickspec2_faithful_generate,
    sym_op_names,
    sym_reduce_l3,
    synthesize_level3_ops,
    try_invent_concept_l3,
)
from engine.relation_engine import ensure_f1_eq_helpers

SYSTEM_NAMES: tuple[str, ...] = (
    "QuickSpec_2_Faithful",
    "MG_v3_Gen",
    "MG_v4_Concept",
)


# ---------------------------------------------------------------------------
# Statistical helpers (pure Python, deterministic)
# ---------------------------------------------------------------------------


def exact_two_sided_sign_test_p(wins: int, losses: int) -> float:
    """Exact two-sided binomial sign-test p-value for wins vs losses (ignoring ties)."""
    n = wins + losses
    if n == 0:
        return 1.0
    k = min(wins, losses)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2**n)
    return min(1.0, 2.0 * tail)


def wilcoxon_signed_rank_p(diffs: list[float]) -> tuple[float, int]:
    """Two-sided Wilcoxon signed-rank test p-value (normal approx with tie correction)."""
    nz = [d for d in diffs if abs(d) > 1e-12]
    n = len(nz)
    if n == 0:
        return 1.0, 0
    # Rank absolute differences with average ranks for ties
    indexed = sorted(enumerate(nz), key=lambda kv: abs(kv[1]))
    ranks = [0.0] * n
    i = 0
    tie_correction = 0.0
    while i < n:
        j = i
        while j + 1 < n and abs(abs(indexed[j + 1][1]) - abs(indexed[i][1])) <= 1e-12:
            j += 1
        avg_rank = (i + j + 2) / 2.0
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        t_sz = j - i + 1
        if t_sz > 1:
            tie_correction += t_sz * (t_sz * t_sz - 1)
        i = j + 1

    w_plus = sum(r for d, r in zip(nz, ranks) if d > 0)
    w_minus = sum(r for d, r in zip(nz, ranks) if d < 0)
    mean_w = n * (n + 1) / 4.0
    var_w = (n * (n + 1) * (2 * n + 1) - 0.5 * tie_correction) / 24.0
    if var_w <= 0:
        return 1.0, n
    z = (w_plus - mean_w) / math.sqrt(var_w)
    # Two-sided p-value from standard normal
    p = math.erfc(abs(z) / math.sqrt(2.0))
    return min(1.0, max(0.0, p)), n


def paired_bootstrap_ci(
    vals_a: list[float],
    vals_b: list[float],
    *,
    n_boot: int = 10000,
    seed: int = 20260420,
) -> tuple[float, float, float]:
    """Return (mean_diff, ci_low, ci_high) via paired bootstrap (a - b)."""
    n = len(vals_a)
    if n == 0:
        return 0.0, 0.0, 0.0
    diffs = [a - b for a, b in zip(vals_a, vals_b)]
    obs_mean = sum(diffs) / n
    rng = random.Random(seed)
    boot_means: list[float] = []
    for _ in range(n_boot):
        s = 0.0
        for _ in range(n):
            s += diffs[rng.randrange(n)]
        boot_means.append(s / n)
    boot_means.sort()
    lo = boot_means[int(0.025 * n_boot)]
    hi = boot_means[min(n_boot - 1, int(0.975 * n_boot))]
    return obs_mean, lo, hi


def compare_pair(vals_a: list[float], vals_b: list[float], seed: int = 2026) -> dict[str, Any]:
    diffs = [a - b for a, b in zip(vals_a, vals_b)]
    wins = sum(1 for d in diffs if d > 1e-9)
    losses = sum(1 for d in diffs if d < -1e-9)
    ties = len(diffs) - wins - losses
    mean_d, ci_lo, ci_hi = paired_bootstrap_ci(vals_a, vals_b, seed=seed)
    sign_p = exact_two_sided_sign_test_p(wins, losses)
    wilc_p, wilc_n = wilcoxon_signed_rank_p(diffs)
    return {
        "n": len(diffs),
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "wlt": f"{wins}W-{losses}L-{ties}T",
        "mean_diff": round(mean_d, 4),
        "bootstrap_95ci": [round(ci_lo, 4), round(ci_hi, 4)],
        "sign_test_p_two_sided": round(sign_p, 6),
        "wilcoxon_n_nonzero": wilc_n,
        "wilcoxon_p_two_sided": round(wilc_p, 6),
    }


# ---------------------------------------------------------------------------
# Schema setup & single-system matched TOTAL-budget runner
# ---------------------------------------------------------------------------


def _filter_relevant_lemmas(
    proved_eqs: list[ProvedEquation],
    lhs: SymTerm,
    rhs: SymTerm,
    limit: int = 16,
) -> list[ProvedEquation]:
    target_ops = sym_op_names(lhs) | sym_op_names(rhs)
    rel = [
        eq
        for eq in proved_eqs
        if (sym_op_names(eq.lhs_sym) | sym_op_names(eq.rhs_sym)).issubset(target_ops)
        or bool((sym_op_names(eq.lhs_sym) | sym_op_names(eq.rhs_sym)) & target_ops)
    ]
    return rel[-limit:]


def freeze_schema_environment(
    schema_spec: dict[str, Any],
    *,
    max_heldout: int = 20,
) -> tuple[InfiniteSchema, list[Level3Op], list[Level3HeldOutEq]]:
    """Synthesize ops in the schema's grammar and freeze the held-out bank ONCE."""
    arities = tuple(schema_spec["arity_sig"])
    grammar = schema_spec["grammar"]
    t_name = f"T_{schema_spec['schema_id']}"

    with KernelClient() as client:
        client.init(foundation="F1")
        db = KnowledgeDB(":memory:")
        ensure_f1_eq_helpers(client, db)
        schema = declare_infinite_schema(client, db, name=t_name, arity_sig=arities)
        ops = synthesize_level3_ops(
            client,
            db,
            schema,
            grammar=grammar,
            max_unary=2,
            max_binary=4,
            op_prefix="MG.Op",
        )
        bank = generate_heldout_bank_l3(schema, ops, max_equations=max_heldout)
    return schema, ops, bank


def run_single_system_matched_total_budget(
    schema_spec: dict[str, Any],
    frozen_schema: InfiniteSchema,
    frozen_ops: list[Level3Op],
    heldout_bank: list[Level3HeldOutEq],
    *,
    system_name: str,
    total_budget_sec: float,
    lean_export_path: Path,
    verify_cli: bool = True,
) -> dict[str, Any]:
    """Run one system under a strict matched TOTAL wall-clock budget
    (discovery + concept invention + held-out proving combined <= total_budget_sec).
    """
    use_auto_lemmas = system_name in ("MG_v3_Gen", "MG_v4_Concept")
    use_generalization = system_name in ("MG_v3_Gen", "MG_v4_Concept")
    use_concepts = system_name == "MG_v4_Concept"

    with KernelClient() as client:
        client.init(foundation="F1")
        db = KnowledgeDB(":memory:")
        ensure_f1_eq_helpers(client, db)
        schema = declare_infinite_schema(
            client, db, name=frozen_schema.name, arity_sig=frozen_schema.arity_sig
        )
        T = const(schema.name)

        # Replay frozen ops (identical across all 3 systems; setup not billed)
        ops: list[Level3Op] = []
        for op in frozen_ops:
            ty = arrow(T, T) if op.arity == 1 else arrow(T, arrow(T, T))
            res = client.check_decl(define_decl(op.name, ty, op.decl_value), commit=True)
            assert res.get("ok") and not res.get("used_axioms"), f"Frozen op replay failed: {res}"
            db.record_declaration("def", op.name, ty, value_ast=op.decl_value, used_axioms=[], origin="search")
            ops.append(op)

        ops_map: dict[str, Level3Op] = {o.name: o for o in ops}
        samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)

        # =====================================================================
        # STRICT TOTAL WALL-CLOCK TIMER STARTS HERE
        # =====================================================================
        t0 = time.perf_counter()
        deadline = t0 + total_budget_sec
        discovery_deadline = t0 + 0.60 * total_budget_sec

        normalizer = BackgroundTheoryNormalizer(ops_map)
        proved_eqs: list[ProvedEquation] = []
        proved_keys: set[tuple[int, SymTerm, SymTerm]] = set()
        seen_proposed: set[tuple[int, SymTerm, SymTerm]] = set()
        tried_auto_keys: set[tuple[int, SymTerm, SymTerm]] = set()
        concepts: list[Level3Concept] = []
        kernel_calls = 0
        effort_counter = [0]
        next_thm_id = 1
        next_auto_id = 1
        pruned_by_bg = 0

        def _record_eq(eq: ProvedEquation) -> None:
            proved_eqs.append(eq)
            proved_keys.add((eq.num_vars, eq.lhs_sym, eq.rhs_sym))
            proved_keys.add((eq.num_vars, eq.rhs_sym, eq.lhs_sym))
            normalizer.add_equation(eq.lhs_sym, eq.rhs_sym)

        # --- Optional Phase 1a: Autonomous Concept Invention (MG_v4_Concept only, billed!) ---
        if use_concepts:
            concept_deadline = min(discovery_deadline, t0 + 0.25 * total_budget_sec)
            bops = [o for o in ops if o.arity == 2]
            cid = 1
            for op in bops:
                if time.perf_counter() >= concept_deadline:
                    break
                c = try_invent_concept_l3(
                    client, db, schema, op, concept_id=cid, deadline=concept_deadline
                )
                if c is not None:
                    concepts.append(c)
                    ops_map[c.phi.name] = c.phi
                    _record_eq(c.factor_eq)
                    for ex in c.extra_eqs:
                        _record_eq(ex)
                    cid += 1

        # --- Phase 1b: Discovery (QuickSpec-2-faithful generation + proving) ---
        stage_specs = [
            ("single", 4, 2),
            ("single", 5, 2),
            ("pair", 5, 2),
            ("single", 5, 3),
        ]
        open_conjectures: list[tuple[int, SymTerm, SymTerm, Term]] = []

        def _try_prove(
            nv: int,
            lhs_sym: SymTerm,
            rhs_sym: SymTerm,
            goal_ast: Term,
            failed_subgoals: list[tuple[SymTerm, SymTerm]] | None,
        ) -> bool:
            nonlocal kernel_calls, next_thm_id, pruned_by_bg
            if time.perf_counter() >= discovery_deadline:
                return False
            if (nv, lhs_sym, rhs_sym) in proved_keys:
                return True
            if normalizer.is_redundant(lhs_sym, rhs_sym):
                pruned_by_bg += 1
                return True

            rel = _filter_relevant_lemmas(proved_eqs, lhs_sym, rhs_sym)
            pf, method = prove_equation_l3(
                schema,
                ops_map,
                nv,
                lhs_sym,
                rhs_sym,
                rel,
                allow_induction=True,
                failed_subgoals=failed_subgoals,
                effort_counter=effort_counter,
            )
            if pf is None or time.perf_counter() >= discovery_deadline:
                return False

            thm_name = f"MG.D.{next_thm_id:04d}"
            kernel_calls += 1
            res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration(
                    "theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="search"
                )
                _record_eq(ProvedEquation(thm_name, schema.name, nv, lhs_sym, rhs_sym, goal_ast, method))
                next_thm_id += 1
                return True
            return False

        for mode, max_sz, max_nv in stage_specs:
            if time.perf_counter() >= discovery_deadline:
                break
            stage_cands: list[tuple[int, SymTerm, SymTerm, Term]] = []
            if mode == "single":
                for op in ops:
                    if time.perf_counter() >= discovery_deadline:
                        break
                    for nv in range(1, max_nv + 1):
                        if time.perf_counter() >= discovery_deadline:
                            break
                        cands = quickspec2_faithful_generate(
                            schema,
                            ops,
                            target_ops=[op],
                            max_size=max_sz,
                            nv=nv,
                            samples=samples,
                            normalizer=normalizer,
                            deadline=discovery_deadline,
                            max_candidates=20,
                        )
                        for c in cands:
                            k1 = (c[0], c[1], c[2])
                            k2 = (c[0], c[2], c[1])
                            if k1 not in seen_proposed and k2 not in seen_proposed:
                                seen_proposed.add(k1)
                                stage_cands.append(c)
            else:
                bops = [o for o in ops if o.arity == 2]
                uops = [o for o in ops if o.arity == 1]
                pairs: list[list[Level3Op]] = []
                for u in uops[:2]:
                    for b in bops[:2]:
                        pairs.append([u, b])
                for i in range(min(2, len(bops))):
                    for j in range(i + 1, min(3, len(bops))):
                        pairs.append([bops[i], bops[j]])
                for pair in pairs:
                    if time.perf_counter() >= discovery_deadline:
                        break
                    cands = quickspec2_faithful_generate(
                        schema,
                        ops,
                        target_ops=pair,
                        max_size=max_sz,
                        nv=2,
                        samples=samples,
                        normalizer=normalizer,
                        deadline=discovery_deadline,
                        max_candidates=14,
                    )
                    for c in cands:
                        k1 = (c[0], c[1], c[2])
                        k2 = (c[0], c[2], c[1])
                        if k1 not in seen_proposed and k2 not in seen_proposed:
                            seen_proposed.add(k1)
                            stage_cands.append(c)

            open_conjectures.extend(stage_cands)

            for _rnd in range(2):
                if time.perf_counter() >= discovery_deadline:
                    break
                new_proved = 0
                still_open: list[tuple[int, SymTerm, SymTerm, Term]] = []
                failed_subgoals: list[tuple[SymTerm, SymTerm]] = []

                for cand in open_conjectures:
                    if time.perf_counter() >= discovery_deadline:
                        still_open.append(cand)
                        continue
                    if _try_prove(
                        cand[0],
                        cand[1],
                        cand[2],
                        cand[3],
                        failed_subgoals if use_auto_lemmas else None,
                    ):
                        new_proved += 1
                    else:
                        still_open.append(cand)
                open_conjectures = still_open

                # Impasse-driven subgoal lemma invention + R2b generalization
                auto_added = 0
                if use_auto_lemmas and failed_subgoals and time.perf_counter() < discovery_deadline:
                    expanded: list[tuple[SymTerm, SymTerm]] = []
                    for rl, rr in failed_subgoals[:30]:
                        expanded.append((rl, rr))
                        if use_generalization:
                            expanded.extend(_generalize_common_subterms(rl, rr))
                    for rl, rr in expanded:
                        if time.perf_counter() >= discovery_deadline or auto_added >= 8:
                            break
                        lnv, nl, nr = _normalize_subgoal(rl, rr)
                        if lnv == 0 or lnv > 3 or nl == nr or _sym_size(nl) + _sym_size(nr) > 9:
                            continue
                        ak1 = (lnv, nl, nr)
                        ak2 = (lnv, nr, nl)
                        if ak1 in proved_keys or ak2 in proved_keys or ak1 in tried_auto_keys:
                            continue
                        tried_auto_keys.add(ak1)
                        # Sample counterexample filter
                        is_false = False
                        for xs in product(samples[:4], repeat=lnv):
                            env = {f"v{i}": xs[i] for i in range(lnv)}
                            if sym_reduce_l3(_sym_subst_l3(nl, env), ops_map) != sym_reduce_l3(
                                _sym_subst_l3(nr, env), ops_map
                            ):
                                is_false = True
                                break
                        if is_false:
                            continue
                        rel = _filter_relevant_lemmas(proved_eqs, nl, nr)
                        l_pf, l_m = prove_equation_l3(
                            schema,
                            ops_map,
                            lnv,
                            nl,
                            nr,
                            rel,
                            allow_induction=True,
                            effort_counter=effort_counter,
                        )
                        if l_pf is None or time.perf_counter() >= discovery_deadline:
                            continue
                        l_goal = _build_eq_goal_ast(schema, lnv, nl, nr)
                        l_name = f"MG.AL.{next_auto_id:04d}"
                        kernel_calls += 1
                        l_res = client.check_decl(prove_decl(l_name, l_goal, l_pf), commit=True)
                        if l_res.get("ok") and not l_res.get("used_axioms"):
                            db.record_declaration(
                                "theorem", l_name, l_goal, value_ast=l_pf, used_axioms=[], origin="search"
                            )
                            _record_eq(
                                ProvedEquation(l_name, schema.name, lnv, nl, nr, l_goal, f"auto:{l_m}")
                            )
                            next_auto_id += 1
                            auto_added += 1

                if new_proved == 0 and auto_added == 0:
                    break

        discovery_time_s = time.perf_counter() - t0

        # --- Phase 2: Held-Out Proving (STRICTLY INSIDE THE SAME TOTAL DEADLINE!) ---
        ho_t0 = time.perf_counter()
        heldout_solved = 0
        heldout_attempted = 0
        eval_thm_id = 1
        for heq in heldout_bank:
            if time.perf_counter() >= deadline:
                break
            heldout_attempted += 1
            rel = _filter_relevant_lemmas(proved_eqs, heq.lhs_sym, heq.rhs_sym, limit=20)
            pf, _method = prove_equation_l3(
                schema,
                ops_map,
                heq.num_vars,
                heq.lhs_sym,
                heq.rhs_sym,
                rel,
                allow_induction=True,
                effort_counter=effort_counter,
            )
            if pf is None or time.perf_counter() >= deadline:
                continue
            eval_name = f"MG.HO.{eval_thm_id:04d}"
            kernel_calls += 1
            res = client.check_decl(prove_decl(eval_name, heq.goal_ast, pf), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration(
                    "theorem", eval_name, heq.goal_ast, value_ast=pf, used_axioms=[], origin="search"
                )
                heldout_solved += 1
                eval_thm_id += 1

        total_wall_time_s = time.perf_counter() - t0
        heldout_time_s = time.perf_counter() - ho_t0

        # Axiom audit + independent Lean CLI verification
        decls = db.list_declarations()
        any_axioms = any(bool(d.get("used_axioms")) for d in decls)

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

        n_ho = len(heldout_bank)
        return {
            "system": system_name,
            "total_budget_sec": total_budget_sec,
            "discovery_time_s": round(discovery_time_s, 3),
            "heldout_time_s": round(heldout_time_s, 3),
            "total_wall_time_s": round(total_wall_time_s, 3),
            "discovery_theorems": len(proved_eqs),
            "concepts_formalized": len(concepts),
            "pruned_by_bg_normalizer": pruned_by_bg,
            "heldout_solved": heldout_solved,
            "heldout_attempted": heldout_attempted,
            "heldout_total": n_ho,
            "heldout_solve_rate": round(heldout_solved / n_ho, 4) if n_ho else 0.0,
            "kernel_calls": kernel_calls,
            "induction_attempts": effort_counter[0],
            "total_decls": len(decls),
            "any_axioms": any_axioms,
            "cli_verified": cli_ok,
            "cli_error": cli_err,
        }


# ---------------------------------------------------------------------------
# Aggregation & Markdown Report
# ---------------------------------------------------------------------------


def aggregate_results(
    records: list[dict[str, Any]],
    *,
    total_budget_sec: float,
) -> dict[str, Any]:
    by_grammar: dict[str, list[dict[str, Any]]] = {g: [] for g in ALL_GRAMMARS}
    for rec in records:
        by_grammar.setdefault(rec["grammar"], []).append(rec)

    def _summarize_slice(recs: list[dict[str, Any]], seed_offset: int) -> dict[str, Any]:
        sys_stats: dict[str, Any] = {}
        for sname in SYSTEM_NAMES:
            rates = [r["systems"][sname]["heldout_solve_rate"] for r in recs]
            solved = sum(r["systems"][sname]["heldout_solved"] for r in recs)
            total = sum(r["systems"][sname]["heldout_total"] for r in recs)
            disc = sum(r["systems"][sname]["discovery_theorems"] for r in recs)
            concepts = sum(r["systems"][sname]["concepts_formalized"] for r in recs)
            pruned = sum(r["systems"][sname]["pruned_by_bg_normalizer"] for r in recs)
            mean_t = sum(r["systems"][sname]["total_wall_time_s"] for r in recs) / max(1, len(recs))
            sys_stats[sname] = {
                "n_schemas": len(recs),
                "mean_heldout_solve_rate": round(sum(rates) / max(1, len(rates)), 4),
                "pooled_heldout_solved": solved,
                "pooled_heldout_total": total,
                "pooled_heldout_rate": round(solved / total, 4) if total else 0.0,
                "total_discovery_theorems": disc,
                "total_concepts_formalized": concepts,
                "total_pruned_by_bg": pruned,
                "mean_total_wall_time_s": round(mean_t, 3),
            }

        pairwise: dict[str, Any] = {}
        pairs = [
            ("MG_v4_Concept_vs_QuickSpec_2_Faithful", "MG_v4_Concept", "QuickSpec_2_Faithful"),
            ("MG_v3_Gen_vs_QuickSpec_2_Faithful", "MG_v3_Gen", "QuickSpec_2_Faithful"),
            ("MG_v4_Concept_vs_MG_v3_Gen", "MG_v4_Concept", "MG_v3_Gen"),
        ]
        for idx, (label, sa, sb) in enumerate(pairs):
            va = [r["systems"][sa]["heldout_solve_rate"] for r in recs]
            vb = [r["systems"][sb]["heldout_solve_rate"] for r in recs]
            pairwise[label] = compare_pair(va, vb, seed=20260420 + seed_offset * 100 + idx)

        return {"systems": sys_stats, "pairwise": pairwise}

    cli_passed = sum(
        1 for r in records for s in SYSTEM_NAMES if r["systems"][s]["cli_verified"]
    )
    cli_total = len(records) * len(SYSTEM_NAMES)
    any_axioms = any(
        r["systems"][s]["any_axioms"] for r in records for s in SYSTEM_NAMES
    )

    return {
        "experiment": "v42_level3_cross_grammar_quickspec",
        "foundation": "F1 (zero Nat, zero axioms)",
        "total_budget_sec": total_budget_sec,
        "n_schemas": len(records),
        "global_any_axioms": any_axioms,
        "cli_verified_passed": cli_passed,
        "cli_verified_total": cli_total,
        "cli_all_passed": cli_passed == cli_total,
        "overall": _summarize_slice(records, 0),
        "per_grammar": {
            g: _summarize_slice(by_grammar.get(g, []), idx + 1)
            for idx, g in enumerate(ALL_GRAMMARS)
            if by_grammar.get(g)
        },
        "schemas": records,
    }


def render_markdown_report(summary: dict[str, Any]) -> str:
    lines: list[str] = [
        "# MathGenesis v4.2: Level-3 Cross-Grammar Benchmark vs QuickSpec-2-Faithful",
        "",
        f"- **Foundation**: {summary['foundation']}",
        f"- **Schemas**: {summary['n_schemas']}",
        f"- **Matched TOTAL Wall-Clock Budget**: {summary['total_budget_sec']:.1f}s per schema per method (discovery + concept invention + held-out proving combined)",
        f"- **Global `used_axioms == []`**: `{not summary['global_any_axioms']}`",
        f"- **Independent Lean 4 CLI Verification**: `{summary['cli_verified_passed']}/{summary['cli_verified_total']}` passed (`all_passed={summary['cli_all_passed']}`)",
        "",
        "## Overall Summary",
        "",
        "| System | Mean Held-Out Rate | Pooled Held-Out | Discovery Thms | Concepts | BG-Pruned | Mean Total Wall (s) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for sname in SYSTEM_NAMES:
        st = summary["overall"]["systems"][sname]
        lines.append(
            f"| {sname} | {st['mean_heldout_solve_rate']:.4f} | "
            f"{st['pooled_heldout_solved']}/{st['pooled_heldout_total']} ({st['pooled_heldout_rate']:.4f}) | "
            f"{st['total_discovery_theorems']} | {st['total_concepts_formalized']} | "
            f"{st['total_pruned_by_bg']} | {st['mean_total_wall_time_s']:.2f} |"
        )

    lines.extend([
        "",
        "## Overall Pairwise Comparisons (Held-Out Solve Rate)",
        "",
        "| Comparison | W-L-T | Mean Diff | Paired Bootstrap 95% CI | Exact Sign-Test p | Wilcoxon p (n_nz) |",
        "|---|---|---:|---|---:|---:|",
    ])
    for label, pw in summary["overall"]["pairwise"].items():
        lo, hi = pw["bootstrap_95ci"]
        lines.append(
            f"| {label} | {pw['wlt']} | {pw['mean_diff']:+.4f} | [{lo:+.4f}, {hi:+.4f}] | "
            f"{pw['sign_test_p_two_sided']:.6f} | {pw['wilcoxon_p_two_sided']:.6f} ({pw['wilcoxon_n_nonzero']}) |"
        )

    lines.extend(["", "## Per-Grammar Breakdown (G1_left_rec, G2_right_rec, G3_nested_accum)", ""])
    for g, gdata in summary["per_grammar"].items():
        lines.append(f"### Grammar: `{g}` (n={gdata['systems'][SYSTEM_NAMES[0]]['n_schemas']})")
        lines.append("")
        lines.append("| System | Mean Held-Out Rate | Pooled Held-Out | Discovery Thms | Concepts |")
        lines.append("|---|---:|---:|---:|---:|")
        for sname in SYSTEM_NAMES:
            st = gdata["systems"][sname]
            lines.append(
                f"| {sname} | {st['mean_heldout_solve_rate']:.4f} | "
                f"{st['pooled_heldout_solved']}/{st['pooled_heldout_total']} ({st['pooled_heldout_rate']:.4f}) | "
                f"{st['total_discovery_theorems']} | {st['total_concepts_formalized']} |"
            )
        lines.append("")
        pw = gdata["pairwise"]["MG_v4_Concept_vs_QuickSpec_2_Faithful"]
        lo, hi = pw["bootstrap_95ci"]
        lines.append(
            f"- `MG_v4_Concept` vs `QuickSpec_2_Faithful`: **{pw['wlt']}**, "
            f"mean diff `{pw['mean_diff']:+.4f}`, 95% CI `[{lo:+.4f}, {hi:+.4f}]`, "
            f"sign-test `p={pw['sign_test_p_two_sided']:.6f}`, Wilcoxon `p={pw['wilcoxon_p_two_sided']:.6f}`."
        )
        lines.append("")

    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(
        description="MathGenesis v4.2 Level-3 Cross-Grammar Benchmark vs QuickSpec-2-Faithful"
    )
    parser.add_argument("--max-schemas", type=int, default=60, help="Number of schemas (default: 60)")
    parser.add_argument(
        "--total-budget-sec",
        type=float,
        default=15.0,
        help="Matched TOTAL wall-clock budget (discovery + held-out proving) per schema per method",
    )
    parser.add_argument("--out-dir", type=str, default="runs/v42_level3_quickspec", help="Output directory")
    parser.add_argument("--smoke", action="store_true", help="Smoke test: 3 schemas (1 per grammar), 4s budget")
    parser.add_argument("--no-cli", action="store_true", help="Skip independent Lean CLI verification")
    args = parser.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_path = out_dir / "checkpoints.jsonl"

    if args.smoke:
        suite = generate_level3_schema_suite(n_standard=3, n_g1_fresh=0, n_g2=0, n_g3=0)
        total_budget = min(args.total_budget_sec, 4.0) if args.total_budget_sec == 15.0 else args.total_budget_sec
    else:
        suite = generate_level3_schema_suite()[: args.max_schemas]
        total_budget = args.total_budget_sec

    # Load existing checkpoints if resuming
    completed: dict[str, dict[str, Any]] = {}
    if ckpt_path.exists():
        for line in ckpt_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                rec = json.loads(line)
                completed[rec["schema_id"]] = rec

    records: list[dict[str, Any]] = []
    for idx, spec in enumerate(suite, start=1):
        sid = spec["schema_id"]
        if sid in completed:
            print(f"[{idx}/{len(suite)}] {sid} ({spec['grammar']} {spec['arity_sig']}) -> CACHED")
            records.append(completed[sid])
            continue

        print(
            f"[{idx}/{len(suite)}] {sid} ({spec['grammar']} {spec['arity_sig']}, budget={total_budget:.1f}s)...",
            flush=True,
        )
        frozen_schema, frozen_ops, heldout_bank = freeze_schema_environment(spec)
        sys_results: dict[str, Any] = {}
        for sname in SYSTEM_NAMES:
            lean_path = out_dir / "cli_exports" / f"{sid}_{sname}.lean"
            sys_results[sname] = run_single_system_matched_total_budget(
                spec,
                frozen_schema,
                frozen_ops,
                heldout_bank,
                system_name=sname,
                total_budget_sec=total_budget,
                lean_export_path=lean_path,
                verify_cli=not args.no_cli,
            )
            sr = sys_results[sname]
            print(
                f"    {sname:22s}: ho={sr['heldout_solved']}/{sr['heldout_total']} "
                f"({sr['heldout_solve_rate']:.2f}) disc={sr['discovery_theorems']} "
                f"c={sr['concepts_formalized']} t={sr['total_wall_time_s']:.2f}s cli={sr['cli_verified']}",
                flush=True,
            )

        rec = {
            "schema_id": sid,
            "arity_sig": list(spec["arity_sig"]),
            "grammar": spec["grammar"],
            "split": spec["split"],
            "num_ops": len(frozen_ops),
            "heldout_total": len(heldout_bank),
            "systems": sys_results,
        }
        with ckpt_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        records.append(rec)

    summary = aggregate_results(records, total_budget_sec=total_budget)
    (out_dir / "level3_quickspec_summary.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8"
    )
    (out_dir / "level3_quickspec_report.md").write_text(
        render_markdown_report(summary), encoding="utf-8"
    )
    print(f"Done! Summary written to {out_dir / 'level3_quickspec_summary.json'}")


if __name__ == "__main__":
    main()
