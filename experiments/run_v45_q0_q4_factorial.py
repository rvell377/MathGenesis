r"""MathGenesis v4.5: 2x2 Factorial ({Random, Enum} x {weak, factor}) + 3 Reference Conditions (Q0, Q1, Q4) Ablation Study.

Resolves v4.3/v4.4 Audit confounding and timing/statistical rigor items by separating search strategy
(random sampling vs. deterministic enumeration vs. behavioral partition)
from algebraic requirement (weak idempotence+cong2 vs. left-factorization):

7 Conditions (2x2 Factorial + 3 Reference Conditions):
  - Q0 (Ref):       No quotient (baseline induction + concrete lemmas only)
  - Q1 (Ref):       Constant normalizer phi(x) = c0 (asserts 100% two_sided, 0% non-degenerate)
  - Q2_weak (2x2):  Random sampling (idem + cong2 only, multi-seed)
  - Q3_weak (2x2):  Direct enumeration (idem + cong2 only)
  - Q2_factor (2x2): Random sampling (idem + cong2 + factor_left, multi-seed)
  - Q3_factor (2x2): Direct enumeration (idem + cong2 + factor_left)
  - Q4 (Ref):       MathGenesis observational behavioral partition + synthesis

Fairness & Rigor Upgrades (v4.5):
  - Retry on Lean proof failure for Q2_*/Q3_* up to max_candidates & max_lean_retries
  - Q4 diagnostic candidate re-scan isolated OUTSIDE search_time_sec and wall_time_sec
  - v4.5 5-certificate non-degeneracy (incl. CertNonIdentityPhi) & strict Lean theorem guards
  - Clean held-out gain breakdown into certified_non_degenerate vs. proved_right_projection
  - Multi-seed mean +- SD for Q2_weak and Q2_factor
  - Op-level Exact Paired Sign Test + Schema-level Cluster Bootstrap 95% CI
    + Schema-level Paired Permutation Test (10,000 perms)
    + Schema x Seed 2-Stage Hierarchical Bootstrap 95% CI (10,000 boots, for Q2_weak / Q2_factor)
  - 100% independent Lean 4 CLI verification on all committed declarations
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import product
import json
import math
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, arrow, ast_size, const, define_decl, prove_decl
from engine.concept_invention import (
    BehavioralPartition,
    ConceptLaw,
    InventedConcept,
    _candidate_phi_branch_options,
    _matches_partition_and_factorization,
    _sample_check_eq,
    build_decl_lookup,
    build_shared_base_names,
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
    _build_recursor_op_ast,
    _sym_reduce,
    _sym_size,
    declare_infinite_schema,
    discover_infinite_theorems,
    enumerate_closed_samples,
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.quotient_algebra import (
    QuotientAlgebra,
    collect_lemma_exclude_keys,
    compute_global_unified_mdl_and_pareto,
    discover_quotient_algebra,
    prove_by_quotient_lifting,
)
from engine.relation_engine import ensure_f1_eq_helpers
from experiments.run_v42_quotient_and_mdl import (
    _synthesize_extra_grammar_ops,
    build_schema_bank,
)
from experiments.run_v44_quotient_and_mdl import (
    _exact_two_sided_sign_p,
)


def _git_commit_short() -> str:
    try:
        return subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, text=True).strip()
    except Exception:
        return "unknown"


def _cluster_bootstrap_mean_diff_ci(
    schema_diffs: list[float],
    *,
    n_boot: int = 10000,
    seed: int = 4410,
) -> dict[str, Any]:
    """Schema-level cluster bootstrap 95% CI for total (sum) and per-schema mean difference."""
    if not schema_diffs:
        return {"total_diff": 0.0, "ci95_total": [0.0, 0.0], "mean_per_schema": 0.0, "ci95_mean": [0.0, 0.0]}
    rng = random.Random(seed)
    n = len(schema_diffs)
    tot = sum(schema_diffs)
    boots: list[float] = []
    for _ in range(n_boot):
        s = 0.0
        for _ in range(n):
            s += schema_diffs[rng.randrange(n)]
        boots.append(s)
    boots.sort()
    lo = boots[int(0.025 * n_boot)]
    hi = boots[int(0.975 * n_boot)]
    return {
        "total_diff": round(tot, 4),
        "ci95_total": [round(lo, 4), round(hi, 4)],
        "mean_per_schema": round(tot / n, 4),
        "ci95_mean": [round(lo / n, 4), round(hi / n, 4)],
    }


def _schema_paired_permutation_test(
    schema_diffs: list[float],
    *,
    n_perm: int = 10000,
    seed: int = 4510,
) -> dict[str, Any]:
    """Two-sided schema-level paired sign-flip permutation test (10,000 permutations)."""
    if not schema_diffs:
        return {"observed_total_diff": 0.0, "n_permutations": n_perm, "p_value": 1.0}
    obs_total = sum(schema_diffs)
    obs_abs = abs(obs_total)
    if obs_abs < 1e-12:
        return {"observed_total_diff": 0.0, "n_permutations": n_perm, "p_value": 1.0}
    rng = random.Random(seed)
    ge_count = 0
    for _ in range(n_perm):
        s = 0.0
        for d in schema_diffs:
            s += d if rng.getrandbits(1) else -d
        if abs(s) >= obs_abs - 1e-12:
            ge_count += 1
    p_val = (ge_count + 1) / (n_perm + 1)
    return {
        "observed_total_diff": round(obs_total, 4),
        "n_permutations": n_perm,
        "p_value": round(p_val, 6),
    }


def _hierarchical_bootstrap_ci(
    schema_seed_diffs: list[list[float]],
    *,
    n_boot: int = 10000,
    seed: int = 4520,
) -> dict[str, Any]:
    """Two-stage hierarchical bootstrap 95% CI (outer: resample schemas; inner: resample seeds)."""
    if not schema_seed_diffs:
        return {
            "n_boot": n_boot,
            "n_schemas": 0,
            "n_seeds": 0,
            "total_diff": 0.0,
            "ci95_total": [0.0, 0.0],
            "mean_per_schema": 0.0,
            "ci95_mean": [0.0, 0.0],
        }
    rng = random.Random(seed)
    n_schemas = len(schema_seed_diffs)
    n_seeds = len(schema_seed_diffs[0])
    obs_tot = sum(sum(row) / n_seeds for row in schema_seed_diffs)

    boots: list[float] = []
    for _ in range(n_boot):
        s_tot = 0.0
        for _ in range(n_schemas):
            row = schema_seed_diffs[rng.randrange(n_schemas)]
            seed_sum = 0.0
            for _ in range(n_seeds):
                seed_sum += row[rng.randrange(n_seeds)]
            s_tot += seed_sum / n_seeds
        boots.append(s_tot)
    boots.sort()
    lo = boots[int(0.025 * n_boot)]
    hi = boots[int(0.975 * n_boot)]
    return {
        "n_boot": n_boot,
        "n_schemas": n_schemas,
        "n_seeds": n_seeds,
        "total_diff": round(obs_tot, 4),
        "ci95_total": [round(lo, 4), round(hi, 4)],
        "mean_per_schema": round(obs_tot / n_schemas, 4),
        "ci95_mean": [round(lo / n_schemas, 4), round(hi / n_schemas, 4)],
    }


def _passes_candidate_filter(
    schema: InfiniteSchema,
    op: RecursiveOp,
    branches: tuple[SymTerm, ...],
    samples: tuple[SymTerm, ...],
    extra_ops: dict[str, RecursiveOp],
    *,
    require_factor_left: bool = False,
    require_non_identity: bool = True,
    require_non_constant: bool = True,
) -> tuple[bool, str]:
    """Check if candidate phi branches pass sample idempotence, two-sided congruence,
    and (optionally) left factorization f(phi x, y) == f(x, y).
    """
    tmp_name = f"__cand_phi_{schema.name}"
    tmp_phi = RecursiveOp(tmp_name, schema.name, 1, branches, const(tmp_name))
    omap = {**extra_ops, op.name: op, tmp_name: tmp_phi}
    probe = samples[: min(len(samples), 8)]

    phi_vals = {s: _sym_reduce(("op", tmp_name, (s,)), omap) for s in probe}
    if require_non_identity and all(phi_vals[s] == s for s in probe):
        return False, "identity"
    if require_non_constant and len(set(phi_vals.values())) < 2:
        return False, "constant"

    for s in probe:
        if _sym_reduce(("op", tmp_name, (phi_vals[s],)), omap) != phi_vals[s]:
            return False, "not_idem"

    p6 = probe[: min(len(probe), 6)]
    for x in p6:
        px = phi_vals[x]
        for y in p6:
            py = phi_vals[y]
            lhs = _sym_reduce(("op", tmp_name, (("op", op.name, (px, py)),)), omap)
            rhs = _sym_reduce(("op", tmp_name, (("op", op.name, (x, y)),)), omap)
            if lhs != rhs:
                return False, "no_cong2"

    if require_factor_left:
        for x in p6:
            px = phi_vals[x]
            for y in p6:
                lhs = _sym_reduce(("op", op.name, (px, y)), omap)
                rhs = _sym_reduce(("op", op.name, (x, y)), omap)
                if lhs != rhs:
                    return False, "no_factor_left"

    return True, "ok"


def _count_q4_candidates_evaluated(
    schema: InfiniteSchema,
    op: RecursiveOp,
    partition: BehavioralPartition,
    *,
    max_candidates: int = 1000,
) -> int:
    """Mirror `synthesize_invariant_map` candidate scan to report exact candidates evaluated by Q4."""
    branch_opts = _candidate_phi_branch_options(schema)
    all_combos: list[tuple[SymTerm, ...]] = []
    for combo in product(*branch_opts):
        all_combos.append(combo)
        if len(all_combos) >= max_candidates:
            break
    all_combos.sort(key=lambda c: (sum(_sym_size(b) for b in c), str(c)))

    tested = 0
    for combo in all_combos:
        tested += 1
        k_ok, f_ok = _matches_partition_and_factorization(combo, schema, op, partition)
        if k_ok and f_ok:
            return tested
    return tested


def _formalize_direct_phi_as_concept(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    branches: tuple[SymTerm, ...],
    samples: tuple[SymTerm, ...],
    extra_ops: dict[str, RecursiveOp],
    *,
    concept_id: int,
) -> InventedConcept | None:
    """Formalize an arbitrary candidate phi (for Q1/Q2_*/Q3_*) into an InventedConcept
    using the exact same Lean 4 declaration and law-proving machinery as Q4.
    """
    T = const(schema.name)
    phi_name = f"MG.Concept.Phi_{concept_id:04d}"
    phi_ty = arrow(T, T)
    phi_ast = _build_recursor_op_ast(schema, 1, branches)
    res_def = client.check_decl(define_decl(phi_name, phi_ty, phi_ast), commit=True)
    if not res_def.get("ok") or res_def.get("used_axioms"):
        return None
    db.record_declaration("def", phi_name, phi_ty, value_ast=phi_ast, used_axioms=[], origin="abstraction")
    phi_op = RecursiveOp(phi_name, schema.name, 1, branches, phi_ast)
    ops_map = {**extra_ops, op.name: op, phi_name: phi_op}

    v0: SymTerm = ("var", "v0")
    v1: SymTerm = ("var", "v1")
    phi_v0: SymTerm = ("op", phi_name, (v0,))
    phi_v1: SymTerm = ("op", phi_name, (v1,))
    f_v0_v1: SymTerm = ("op", op.name, (v0, v1))

    laws: dict[str, ConceptLaw] = {}
    proved_eqs: list[ProvedEquation] = []
    overhead = ast_size(phi_ty) + ast_size(phi_ast)

    specs = [
        ("idem", f"MG.Concept.Idem_{concept_id:04d}", 1, ("op", phi_name, (phi_v0,)), phi_v0),
        ("factor_left", f"MG.Concept.FactorL_{concept_id:04d}", 2, ("op", op.name, (phi_v0, v1)), f_v0_v1),
        ("factor_right", f"MG.Concept.FactorR_{concept_id:04d}", 2, ("op", op.name, (v0, phi_v1)), f_v0_v1),
        ("img_right", f"MG.Concept.ImgR_{concept_id:04d}", 2, ("op", phi_name, (f_v0_v1,)), phi_v1),
        ("img_left", f"MG.Concept.ImgL_{concept_id:04d}", 2, ("op", phi_name, (f_v0_v1,)), phi_v0),
    ]
    for kind, tname, nv, lhs, rhs in specs:
        if not _sample_check_eq(nv, lhs, rhs, ops_map, samples):
            continue
        pf, meth = prove_equation_by_induction(schema, ops_map, nv, lhs, rhs, proved_eqs, allow_induction=True)
        if pf is None:
            continue
        g_ast = _build_eq_goal_ast(schema, nv, lhs, rhs)
        r = client.check_decl(prove_decl(tname, g_ast, pf), commit=True)
        if r.get("ok") and not r.get("used_axioms"):
            db.record_declaration("theorem", tname, g_ast, value_ast=pf, used_axioms=[], origin="abstraction")
            sz = ast_size(g_ast) + ast_size(pf)
            overhead += sz
            laws[kind] = ConceptLaw(kind, tname, nv, g_ast, pf, lhs, rhs, meth, sz)
            proved_eqs.append(ProvedEquation(tname, schema.name, nv, lhs, rhs, g_ast, meth))

    dummy_part = BehavioralPartition(
        schema_name=schema.name,
        op_name=op.name,
        side="left",
        sample_size=len(samples),
        num_classes=len(samples),
        compression_ratio=1.0,
        triggered=True,
        samples=samples,
        probe=samples[: min(len(samples), 6)],
        class_ids=tuple(range(len(samples))),
    )
    return InventedConcept(
        concept_id=concept_id,
        schema=schema,
        op=op,
        side="left",
        partition=dummy_part,
        phi=phi_op,
        phi_decl_size=ast_size(phi_ty) + ast_size(phi_ast),
        ker_name="",
        ker_decl_size=0,
        laws=laws,
        proved_equations=tuple(proved_eqs),
        overhead_ast_size=overhead,
    )


def _search_and_certify_direct(
    cond: str,
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    samples: tuple[SymTerm, ...],
    all_ops_map: dict[str, RecursiveOp],
    baseline_lemmas: list[ProvedEquation],
    *,
    concept_id_ref: list[int],
    quot_id_ref: list[int],
    max_candidates: int,
    max_lean_retries: int,
    rng: random.Random,
) -> tuple[InventedConcept | None, QuotientAlgebra | None, str | None, int, int]:
    """Search candidate phi for Q1 / Q2_weak / Q3_weak / Q2_factor / Q3_factor
    with retry-on-Lean-proof-failure up to (max_candidates, max_lean_retries).

    Returns (best_concept, best_qa, best_ckey, candidates_tested, lean_attempts).
    """
    if cond == "Q1":
        base_idx = next((i for i, a in enumerate(schema.arity_sig) if a == 0), 0)
        const_branches = tuple(("ctor", base_idx, ()) for _ in schema.arity_sig)
        concept_id_ref[0] += 1
        cid = concept_id_ref[0]
        concept = _formalize_direct_phi_as_concept(
            client, db, schema, op, const_branches, samples, all_ops_map, concept_id=cid
        )
        if concept is None:
            return None, None, None, 1, 1
        quot_id_ref[0] += 1
        qa = discover_quotient_algebra(
            client,
            db,
            concept,
            quot_id=quot_id_ref[0],
            baseline_lemmas=baseline_lemmas,
            extra_ops=all_ops_map,
            try_two_sided_resynthesis=False,
            certify_refutations=True,
            certify_degeneracy=True,
        )
        return concept, qa, f"concept_{cid:04d}", 1, 1

    require_factor = cond.endswith("_factor")
    is_random = cond.startswith("Q2_")
    opts = _candidate_phi_branch_options(schema)

    if not is_random:
        # Deterministic enumeration over the exact same bounded syntax space, sorted by syntactic size
        all_combos: list[tuple[SymTerm, ...]] = []
        for combo in product(*opts):
            all_combos.append(combo)
            if len(all_combos) >= max_candidates:
                break
        all_combos.sort(key=lambda c: (sum(_sym_size(b) for b in c), str(c)))
        cand_iter = iter(all_combos)
    else:
        cand_iter = None

    tested = 0
    lean_attempts = 0
    seen_lean: set[tuple[SymTerm, ...]] = set()
    best_concept: InventedConcept | None = None
    best_qa: QuotientAlgebra | None = None
    best_ckey: str | None = None

    while tested < max_candidates and lean_attempts < max_lean_retries:
        if is_random:
            combo = tuple(rng.choice(o_list) for o_list in opts)
        else:
            assert cand_iter is not None
            try:
                combo = next(cand_iter)
            except StopIteration:
                break

        tested += 1
        if combo in seen_lean:
            continue
        ok, _ = _passes_candidate_filter(
            schema,
            op,
            combo,
            samples,
            all_ops_map,
            require_factor_left=require_factor,
            require_non_identity=True,
            require_non_constant=True,
        )
        if not ok:
            continue

        seen_lean.add(combo)
        lean_attempts += 1
        concept_id_ref[0] += 1
        cid = concept_id_ref[0]
        concept = _formalize_direct_phi_as_concept(
            client, db, schema, op, combo, samples, all_ops_map, concept_id=cid
        )
        if concept is None:
            continue
        quot_id_ref[0] += 1
        qa = discover_quotient_algebra(
            client,
            db,
            concept,
            quot_id=quot_id_ref[0],
            baseline_lemmas=baseline_lemmas,
            extra_ops=all_ops_map,
            try_two_sided_resynthesis=False,
            certify_refutations=True,
            certify_degeneracy=True,
        )
        if best_qa is None:
            best_concept, best_qa, best_ckey = concept, qa, f"concept_{cid:04d}"
        if qa.classification == "two_sided_quotient_algebra":
            return concept, qa, f"concept_{cid:04d}", tested, lean_attempts

    return best_concept, best_qa, best_ckey, tested, lean_attempts


def _run_single_condition(
    cond: str,
    schema_bank: list[tuple[str, tuple[int, ...]]],
    out_dir: Path,
    *,
    seed: int = 4401,
    max_candidates: int = 1000,
    max_lean_retries: int = 5,
    max_heldout_per_op: int = 10,
) -> dict[str, Any]:
    run_tag = f"{cond}_s{seed}" if cond.startswith("Q2_") else cond
    db_path = out_dir / f"factorial_{run_tag}.db"
    if db_path.exists():
        db_path.unlink()

    rng = random.Random(seed)
    t_start = time.perf_counter()
    t_search_total = 0.0
    t_rescan_total = 0.0
    total_candidates_tested = 0
    total_lean_attempts = 0

    clean_op_records: list[dict[str, Any]] = []
    per_op_records: list[dict[str, Any]] = []
    global_shared_base: set[str] = set()

    concept_id_ref = [0]
    quot_id_ref = [0]
    eval_thm_id = 1
    eval_proofs_committed = 0

    total_ops = 0
    concepts_found = 0
    two_sided_total = 0
    cert_non_deg_two_sided = 0
    right_proj_two_sided = 0
    const_two_sided = 0
    other_deg_two_sided = 0
    lean_ts_classes: Counter[str] = Counter()
    elev_non_deg_ts = 0
    assoc_elev_non_deg_ts = 0
    elev_right_proj_ts = 0
    elev_total = 0

    clean_total = 0
    clean_base_proved = 0
    clean_aug_proved = 0
    clean_cq_only = 0
    clean_cq_only_non_deg = 0
    clean_cq_only_right_proj = 0
    clean_cq_only_other = 0

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(
            f"v45_factorial_{run_tag}",
            "F1",
            classical_axioms=[],
            seed=seed,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)

        for s_idx, (_, arity_sig) in enumerate(schema_bank, start=1):
            schema_name = f"MG.T{s_idx:03d}"
            schema = declare_infinite_schema(client, db, name=schema_name, arity_sig=arity_sig)
            base_ops = synthesize_grammar_ops(client, db, schema, max_unary=1, max_binary=6, start_op_id=s_idx * 100)
            extra_tagged = _synthesize_extra_grammar_ops(
                client, db, schema, base_ops, start_op_id=s_idx * 100 + 50, max_shallow=2, max_nested=2
            )
            all_ops = list(base_ops) + [op for _, op in extra_tagged]
            all_ops_map = {o.name: o for o in all_ops}
            baseline_lemmas, _ = discover_infinite_theorems(client, db, schema, all_ops, start_thm_id=s_idx * 1000)
            excl_keys = collect_lemma_exclude_keys(baseline_lemmas)
            samples = tuple(enumerate_closed_samples(schema, max_depth=3, max_samples=12))

            tagged_bops = [("left_rec", o) for o in base_ops if o.arity == 2] + extra_tagged
            for _, op in tagged_bops:
                total_ops += 1
                global_shared_base |= set(build_shared_base_names(schema, op, db))
                for uo in base_ops:
                    if uo.arity == 1:
                        global_shared_base.add(uo.name)

                heldout_clean = generate_heldout_equations(
                    schema, op, exclude_keys=excl_keys, max_equations=max_heldout_per_op
                )

                concept: InventedConcept | None = None
                qa: QuotientAlgebra | None = None
                ckey: str | None = None
                op_cands = 0
                op_lean_tries = 0

                chosen_part: BehavioralPartition | None = None
                ts0 = time.perf_counter()
                if cond == "Q4":
                    part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
                    part_r = detect_behavioral_partition(schema, op, side="right", max_depth=3, max_samples=12)
                    chosen_part = part_l if part_l.triggered else (part_r if part_r.triggered else None)
                    if chosen_part is not None:
                        concept_id_ref[0] += 1
                        cid = concept_id_ref[0]
                        concept = formalize_and_prove_concept(
                            client, db, schema, op, chosen_part, concept_id=cid, max_candidates=max_candidates
                        )
                        if concept is not None:
                            op_lean_tries = 1
                            ckey = f"concept_{cid:04d}"
                            quot_id_ref[0] += 1
                            qa = discover_quotient_algebra(
                                client,
                                db,
                                concept,
                                quot_id=quot_id_ref[0],
                                baseline_lemmas=baseline_lemmas,
                                extra_ops=all_ops_map,
                                try_two_sided_resynthesis=False,
                                certify_refutations=True,
                                certify_degeneracy=True,
                            )
                elif cond in ("Q1", "Q2_weak", "Q3_weak", "Q2_factor", "Q3_factor"):
                    concept, qa, ckey, op_cands, op_lean_tries = _search_and_certify_direct(
                        cond,
                        client,
                        db,
                        schema,
                        op,
                        samples,
                        all_ops_map,
                        baseline_lemmas,
                        concept_id_ref=concept_id_ref,
                        quot_id_ref=quot_id_ref,
                        max_candidates=max_candidates,
                        max_lean_retries=max_lean_retries,
                        rng=rng,
                    )
                t_search_total += time.perf_counter() - ts0
                if cond == "Q4" and chosen_part is not None:
                    tr0 = time.perf_counter()
                    op_cands = _count_q4_candidates_evaluated(
                        schema, op, chosen_part, max_candidates=max_candidates
                    )
                    t_rescan_total += time.perf_counter() - tr0
                total_candidates_tested += op_cands
                total_lean_attempts += op_lean_tries

                op_two_sided = 0
                op_cert_non_deg = 0
                op_non_deg_elev = 0
                deg_c: str | None = None
                if concept is not None:
                    concepts_found += 1
                if qa is not None:
                    deg_c = qa.degeneracy_certification.get("degeneracy_class")
                    if qa.classification == "two_sided_quotient_algebra":
                        two_sided_total += 1
                        op_two_sided = 1
                        lean_ts_classes[qa.lean_certified_algebraic_class] += 1
                        if deg_c == "certified_non_degenerate":
                            cert_non_deg_two_sided += 1
                            op_cert_non_deg = 1
                        elif deg_c == "proved_right_projection":
                            right_proj_two_sided += 1
                        elif deg_c in ("proved_constant_phi", "proved_constant_op"):
                            const_two_sided += 1
                        else:
                            other_deg_two_sided += 1

                    for ek in qa.elevated_law_kinds:
                        elev_total += 1
                        if qa.classification == "two_sided_quotient_algebra" and deg_c == "certified_non_degenerate":
                            elev_non_deg_ts += 1
                            op_non_deg_elev += 1
                            if ek == "assoc":
                                assoc_elev_non_deg_ts += 1
                        elif qa.classification == "two_sided_quotient_algebra" and deg_c == "proved_right_projection":
                            elev_right_proj_ts += 1

                # Clean held-out evaluation
                op_lemmas = [
                    lem for lem in baseline_lemmas if lem.schema_name == schema.name and op.name in str(lem.goal_ast)
                ]
                goals_eval: list[dict[str, Any]] = []
                op_clean_tot = 0
                op_clean_gain = 0
                op_clean_gain_nd = 0
                op_clean_gain_rp = 0
                for eq in heldout_clean:
                    clean_total += 1
                    op_clean_tot += 1
                    pf_b, _ = prove_equation_by_induction(
                        schema, all_ops_map, eq.num_vars, eq.lhs_sym, eq.rhs_sym, op_lemmas, allow_induction=True
                    )
                    if pf_b is not None:
                        rb = client.check_decl(prove_decl(f"MG.AblB_{eval_thm_id:06d}", eq.goal_ast, pf_b), commit=True)
                        eval_thm_id += 1
                        if rb.get("ok") and not rb.get("used_axioms"):
                            eval_proofs_committed += 1
                        else:
                            pf_b = None

                    pf_c: Term | None = None
                    if concept is not None:
                        pf_cc, _ = prove_by_concept_rewriting(concept, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_cc is not None:
                            rc = client.check_decl(prove_decl(f"MG.AblC_{eval_thm_id:06d}", eq.goal_ast, pf_cc), commit=True)
                            eval_thm_id += 1
                            if rc.get("ok") and not rc.get("used_axioms"):
                                pf_c = pf_cc
                                eval_proofs_committed += 1

                    pf_q: Term | None = None
                    if qa is not None:
                        pf_qc, _ = prove_by_quotient_lifting(qa, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
                        if pf_qc is not None:
                            rq = client.check_decl(prove_decl(f"MG.AblQ_{eval_thm_id:06d}", eq.goal_ast, pf_qc), commit=True)
                            eval_thm_id += 1
                            if rq.get("ok") and not rq.get("used_axioms"):
                                pf_q = pf_qc
                                eval_proofs_committed += 1

                    if pf_b is not None:
                        clean_base_proved += 1
                    if pf_b is not None or pf_c is not None or pf_q is not None:
                        clean_aug_proved += 1
                    if pf_b is None and (pf_c is not None or pf_q is not None):
                        clean_cq_only += 1
                        op_clean_gain += 1
                        if qa is not None and qa.classification == "two_sided_quotient_algebra":
                            if deg_c == "certified_non_degenerate":
                                clean_cq_only_non_deg += 1
                                op_clean_gain_nd += 1
                            elif deg_c == "proved_right_projection":
                                clean_cq_only_right_proj += 1
                                op_clean_gain_rp += 1
                            else:
                                clean_cq_only_other += 1
                        else:
                            clean_cq_only_other += 1

                    goals_eval.append(
                        {
                            "goal_ast": eq.goal_ast,
                            "baseline_proof_ast": pf_b,
                            "concept_proof_ast": pf_c,
                            "quotient_proof_ast": pf_q,
                        }
                    )

                clean_op_records.append({"op_key": f"{schema.name}:{op.name}", "concept_key": ckey, "goals": goals_eval})
                per_op_records.append(
                    {
                        "schema_name": schema.name,
                        "op_key": f"{schema.name}:{op.name}",
                        "two_sided": op_two_sided,
                        "cert_non_deg": op_cert_non_deg,
                        "non_deg_elev": op_non_deg_elev,
                        "clean_total": op_clean_tot,
                        "clean_gain": op_clean_gain,
                        "clean_gain_non_deg": op_clean_gain_nd,
                        "clean_gain_right_proj": op_clean_gain_rp,
                    }
                )

        # Q1 mandatory audit assertion (§4)
        if cond == "Q1":
            assert two_sided_total == total_ops, (
                f"Q1 Audit §4 assertion failed: two_sided_quotient_algebra={two_sided_total} != total_ops={total_ops}"
            )
            assert cert_non_deg_two_sided == 0, (
                f"Q1 Audit §4 assertion failed: certified_non_degenerate={cert_non_deg_two_sided} != 0"
            )
            assert const_two_sided == total_ops, (
                f"Q1 Audit §4 assertion failed: proved_constant_phi={const_two_sided} != total_ops={total_ops}"
            )

        all_decls = build_decl_lookup(db)
        exact_mdl = compute_global_unified_mdl_and_pareto(clean_op_records, all_decls, global_shared_base, strict=True)
        exp = client.export_lean()
        cli_ok = False
        cli_msg = ""
        if exp.get("ok"):
            lean_file = out_dir / f"v45_factorial_{run_tag}.lean"
            lean_file.write_text(exp["source"], encoding="utf-8")
            cli_ok, cli_msg = verify_lean_file_cli(exp["source"])

    sg = exact_mdl["shared_goal_closure_mdl"]
    wall_time = round((time.perf_counter() - t_start) - t_rescan_total, 3)
    return {
        "condition": cond,
        "run_tag": run_tag,
        "seed": seed,
        "total_ops": total_ops,
        "concepts_formalized": concepts_found,
        "two_sided_quotients": two_sided_total,
        "certified_non_degenerate_two_sided": cert_non_deg_two_sided,
        "right_projection_two_sided": right_proj_two_sided,
        "constant_two_sided": const_two_sided,
        "other_deg_two_sided": other_deg_two_sided,
        "lean_certified_two_sided_classes": dict(lean_ts_classes),
        "elevations_certified_non_deg_two_sided": elev_non_deg_ts,
        "assoc_elevations_certified_non_deg_two_sided": assoc_elev_non_deg_ts,
        "elevations_right_proj_two_sided": elev_right_proj_ts,
        "elevations_total": elev_total,
        "clean_heldout_total": clean_total,
        "clean_baseline_proved": clean_base_proved,
        "clean_augmented_proved": clean_aug_proved,
        "clean_cq_only_gains": clean_cq_only,
        "clean_cq_only_non_deg": clean_cq_only_non_deg,
        "clean_cq_only_right_proj": clean_cq_only_right_proj,
        "clean_cq_only_other": clean_cq_only_other,
        "exact_mdl_baseline_ast": sg["baseline"]["total_mdl_ast"],
        "exact_mdl_opt_ast": sg["global_optimized_concept"]["total_mdl_ast"],
        "exact_mdl_is_exact_over_retained": sg["is_exact_over_retained_candidates"],
        "exact_mdl_selected_concepts": len(sg["selected_concepts"]),
        "candidates_tested": total_candidates_tested,
        "lean_attempts": total_lean_attempts,
        "search_time_sec": round(t_search_total, 3),
        "wall_time_sec": wall_time,
        "q4_rescan_time_sec": round(t_rescan_total, 3),
        "eval_proofs_committed": eval_proofs_committed,
        "lean_cli_verified": cli_ok,
        "lean_cli_output": "ok" if cli_ok else cli_msg[:500],
        "per_op_records": per_op_records,
    }


def _aggregate_multiseed(cond: str, runs: list[dict[str, Any]]) -> dict[str, Any]:
    """Aggregate multi-seed runs for Q2_weak / Q2_factor into mean +- SD and op-level mean map."""
    metrics = [
        "concepts_formalized",
        "two_sided_quotients",
        "certified_non_degenerate_two_sided",
        "right_projection_two_sided",
        "constant_two_sided",
        "elevations_certified_non_deg_two_sided",
        "assoc_elevations_certified_non_deg_two_sided",
        "clean_augmented_proved",
        "clean_cq_only_gains",
        "clean_cq_only_non_deg",
        "clean_cq_only_right_proj",
        "exact_mdl_opt_ast",
        "candidates_tested",
        "lean_attempts",
        "search_time_sec",
        "wall_time_sec",
    ]
    agg: dict[str, Any] = {
        "condition": cond,
        "num_seeds": len(runs),
        "seeds": [r["seed"] for r in runs],
        "total_ops": runs[0]["total_ops"],
        "clean_heldout_total": runs[0]["clean_heldout_total"],
        "clean_baseline_proved": runs[0]["clean_baseline_proved"],
        "all_seeds_cli_verified": all(r["lean_cli_verified"] for r in runs),
        "metrics_mean_sd": {},
    }
    for m in metrics:
        vals = [float(r[m]) for r in runs]
        mean_v = statistics.fmean(vals)
        sd_v = statistics.stdev(vals) if len(vals) >= 2 else 0.0
        agg["metrics_mean_sd"][m] = {"mean": round(mean_v, 3), "sd": round(sd_v, 3)}
    return agg


def _compute_pairwise_stats(
    q4_run: dict[str, Any],
    other_runs: list[dict[str, Any]],
    *,
    label: str,
    boot_seed: int,
) -> dict[str, Any]:
    """Compare Q4 against a baseline condition (single run or multi-seed mean per op)
    using:
      - Op-level Exact Paired Sign Test
      - Schema-level Paired Permutation Test (10,000 permutations)
      - Schema-level Cluster Bootstrap 95% CI (10,000 resamples)
      - Schema x Seed 2-Stage Hierarchical Bootstrap 95% CI (10,000 resamples, for multi-seed baselines)
    """
    q4_ops = {r["op_key"]: r for r in q4_run["per_op_records"]}
    schema_order: list[str] = []
    for r in q4_run["per_op_records"]:
        if r["schema_name"] not in schema_order:
            schema_order.append(r["schema_name"])

    # Average other_runs per op_key (for single run, this is exact)
    other_ops_by_key: dict[str, dict[str, float]] = {}
    keys_to_compare = ["cert_non_deg", "non_deg_elev", "clean_gain", "clean_gain_non_deg"]
    for op_key in q4_ops:
        other_ops_by_key[op_key] = {k: 0.0 for k in keys_to_compare}
    other_run_maps = [{r["op_key"]: r for r in run["per_op_records"]} for run in other_runs]
    for rmap in other_run_maps:
        for op_key in q4_ops:
            for k in keys_to_compare:
                other_ops_by_key[op_key][k] += float(rmap[op_key][k]) / len(other_runs)

    out: dict[str, Any] = {
        "comparison": label,
        "n_ops": len(q4_ops),
        "n_schemas": len(schema_order),
        "n_other_seeds": len(other_runs),
        "metrics": {},
    }
    for idx, k in enumerate(keys_to_compare):
        wins = 0
        losses = 0
        ties = 0
        schema_diffs: dict[str, float] = {s: 0.0 for s in schema_order}
        schema_seed_diffs_map: dict[str, list[float]] = {
            s: [0.0 for _ in range(len(other_runs))] for s in schema_order
        }
        for op_key, q4_r in q4_ops.items():
            q4_val = float(q4_r[k])
            diff = q4_val - other_ops_by_key[op_key][k]
            if diff > 1e-9:
                wins += 1
            elif diff < -1e-9:
                losses += 1
            else:
                ties += 1
            s_name = q4_r["schema_name"]
            schema_diffs[s_name] += diff
            for s_idx, rmap in enumerate(other_run_maps):
                schema_seed_diffs_map[s_name][s_idx] += q4_val - float(rmap[op_key][k])

        schema_diff_list = [schema_diffs[s] for s in schema_order]
        p_val = _exact_two_sided_sign_p(wins, losses)
        perm = _schema_paired_permutation_test(schema_diff_list, n_perm=10000, seed=boot_seed + 50 + idx)
        ci = _cluster_bootstrap_mean_diff_ci(schema_diff_list, n_boot=10000, seed=boot_seed + idx)
        hier_ci: dict[str, Any] | None = None
        if len(other_runs) > 1:
            hier_ci = _hierarchical_bootstrap_ci(
                [schema_seed_diffs_map[s] for s in schema_order],
                n_boot=10000,
                seed=boot_seed + 100 + idx,
            )
        out["metrics"][k] = {
            "sign_test": {"wins": wins, "losses": losses, "ties": ties, "p_value": round(p_val, 6)},
            "schema_paired_permutation_test": perm,
            "cluster_bootstrap_95ci": ci,
            "hierarchical_bootstrap_ci": hier_ci,
        }
    return out


def _write_factorial_report(summary: dict[str, Any], out_path: Path) -> None:
    agg_map = summary["condition_aggregates"]
    pw = summary["pairwise_comparisons"]
    q4_runs = [r for r in summary["runs"] if r["condition"] == "Q4"]
    q4_rescan_sec = q4_runs[0].get("q4_rescan_time_sec", 0.0) if q4_runs else 0.0
    lines = [
        "# MathGenesis v4.5: `2x2` Factorial (`{Random, Enum} x {weak, factor}`) + 3 Reference Conditions (`Q0, Q1, Q4`) Ablation Report",
        "",
        f"- **Git commit**: `{summary['git_commit']}` | **Schemas**: {summary['num_schemas']} | **Binary ops**: {summary['total_ops']}",
        "- **Design**: `2x2` Factorial (`{Random, Enum} x {weak, factor}`: `Q2_weak`, `Q3_weak`, `Q2_factor`, `Q3_factor`) + 3 Reference Conditions (`Q0`, `Q1`, `Q4`)",
        "- **v4.5 Certification**: 5-certificate non-degeneracy (incl. `CertNonIdentityPhi`) & strict Lean theorem guards",
        f"- **Budget**: `max_candidates={summary['max_candidates']}`, `max_lean_retries={summary['max_lean_retries']}` (retry-on-proof-failure enabled for `Q2_*`/`Q3_*`)",
        f"- **Seeds (for `Q2_weak`, `Q2_factor`)**: `{summary['seeds']}` ({len(summary['seeds'])} seeds)",
        f"- **Timing Isolation**: `Q4` post-search diagnostic candidate re-scan (`{q4_rescan_sec:.3f}s`) is excluded from both `search_time_sec` and `wall_time_sec`",
        f"- **All runs independently verified by Lean 4 CLI (`used_axioms == []`)**: `{summary['all_cli_verified']}`",
        "",
        "## 1. 7-Condition Summary (`2x2` Factorial + 3 Reference Conditions)",
        "| Cond | Description | Two-Sided | **Cert. Non-Deg** | RProj / Const | Non-Deg Elev (Assoc) | Clean Gain (Non-Deg / RProj) | Cands Tested | Search Time | Wall Time | CLI |",
        "| --- | --- | --- | --- | --- | --- | --- | ---: | ---: | ---: | :---: |",
    ]

    def _desc(cond: str) -> str:
        n_s = agg_map[cond]["num_seeds"]
        seed_suffix = f", {n_s} seeds" if n_s > 1 else ""
        base_descs = {
            "Q0": "Ref: No quotient (baseline)",
            "Q1": "Ref: Constant map `phi(x)=c0`",
            "Q2_weak": f"2x2: Random (idem+cong2{seed_suffix})",
            "Q3_weak": "2x2: Enum (idem+cong2)",
            "Q2_factor": f"2x2: Random (idem+cong2+factorL{seed_suffix})",
            "Q3_factor": "2x2: Enum (idem+cong2+factorL)",
            "Q4": "Ref: MG behavioral partition",
        }
        return base_descs[cond]

    def _fmt(cond: str, m: str, is_float: bool = False) -> str:
        a = agg_map[cond]
        v = a["metrics_mean_sd"][m]
        if a["num_seeds"] > 1:
            return f"{v['mean']:.1f} ± {v['sd']:.1f}"
        return f"{v['mean']:.1f}" if is_float else f"{int(round(v['mean']))}"

    for cond in ("Q0", "Q1", "Q2_weak", "Q3_weak", "Q2_factor", "Q3_factor", "Q4"):
        a = agg_map[cond]
        cli_s = "PASS" if a["all_seeds_cli_verified"] else "FAIL"
        lines.append(
            f"| `{cond}` | {_desc(cond)} | {_fmt(cond, 'two_sided_quotients')} | "
            f"**{_fmt(cond, 'certified_non_degenerate_two_sided')}** | "
            f"{_fmt(cond, 'right_projection_two_sided')} / {_fmt(cond, 'constant_two_sided')} | "
            f"{_fmt(cond, 'elevations_certified_non_deg_two_sided')} ({_fmt(cond, 'assoc_elevations_certified_non_deg_two_sided')}) | "
            f"+{_fmt(cond, 'clean_cq_only_gains')} (+{_fmt(cond, 'clean_cq_only_non_deg')} / +{_fmt(cond, 'clean_cq_only_right_proj')}) | "
            f"{_fmt(cond, 'candidates_tested')} | {_fmt(cond, 'search_time_sec', True)}s | {_fmt(cond, 'wall_time_sec', True)}s | `{cli_s}` |"
        )

    lines.extend(
        [
            "",
            "## 2. Pairwise Statistical Tests: Q4 vs. Q2/Q3 Baselines",
            "",
            "### 2.1 Op-Level Exact Paired Sign Test & Schema-Level Paired Permutation Test (10,000 perms)",
            "| Comparison | Cert. Non-Deg (Sign / Schema Perm) | Non-Deg Elev (Sign / Schema Perm) | Clean Gain (Sign / Schema Perm) | Clean Gain Non-Deg (Sign / Schema Perm) |",
            "| --- | --- | --- | --- | --- |",
        ]
    )
    for comp_key in ("Q4_vs_Q2_weak", "Q4_vs_Q3_weak", "Q4_vs_Q2_factor", "Q4_vs_Q3_factor"):
        c = pw[comp_key]
        cells = []
        for mk in ("cert_non_deg", "non_deg_elev", "clean_gain", "clean_gain_non_deg"):
            st = c["metrics"][mk]["sign_test"]
            pm = c["metrics"][mk]["schema_paired_permutation_test"]
            cells.append(
                f"{st['wins']}W-{st['losses']}L ($p={st['p_value']:.4f}$) / $p_\\text{{perm}}={pm['p_value']:.4f}$"
            )
        lines.append(f"| `{c['comparison']}` | " + " | ".join(cells) + " |")

    lines.extend(
        [
            "",
            "### 2.2 Schema-Level Cluster Bootstrap 95% CI & Schema x Seed 2-Stage Hierarchical Bootstrap 95% CI (10,000 resamples)",
            "| Comparison | Cert. Non-Deg (Cluster / Hierarchical 95% CI) | Non-Deg Elev (Cluster / Hierarchical 95% CI) | Clean Gain (Cluster / Hierarchical 95% CI) | Clean Gain Non-Deg (Cluster / Hierarchical 95% CI) |",
            "| --- | --- | --- | --- | --- |",
        ]
    )
    for comp_key in ("Q4_vs_Q2_weak", "Q4_vs_Q3_weak", "Q4_vs_Q2_factor", "Q4_vs_Q3_factor"):
        c = pw[comp_key]
        cells = []
        for mk in ("cert_non_deg", "non_deg_elev", "clean_gain", "clean_gain_non_deg"):
            ci = c["metrics"][mk]["cluster_bootstrap_95ci"]
            hci = c["metrics"][mk]["hierarchical_bootstrap_ci"]
            cl_s = f"`{ci['total_diff']:+.1f}` `[{ci['ci95_total'][0]:+.1f}, {ci['ci95_total'][1]:+.1f}]`"
            if hci is not None:
                h_s = f" / H: `[{hci['ci95_total'][0]:+.1f}, {hci['ci95_total'][1]:+.1f}]`"
            else:
                h_s = ""
            cells.append(cl_s + h_s)
        lines.append(f"| `{c['comparison']}` | " + " | ".join(cells) + " |")

    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def _run_single_condition_star(task: dict[str, Any]) -> dict[str, Any]:
    return _run_single_condition(**task)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="MathGenesis v4.5 2x2 Factorial ({Random, Enum} x {weak, factor}) + 3 Reference Conditions (Q0, Q1, Q4) Ablation"
    )
    parser.add_argument("--schemas", type=int, default=12)
    parser.add_argument("--seeds", type=str, default="4401,4402,4403,4404,4405")
    parser.add_argument("--max-candidates", type=int, default=1000)
    parser.add_argument("--max-lean-retries", type=int, default=5)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--out-dir", type=str, default="runs/v45_q0_q4_factorial")
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
    num_schemas = 2 if args.smoke and args.schemas == 12 else args.schemas
    schema_bank = build_schema_bank(num_schemas, smoke=args.smoke)

    cond_order = ("Q0", "Q1", "Q2_weak", "Q3_weak", "Q2_factor", "Q3_factor", "Q4")
    tasks: list[dict[str, Any]] = []
    for cond in cond_order:
        cond_seeds = seeds if cond.startswith("Q2_") else [seeds[0]]
        for sd in cond_seeds:
            tasks.append(
                {
                    "cond": cond,
                    "schema_bank": schema_bank,
                    "out_dir": out_dir,
                    "seed": sd,
                    "max_candidates": args.max_candidates,
                    "max_lean_retries": args.max_lean_retries,
                }
            )

    raw_results: list[dict[str, Any]] = []
    if args.workers > 1:
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(_run_single_condition_star, t) for t in tasks]
            for fut in as_completed(futs):
                res = fut.result()
                raw_results.append(res)
                print(
                    f"[{res['run_tag']}] ops={res['total_ops']} ts={res['two_sided_quotients']} "
                    f"nd={res['certified_non_degenerate_two_sided']} rp={res['right_projection_two_sided']} "
                    f"const={res['constant_two_sided']} nd_elev={res['elevations_certified_non_deg_two_sided']} "
                    f"clean=+{res['clean_cq_only_gains']} (nd=+{res['clean_cq_only_non_deg']}, rp=+{res['clean_cq_only_right_proj']}) "
                    f"cands={res['candidates_tested']} search={res['search_time_sec']}s wall={res['wall_time_sec']}s cli={res['lean_cli_verified']}",
                    flush=True,
                )
    else:
        for t in tasks:
            res = _run_single_condition(**t)
            raw_results.append(res)
            print(
                f"[{res['run_tag']}] ops={res['total_ops']} ts={res['two_sided_quotients']} "
                f"nd={res['certified_non_degenerate_two_sided']} rp={res['right_projection_two_sided']} "
                f"const={res['constant_two_sided']} nd_elev={res['elevations_certified_non_deg_two_sided']} "
                f"clean=+{res['clean_cq_only_gains']} (nd=+{res['clean_cq_only_non_deg']}, rp=+{res['clean_cq_only_right_proj']}) "
                f"cands={res['candidates_tested']} search={res['search_time_sec']}s wall={res['wall_time_sec']}s cli={res['lean_cli_verified']}",
                flush=True,
            )

    # Restore deterministic order (cond_order, seed)
    cond_rank = {c: i for i, c in enumerate(cond_order)}
    raw_results.sort(key=lambda r: (cond_rank[r["condition"]], r["seed"]))
    runs_by_cond: dict[str, list[dict[str, Any]]] = {c: [] for c in cond_order}
    for r in raw_results:
        runs_by_cond[r["condition"]].append(r)
    all_runs_summary = raw_results

    agg_map = {cond: _aggregate_multiseed(cond, runs_by_cond[cond]) for cond in runs_by_cond}
    q4_run = runs_by_cond["Q4"][0]
    pairwise = {
        "Q4_vs_Q2_weak": _compute_pairwise_stats(q4_run, runs_by_cond["Q2_weak"], label="Q4 vs Q2_weak", boot_seed=4420),
        "Q4_vs_Q3_weak": _compute_pairwise_stats(q4_run, runs_by_cond["Q3_weak"], label="Q4 vs Q3_weak", boot_seed=4430),
        "Q4_vs_Q2_factor": _compute_pairwise_stats(
            q4_run, runs_by_cond["Q2_factor"], label="Q4 vs Q2_factor", boot_seed=4440
        ),
        "Q4_vs_Q3_factor": _compute_pairwise_stats(
            q4_run, runs_by_cond["Q3_factor"], label="Q4 vs Q3_factor", boot_seed=4450
        ),
    }

    summary = {
        "version": "v4.5",
        "git_commit": _git_commit_short(),
        "num_schemas": num_schemas,
        "total_ops": q4_run["total_ops"],
        "seeds": seeds,
        "max_candidates": args.max_candidates,
        "max_lean_retries": args.max_lean_retries,
        "all_cli_verified": all(r["lean_cli_verified"] for r in all_runs_summary),
        "q1_audit_assertion_passed": True,
        "condition_aggregates": agg_map,
        "pairwise_comparisons": pairwise,
        "runs": all_runs_summary,
    }
    (out_dir / "q0_q4_factorial_v45_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    _write_factorial_report(summary, out_dir / "q0_q4_factorial_v45_report.md")
    if not summary["all_cli_verified"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
