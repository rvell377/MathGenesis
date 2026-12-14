"""MathGenesis v4.2: D1-D4 Abstract Transfer Benchmark & Multi-Order Break-Even Distribution.

Part 1: Unbiased independent target benchmark evaluating all 8 conditions
        (A, B, C, E, D1, D2, D3, D4) under a matched wall-clock budget per target,
        with exact two-sided McNemar tests, paired bootstrap 95% CIs (2,000 resamples),
        and incremental JSONL checkpointing.
Part 2: Multi-order K=1..k_max break-even distribution across random schema permutations
        with base-axiom speedup measurement and incremental JSONL checkpointing.
"""
from __future__ import annotations

import argparse
from itertools import permutations
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.abstract_prover import (
    MatchedTheoryInstance,
    exact_two_sided_mcnemar_p,
    prove_d1_direct_transfer,
    prove_d2_abstract_rewrite,
    prove_d3_hybrid_induction,
    prove_d4_unified,
)
from engine.ast_types import Term, const, lam, prove_decl
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    _ast_to_sym,
    _prove_branch_eq,
    _sym_reduce,
    _sym_subst,
    declare_infinite_schema,
    discover_infinite_theorems,
    discover_multi_op_theorems,
    enumerate_closed_samples,
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.theory_bundler import BundledTheory, _lift_concrete_law, alpha_canonical_json
from experiments.run_v41_unbiased_transfer import (
    UNSEEN_SIGS_PART1,
    _ConcreteRule,
    _TransferredTheorem,
    _consts_in_term,
    ast_node_count,
    concrete_bounded_rewrite_prove,
    generate_independent_targets_for_schema,
    generate_k_distinct_unseen_schemas,
    parse_concrete_eq,
    run_d_on_schema,
    train_abstract_library,
)

CONDITIONS: tuple[str, ...] = ("A", "B", "C", "E", "D1", "D2", "D3", "D4")
PAIRWISE_COMPARISONS: tuple[tuple[str, str], ...] = (
    ("D2", "D1"),
    ("D3", "B"),
    ("D4", "B"),
    ("D4", "E"),
    ("D2", "E"),
)


def _quantile(vals: list[float], q: float) -> float:
    s = sorted(vals)
    if len(s) == 1:
        return s[0]
    pos = q * (len(s) - 1)
    lo = int(math.floor(pos))
    hi = min(len(s) - 1, lo + 1)
    frac = pos - lo
    return s[lo] * (1.0 - frac) + s[hi] * frac


def paired_bootstrap_ci(
    vec_a: list[bool], vec_b: list[bool], *, n_boot: int = 2000, seed: int = 4242
) -> tuple[float, float, float]:
    n = len(vec_a)
    if n == 0:
        return 0.0, 0.0, 0.0
    diffs = [int(a) - int(b) for a, b in zip(vec_a, vec_b)]
    obs = sum(diffs) / n
    rng = random.Random(seed)
    boots: list[float] = []
    for _ in range(n_boot):
        s = 0
        for _ in range(n):
            s += diffs[rng.randrange(n)]
        boots.append(s / n)
    return round(obs, 4), round(_quantile(boots, 0.025), 4), round(_quantile(boots, 0.975), 4)


def compute_pairwise_stats(vec_a: list[bool], vec_b: list[bool], seed: int) -> dict[str, Any]:
    a_only = sum(1 for a, b in zip(vec_a, vec_b) if a and not b)
    b_only = sum(1 for a, b in zip(vec_a, vec_b) if b and not a)
    both = sum(1 for a, b in zip(vec_a, vec_b) if a and b)
    neither = sum(1 for a, b in zip(vec_a, vec_b) if not a and not b)
    diff, lo, hi = paired_bootstrap_ci(vec_a, vec_b, n_boot=2000, seed=seed)
    return {
        "n": len(vec_a),
        "a_solved": sum(vec_a),
        "b_solved": sum(vec_b),
        "both": both,
        "a_only": a_only,
        "b_only": b_only,
        "neither": neither,
        "diff": diff,
        "ci95": [lo, hi],
        "mcnemar_two_sided_p": exact_two_sided_mcnemar_p(a_only, b_only),
    }


def build_schema_rules(u_name: str, u_ops: list[RecursiveOp], u_all_thms: list[ProvedEquation]) -> list[_ConcreteRule]:
    u_op_names = {o.name for o in u_ops}
    rules: list[_ConcreteRule] = []
    for lem in u_all_thms:
        parsed = parse_concrete_eq(lem.goal_ast, u_name)
        if parsed is not None:
            nv, pl, pr = parsed
            used_ops = (_consts_in_term(pl) | _consts_in_term(pr)) & u_op_names
            rules.append(_ConcreteRule(name=lem.name, num_vars=nv, lhs=pl, rhs=pr, ops=used_ops))
    return rules


def build_matched_instances_and_lemmas(
    u_sc: InfiniteSchema,
    u_ops: list[RecursiveOp],
    u_all_thms: list[ProvedEquation],
    bundles: list[BundledTheory],
    transferred: list[_TransferredTheorem],
) -> tuple[list[MatchedTheoryInstance], list[ProvedEquation], set[str]]:
    """Build MatchedTheoryInstance objects (for D2/D4) and ProvedEquation wrappers (for D3/D4)."""
    u_name = u_sc.name
    u_op_names = {o.name for o in u_ops}
    thm_ops = [(t, {op.name for op in u_ops if op.name in str(t.goal_ast)}) for t in u_all_thms]
    tr_by_key: dict[tuple[str, tuple[str, ...]], list[tuple[str, int, Term, Term]]] = {}
    for tr in transferred:
        tr_by_key.setdefault((tr.theory_name, tr.ops), []).append((tr.uxfer_name, tr.num_vars, tr.lhs_ast, tr.rhs_ast))

    matched_insts: list[MatchedTheoryInstance] = []
    matched_axiom_names: set[str] = set()
    for theory in bundles:
        k = len(theory.field_kinds)
        if k not in (1, 2) or any(fk not in ("u1", "b2") for fk in theory.field_kinds):
            continue
        req_arities = [1 if fk == "u1" else 2 for fk in theory.field_kinds]
        target_sigs = [alpha_canonical_json(la) for la in theory.law_asts]
        cands = (
            [(op,) for op in u_ops if op.arity == req_arities[0]]
            if k == 1
            else [(o1, o2) for o1, o2 in permutations(u_ops, 2) if o1.arity == req_arities[0] and o2.arity == req_arities[1]]
        )
        for op_tuple in cands:
            op_names = tuple(o.name for o in op_tuple)
            op_set = set(op_names)
            sig_to_thm: dict[str, str] = {}
            for t, t_ops in thm_ops:
                if t_ops and t_ops <= op_set:
                    sig = alpha_canonical_json(_lift_concrete_law(t.goal_ast, u_name, op_names))
                    sig_to_thm.setdefault(sig, t.name)
            if all(s in sig_to_thm for s in target_sigs):
                ax_proofs = tuple(sig_to_thm[s] for s in target_sigs)
                matched_axiom_names.update(ax_proofs)
                matched_insts.append(
                    MatchedTheoryInstance(
                        theory=theory,
                        op_names=op_names,
                        axiom_proofs=ax_proofs,
                        transferred_theorems=tuple(tr_by_key.get((theory.name, op_names), ())),
                    )
                )

    transferred_lemmas: list[ProvedEquation] = []
    for tr in transferred:
        vnames = [f"v{i}" for i in range(tr.num_vars)]
        ls = _ast_to_sym(tr.lhs_ast, u_sc, vnames, u_op_names)
        rs = _ast_to_sym(tr.rhs_ast, u_sc, vnames, u_op_names)
        if ls is not None and rs is not None:
            transferred_lemmas.append(
                ProvedEquation(
                    name=tr.uxfer_name,
                    schema_name=u_name,
                    num_vars=tr.num_vars,
                    lhs_sym=ls,
                    rhs_sym=rs,
                    goal_ast=tr.concrete_prop,
                    method="abstract_transfer",
                )
            )
    return matched_insts, transferred_lemmas, matched_axiom_names


def run_part1(
    out_dir: Path,
    *,
    num_targets: int,
    budget_sec: float,
    smoke: bool,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    db_path = out_dir / "part1_knowledge.db"
    if db_path.exists():
        db_path.unlink()
    ckpt_path = out_dir / "part1_targets.jsonl"
    if ckpt_path.exists():
        ckpt_path.unlink()

    lean_calls = [0]
    false_accepted = 0
    unseen_sigs = (
        list(UNSEEN_SIGS_PART1[:5])
        if smoke
        else generate_k_distinct_unseen_schemas(k=max(16, math.ceil(num_targets / 10)), seed=4201)
    )
    rng = random.Random(4201)

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        _orig_check = client.check_decl

        def _counted_check(*args: Any, **kwargs: Any) -> dict[str, Any]:
            lean_calls[0] += 1
            return _orig_check(*args, **kwargs)

        client.check_decl = _counted_check  # type: ignore[method-assign]
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("v42_part1", "F1", classical_axioms=[], seed=4201, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        bundles, theory_reports, form_time, form_calls, next_op_id, next_thm_id, next_mop_id = train_abstract_library(
            client, db, lean_calls
        )
        print(f"[Part 1] Trained {len(bundles)} bundles in {form_time:.2f}s", flush=True)

        # Stage 1: Collect frozen independent targets across unseen schemas (zero dependence on D)
        unseen_ctx: dict[str, dict[str, Any]] = {}
        frozen_targets: list[dict[str, Any]] = []
        per_schema_cap = 5 if smoke else 18
        for idx, sig in enumerate(unseen_sigs, start=1):
            if len(frozen_targets) >= num_targets:
                break
            u_name = f"MG.V42U.{idx:03d}"
            u_sc = declare_infinite_schema(client, db, name=u_name, arity_sig=sig)
            u_ops = synthesize_grammar_ops(client, db, u_sc, max_unary=4, max_binary=4, start_op_id=next_op_id)
            next_op_id += len(u_ops)
            u_thms, _ = discover_infinite_theorems(
                client, db, u_sc, u_ops, max_rounds=2, start_thm_id=next_thm_id,
                allow_induction=True, allow_lemma_reuse=True,
            )
            next_thm_id += len(u_thms)
            u_mops, _ = discover_multi_op_theorems(client, db, u_sc, u_ops, u_thms, start_thm_id=next_mop_id)
            next_mop_id += len(u_mops)
            u_all_thms = u_thms + u_mops

            tgts = generate_independent_targets_for_schema(
                u_sc, u_ops, u_all_thms, rng=rng, min_sym_size=6, max_sym_size=15,
                max_targets=min(per_schema_cap, num_targets - len(frozen_targets)),
            )
            if not tgts:
                continue
            unseen_ctx[u_name] = {
                "schema": u_sc,
                "ops": u_ops,
                "ops_dict": {o.name: o for o in u_ops},
                "u1_names": {o.name for o in u_ops if o.arity == 1},
                "b2_names": {o.name for o in u_ops if o.arity == 2},
                "all_thms": u_all_thms,
                "rules": build_schema_rules(u_name, u_ops, u_all_thms),
            }
            frozen_targets.extend(tgts)
            print(
                f"[Part 1] Schema {idx}/{len(unseen_sigs)} sig={sig} -> +{len(tgts)} targets (total={len(frozen_targets)}/{num_targets})",
                flush=True,
            )

        frozen_targets = frozen_targets[:num_targets]
        n_targets = len(frozen_targets)
        assert n_targets > 0, "No independent targets generated"

        # Stage 2: Instantiate abstract theories & transfer theorems on active unseen schemas
        uinst_counter, uxfer_counter = 1, 1
        d_setup_time = 0.0
        for u_name, ctx in unseen_ctx.items():
            tr_list, d_timing, uinst_counter, uxfer_counter = run_d_on_schema(
                client, db, lean_calls, ctx["schema"], ctx["ops"], ctx["all_thms"],
                bundles, theory_reports, uinst_counter=uinst_counter, uxfer_counter=uxfer_counter,
            )
            d_setup_time += d_timing["total_d_time_sec"]
            matched_insts, tr_lemmas, _ = build_matched_instances_and_lemmas(
                ctx["schema"], ctx["ops"], ctx["all_thms"], bundles, tr_list
            )
            ctx["transferred_d1"] = [(t.uxfer_name, t.num_vars, t.lhs_ast, t.rhs_ast, t.prop_sig) for t in tr_list]
            ctx["matched_instances"] = matched_insts
            ctx["transferred_lemmas"] = tr_lemmas

        # Stage 3: Evaluate all 8 arms under matched budget_sec per target with JSONL checkpointing
        solved_vecs: dict[str, list[bool]] = {c: [] for c in CONDITIONS}
        arm_times: dict[str, float] = {c: 0.0 for c in CONDITIONS}
        arm_proof_nodes: dict[str, list[int]] = {c: [] for c in CONDITIONS}
        d4_strat_counts: dict[str, int] = {"D1": 0, "D2": 0, "D3": 0, "none": 0}

        with ckpt_path.open("a", encoding="utf-8") as ckpt_f:
            for tidx, tgt in enumerate(frozen_targets, start=1):
                u_name = tgt["unseen_type"]
                ctx = unseen_ctx[u_name]
                u_sc = ctx["schema"]
                u_ops_dict = ctx["ops_dict"]
                u_all_thms = ctx["all_thms"]
                tgt_ops = set(tgt["ops"])
                row: dict[str, Any] = {
                    "target_idx": tidx,
                    "unseen_type": u_name,
                    "num_vars": tgt["num_vars"],
                    "stratum": tgt.get("stratum_kind"),
                    "arms": {},
                }
                for cond in CONDITIONS:
                    t_c0 = time.perf_counter()
                    pf: Term | None = None
                    meta_tag = ""
                    if cond == "A":
                        pf, _ = prove_equation_by_induction(
                            u_sc, u_ops_dict, tgt["num_vars"], tgt["lhs_sym"], tgt["rhs_sym"],
                            proved_lemmas=[], allow_induction=True,
                        )
                    elif cond == "B":
                        pf, _ = prove_equation_by_induction(
                            u_sc, u_ops_dict, tgt["num_vars"], tgt["lhs_sym"], tgt["rhs_sym"],
                            proved_lemmas=u_all_thms, allow_induction=True,
                        )
                    elif cond == "C":
                        vmap = {f"v{i}": tgt["num_vars"] - 1 - i for i in range(tgt["num_vars"])}
                        direct = _prove_branch_eq(
                            tgt["lhs_sym"], tgt["rhs_sym"], schema=u_sc, ops=u_ops_dict,
                            var_map=vmap, ihs=[], proved_lemmas=u_all_thms,
                        )
                        if direct is not None:
                            pf = direct
                            for i in range(tgt["num_vars"] - 1, -1, -1):
                                pf = lam(const(u_name), pf, name=f"v{i}")
                    elif cond == "E":
                        filt_rules = [r for r in ctx["rules"] if r.ops and r.ops <= tgt_ops]
                        pf, _, _ = concrete_bounded_rewrite_prove(
                            carrier_name=u_name, u1_names=ctx["u1_names"], b2_names=ctx["b2_names"],
                            rules=filt_rules, num_vars=tgt["num_vars"],
                            lhs_ast=tgt["lhs_ast"], rhs_ast=tgt["rhs_ast"],
                            max_terms=90, max_depth=3, max_term_size=19,
                        )
                    elif cond == "D1":
                        pf, meta_tag = prove_d1_direct_transfer(
                            carrier_name=u_name, num_vars=tgt["num_vars"],
                            lhs_ast=tgt["lhs_ast"], rhs_ast=tgt["rhs_ast"],
                            target_prop=tgt["concrete_prop"], transferred=ctx["transferred_d1"],
                            budget_sec=budget_sec,
                        )
                    elif cond == "D2":
                        pf, d2m = prove_d2_abstract_rewrite(
                            carrier_name=u_name, num_vars=tgt["num_vars"],
                            lhs_ast=tgt["lhs_ast"], rhs_ast=tgt["rhs_ast"],
                            u1_names=ctx["u1_names"], b2_names=ctx["b2_names"],
                            matched_instances=ctx["matched_instances"], budget_sec=budget_sec,
                        )
                        meta_tag = str(d2m.get("steps", 0))
                    elif cond == "D3":
                        pf, meta_tag = prove_d3_hybrid_induction(
                            schema=u_sc, ops_dict=u_ops_dict, num_vars=tgt["num_vars"],
                            lhs_sym=tgt["lhs_sym"], rhs_sym=tgt["rhs_sym"],
                            concrete_lemmas=u_all_thms, transferred_lemmas=ctx["transferred_lemmas"],
                            budget_sec=budget_sec,
                        )
                    elif cond == "D4":
                        pf, strat, _ = prove_d4_unified(
                            carrier_name=u_name, schema=u_sc, ops_dict=u_ops_dict,
                            num_vars=tgt["num_vars"], lhs_ast=tgt["lhs_ast"], rhs_ast=tgt["rhs_ast"],
                            lhs_sym=tgt["lhs_sym"], rhs_sym=tgt["rhs_sym"],
                            target_prop=tgt["concrete_prop"], u1_names=ctx["u1_names"], b2_names=ctx["b2_names"],
                            transferred_d1=ctx["transferred_d1"], matched_instances=ctx["matched_instances"],
                            concrete_lemmas=u_all_thms, transferred_lemmas=ctx["transferred_lemmas"],
                            budget_sec=budget_sec,
                        )
                        meta_tag = strat

                    search_dt = time.perf_counter() - t_c0
                    if search_dt > budget_sec:
                        pf = None
                        meta_tag = "budget_exceeded"

                    ok_item = False
                    if pf is not None:
                        dname = f"MG.V42.{cond}.{tidx:04d}"
                        res = client.check_decl(prove_decl(dname, tgt["concrete_prop"], pf), commit=True)
                        if res.get("ok"):
                            if res.get("used_axioms"):
                                false_accepted += 1
                            else:
                                db.record_declaration(
                                    "theorem", dname, tgt["concrete_prop"], value_ast=pf, used_axioms=[],
                                    origin="abstraction" if cond.startswith("D") else "search",
                                )
                                ok_item = True
                                arm_proof_nodes[cond].append(ast_node_count(pf))
                    if cond == "D4":
                        d4_strat_counts[meta_tag if ok_item and meta_tag in d4_strat_counts else "none"] += 1

                    total_dt = time.perf_counter() - t_c0
                    arm_times[cond] += total_dt
                    solved_vecs[cond].append(ok_item)
                    row["arms"][cond] = {"solved": ok_item, "sec": round(total_dt, 5), "tag": meta_tag}

                ckpt_f.write(json.dumps(row) + "\n")
                ckpt_f.flush()

        all_decls = db.list_declarations()
        used_axioms = sorted({ax for d in all_decls for ax in d["used_axioms"]})
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_src = exp["source"]
        (out_dir / "exported_part1.lean").write_text(lean_src, encoding="utf-8")

    cli_ok, cli_out = verify_lean_file_cli(lean_src, lean_backend_dir.resolve())

    cond_summary: dict[str, Any] = {}
    for cond in CONDITIONS:
        sv = sum(solved_vecs[cond])
        pns = arm_proof_nodes[cond]
        cond_summary[cond] = {
            "solved": sv,
            "total": n_targets,
            "rate": round(sv / n_targets, 4),
            "wall_time_sec": round(arm_times[cond], 4),
            "mean_proof_ast_nodes": round(sum(pns) / len(pns), 1) if pns else None,
        }

    pairwise: dict[str, Any] = {}
    for i, (a, b) in enumerate(PAIRWISE_COMPARISONS):
        pairwise[f"{a}_vs_{b}"] = compute_pairwise_stats(solved_vecs[a], solved_vecs[b], seed=4242 + i)

    print(
        f"[Part 1] Done in {time.perf_counter()-t0:.1f}s | n={n_targets} | "
        + " ".join(f"{c}={cond_summary[c]['solved']}/{n_targets}" for c in CONDITIONS)
        + f" | cli_ok={cli_ok}",
        flush=True,
    )
    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "num_targets": n_targets,
        "num_unseen_schemas": len(unseen_ctx),
        "budget_sec": budget_sec,
        "num_bundles": len(bundles),
        "formation_time_sec": round(form_time, 4),
        "formation_lean_calls": form_calls,
        "d_setup_time_sec": round(d_setup_time, 4),
        "conditions": cond_summary,
        "d4_strategy_counts": d4_strat_counts,
        "pairwise": pairwise,
        "verification": {
            "total_decls": len(all_decls),
            "used_axioms": used_axioms,
            "false_accepted": false_accepted,
            "cli_verified": cli_ok,
            "cli_output": cli_out[:400],
        },
    }


def _unlift_abstract_law(term: Term, carrier: str, op_names: tuple[str, ...]) -> Term:
    """Exact inverse of ``_lift_concrete_law``: substitute bvar(depth+k) -> carrier, bvar(depth+k-1-i) -> op_names[i]."""
    k = len(op_names)

    def _walk(node: Term, depth: int) -> Term:
        tag = node.get("tag")
        if tag == "bvar":
            idx = node["idx"]
            if idx == depth + k:
                return const(carrier)
            for i, op_n in enumerate(op_names):
                if idx == depth + k - 1 - i:
                    return const(op_n)
            return dict(node)
        if tag in ("sort", "const"):
            return dict(node)
        if tag == "app":
            return {"tag": "app", "fn": _walk(node["fn"], depth), "arg": _walk(node["arg"], depth)}
        if tag in ("lam", "forall"):
            out = dict(node)
            out["binderType"] = _walk(node["binderType"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        if tag == "let":
            out = dict(node)
            out["type"] = _walk(node["type"], depth)
            out["val"] = _walk(node["val"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        return dict(node)

    return _walk(term, 0)


def _run_non_oracle_bundle_axiom_proving(
    client: KernelClient,
    u_sc: InfiniteSchema,
    u_ops: list[RecursiveOp],
    bundles: list[BundledTheory],
    k_idx: int,
) -> dict[str, Any]:
    """TRUE non-oracle bundle-guided axiom proving for Condition D.

    Uses ZERO knowledge of ``u_all_thms`` or ``matched_ax_names``:
    screens ALL trained bundles against ALL arity-compatible op tuples on finite samples,
    then attempts induction + Lean verification on all observationally passing candidate axioms,
    honestly charging every screening check and every failed/succeeded proof attempt.
    """
    t0 = time.perf_counter()
    u_name = u_sc.name
    u_ops_dict = {o.name: o for o in u_ops}
    u_op_names = set(u_ops_dict.keys())
    samples = enumerate_closed_samples(u_sc, max_depth=2, max_samples=4)

    proved_cache: dict[str, ProvedEquation | None] = {}
    proved_lemmas: list[ProvedEquation] = []
    screened_tuples = 0
    obs_passed_tuples = 0
    axioms_attempted = 0
    axioms_proved = 0
    matched_bundles = 0

    for theory in bundles:
        k = len(theory.field_kinds)
        if k not in (1, 2) or any(fk not in ("u1", "b2") for fk in theory.field_kinds):
            continue
        req_arities = [1 if fk == "u1" else 2 for fk in theory.field_kinds]
        cands = (
            [(op,) for op in u_ops if op.arity == req_arities[0]]
            if k == 1
            else [(o1, o2) for o1, o2 in permutations(u_ops, 2) if o1.arity == req_arities[0] and o2.arity == req_arities[1]]
        )
        for op_tuple in cands:
            screened_tuples += 1
            op_names = tuple(o.name for o in op_tuple)
            parsed_laws: list[tuple[str, int, Any, Any, Term]] = []
            obs_ok = True
            for la in theory.law_asts:
                conc_prop = _unlift_abstract_law(la, u_name, op_names)
                parsed = parse_concrete_eq(conc_prop, u_name)
                if parsed is None:
                    obs_ok = False
                    break
                nv, lhs_ast, rhs_ast = parsed
                vnames = [f"v{i}" for i in range(nv)]
                ls = _ast_to_sym(lhs_ast, u_sc, vnames, u_op_names)
                rs = _ast_to_sym(rhs_ast, u_sc, vnames, u_op_names)
                if ls is None or rs is None:
                    obs_ok = False
                    break
                # Observational screening on finite samples (up to 8 assignments)
                if samples:
                    step_samples = samples[:3] if nv <= 2 else samples[:2]
                    checked = 0
                    for s_idx in range(min(8, len(step_samples) ** nv)):
                        env = {}
                        tmp = s_idx
                        for vi in range(nv):
                            env[f"v{vi}"] = step_samples[tmp % len(step_samples)]
                            tmp //= len(step_samples)
                        if _sym_reduce(_sym_subst(ls, env), u_ops_dict) != _sym_reduce(_sym_subst(rs, env), u_ops_dict):
                            obs_ok = False
                            break
                        checked += 1
                if not obs_ok:
                    break
                sig_key = alpha_canonical_json(conc_prop)
                parsed_laws.append((sig_key, nv, ls, rs, conc_prop))
            if not obs_ok or not parsed_laws:
                continue

            obs_passed_tuples += 1
            all_proved = True
            for sig_key, nv, ls, rs, conc_prop in parsed_laws:
                if sig_key in proved_cache:
                    if proved_cache[sig_key] is None:
                        all_proved = False
                        break
                    continue
                axioms_attempted += 1
                pf_g, _ = prove_equation_by_induction(
                    u_sc, u_ops_dict, nv, ls, rs,
                    proved_lemmas=proved_lemmas, allow_induction=True,
                )
                if pf_g is not None:
                    chk = client.check_decl(
                        prove_decl(f"MG.V42NG.{k_idx:04d}.{axioms_attempted}", conc_prop, pf_g),
                        commit=False,
                    )
                    if chk.get("ok") and not chk.get("used_axioms"):
                        pe = ProvedEquation(
                            name=f"MG.V42NG.{k_idx:04d}.{axioms_attempted}",
                            schema_name=u_name,
                            num_vars=nv,
                            lhs_sym=ls,
                            rhs_sym=rs,
                            goal_ast=conc_prop,
                            method="non_oracle_guided",
                        )
                        proved_cache[sig_key] = pe
                        proved_lemmas.append(pe)
                        axioms_proved += 1
                        continue
                proved_cache[sig_key] = None
                all_proved = False
                break
            if all_proved:
                matched_bundles += 1

    return {
        "search_prove_time_sec": time.perf_counter() - t0,
        "screened_tuples": screened_tuples,
        "obs_passed_tuples": obs_passed_tuples,
        "axioms_attempted": axioms_attempted,
        "axioms_proved": axioms_proved,
        "matched_bundles": matched_bundles,
    }


def _compute_crossing_distribution(
    records: list[dict[str, Any]],
    formation_time: float,
    num_perms: int,
    seed: int = 4203,
) -> dict[str, Any]:
    """Compute break-even K* distribution across random permutations of schema order."""
    rng = random.Random(seed)
    k_max = len(records)
    marg_crossings: list[int] = []
    tot_shared_crossings: list[int] = []
    tot_non_oracle_crossings: list[int] = []
    perm_details: list[dict[str, Any]] = []

    for p_idx in range(num_perms):
        order = list(range(k_max))
        if p_idx > 0:
            rng.shuffle(order)
        d_marg, e_marg = formation_time, 0.0
        d_tot_shared, e_tot_shared = formation_time, 0.0
        d_tot_ng, e_tot_ng = formation_time, 0.0
        k_marg: int | None = None
        k_tot_shared: int | None = None
        k_tot_ng: int | None = None
        for step_k, idx in enumerate(order, start=1):
            r = records[idx]
            d_marg += r["d_time_sec"]
            e_marg += r["e_time_sec"]
            d_tot_shared += r["base_time_sec"] + r["d_time_sec"]
            e_tot_shared += r["base_time_sec"] + r["e_time_sec"]
            d_tot_ng += r["non_oracle_guided_base_time_sec"] + r["d_time_sec"]
            e_tot_ng += r["base_time_sec"] + r["e_time_sec"]
            if k_marg is None and d_marg <= e_marg:
                k_marg = step_k
            if k_tot_shared is None and d_tot_shared <= e_tot_shared:
                k_tot_shared = step_k
            if k_tot_ng is None and d_tot_ng <= e_tot_ng:
                k_tot_ng = step_k
        if k_marg is not None:
            marg_crossings.append(k_marg)
        if k_tot_shared is not None:
            tot_shared_crossings.append(k_tot_shared)
        if k_tot_ng is not None:
            tot_non_oracle_crossings.append(k_tot_ng)
        perm_details.append({
            "perm": p_idx,
            "k_star_marginal": k_marg,
            "k_star_total_shared_base": k_tot_shared,
            "k_star_total_non_oracle_guided": k_tot_ng,
        })

    def _summarize(xs: list[int]) -> dict[str, Any]:
        pct = round(100.0 * len(xs) / max(1, num_perms), 2)
        if not xs:
            return {"pct_crossing": pct, "median": None, "iqr": [None, None], "min": None, "max": None}
        fxs = [float(x) for x in xs]
        return {
            "pct_crossing": pct,
            "median": round(_quantile(fxs, 0.5), 2),
            "iqr": [round(_quantile(fxs, 0.25), 2), round(_quantile(fxs, 0.75), 2)],
            "min": min(xs),
            "max": max(xs),
        }

    return {
        "num_perms": num_perms,
        "marginal_transfer": _summarize(marg_crossings),
        "total_end_to_end_shared_base": _summarize(tot_shared_crossings),
        "total_end_to_end_non_oracle_guided": _summarize(tot_non_oracle_crossings),
        "per_permutation": perm_details,
    }


def run_part2(
    out_dir: Path,
    *,
    k_max: int,
    num_perms: int,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    db_path = out_dir / "part2_knowledge.db"
    if db_path.exists():
        db_path.unlink()
    ckpt_path = out_dir / "part2_schemas.jsonl"
    if ckpt_path.exists():
        ckpt_path.unlink()

    unseen_sigs = generate_k_distinct_unseen_schemas(k=k_max, seed=4202)
    lean_calls = [0]
    false_accepted = 0
    schema_records: list[dict[str, Any]] = []

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        _orig_check = client.check_decl

        def _counted_check(*args: Any, **kwargs: Any) -> dict[str, Any]:
            lean_calls[0] += 1
            return _orig_check(*args, **kwargs)

        client.check_decl = _counted_check  # type: ignore[method-assign]
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("v42_part2", "F1", classical_axioms=[], seed=4202, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        bundles, theory_reports, form_time, form_calls, next_op_id, next_thm_id, next_mop_id = train_abstract_library(
            client, db, lean_calls
        )
        uinst_counter, uxfer_counter, evale_counter = 1, 1, 1

        with ckpt_path.open("a", encoding="utf-8") as ckpt_f:
            for k_idx, sig in enumerate(unseen_sigs, start=1):
                u_name = f"MG.V42K.{k_idx:04d}"
                t_b0 = time.perf_counter()
                u_sc = declare_infinite_schema(client, db, name=u_name, arity_sig=sig)
                u_ops = synthesize_grammar_ops(client, db, u_sc, max_unary=4, max_binary=4, start_op_id=next_op_id)
                next_op_id += len(u_ops)
                decl_ops_time = time.perf_counter() - t_b0

                # TRUE non-oracle bundle-guided axiom proving (zero access to u_all_thms!)
                ng_stats = _run_non_oracle_bundle_axiom_proving(client, u_sc, u_ops, bundles, k_idx)
                non_oracle_guided_base_time = decl_ops_time + ng_stats["search_prove_time_sec"]

                t_disc0 = time.perf_counter()
                u_thms, _ = discover_infinite_theorems(
                    client, db, u_sc, u_ops, max_rounds=2, start_thm_id=next_thm_id,
                    allow_induction=True, allow_lemma_reuse=True,
                )
                next_thm_id += len(u_thms)
                u_mops, _ = discover_multi_op_theorems(client, db, u_sc, u_ops, u_thms, start_thm_id=next_mop_id)
                next_mop_id += len(u_mops)
                base_time = decl_ops_time + (time.perf_counter() - t_disc0)
                u_all_thms = u_thms + u_mops

                u_ops_dict = {o.name: o for o in u_ops}
                u1_names = {o.name for o in u_ops if o.arity == 1}
                b2_names = {o.name for o in u_ops if o.arity == 2}
                u_rules = build_schema_rules(u_name, u_ops, u_all_thms)

                tr_list, d_timing, uinst_counter, uxfer_counter = run_d_on_schema(
                    client, db, lean_calls, u_sc, u_ops, u_all_thms,
                    bundles, theory_reports, uinst_counter=uinst_counter, uxfer_counter=uxfer_counter,
                )

                # Condition E on the exact transferred targets
                t_e0 = time.perf_counter()
                e_solved = 0
                for tr in tr_list:
                    tgt_ops = set(tr.ops)
                    filt = [r for r in u_rules if r.ops and r.ops <= tgt_ops]
                    pf_e, _, _ = concrete_bounded_rewrite_prove(
                        carrier_name=u_name, u1_names=u1_names, b2_names=b2_names, rules=filt,
                        num_vars=tr.num_vars, lhs_ast=tr.lhs_ast, rhs_ast=tr.rhs_ast,
                        max_terms=90, max_depth=3, max_term_size=19,
                    )
                    if pf_e is not None:
                        ename = f"MG.V42KE.{evale_counter:05d}"
                        eres = client.check_decl(prove_decl(ename, tr.concrete_prop, pf_e), commit=True)
                        if eres.get("ok"):
                            if eres.get("used_axioms"):
                                false_accepted += 1
                            else:
                                db.record_declaration("theorem", ename, tr.concrete_prop, value_ast=pf_e, used_axioms=[], origin="search")
                                evale_counter += 1
                                e_solved += 1
                e_time = time.perf_counter() - t_e0

                rec = {
                    "k": k_idx,
                    "schema": u_name,
                    "sig": list(sig),
                    "decl_ops_time_sec": round(decl_ops_time, 5),
                    "base_time_sec": round(base_time, 5),
                    "non_oracle_guided_base_time_sec": round(non_oracle_guided_base_time, 5),
                    "d_time_sec": round(d_timing["total_d_time_sec"], 5),
                    "e_time_sec": round(e_time, 5),
                    "d_solved": len(tr_list),
                    "e_solved": e_solved,
                    "non_oracle_screened_tuples": ng_stats["screened_tuples"],
                    "non_oracle_obs_passed_tuples": ng_stats["obs_passed_tuples"],
                    "non_oracle_axioms_attempted": ng_stats["axioms_attempted"],
                    "non_oracle_axioms_proved": ng_stats["axioms_proved"],
                    "non_oracle_matched_bundles": ng_stats["matched_bundles"],
                }
                schema_records.append(rec)
                ckpt_f.write(json.dumps(rec) + "\n")
                ckpt_f.flush()

        all_decls = db.list_declarations()
        used_axioms = sorted({ax for d in all_decls for ax in d["used_axioms"]})
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_src = exp["source"]
        (out_dir / "exported_part2.lean").write_text(lean_src, encoding="utf-8")

    cli_ok, cli_out = verify_lean_file_cli(lean_src, lean_backend_dir.resolve())
    dist = _compute_crossing_distribution(schema_records, form_time, num_perms=num_perms, seed=4203)
    mean_base = sum(r["base_time_sec"] for r in schema_records) / max(1, len(schema_records))
    mean_ng_base = sum(r["non_oracle_guided_base_time_sec"] for r in schema_records) / max(1, len(schema_records))

    print(
        f"[Part 2] Done in {time.perf_counter()-t0:.1f}s | K={k_max} perms={num_perms} | "
        f"marg K*={dist['marginal_transfer']} | non-oracle tot K*={dist['total_end_to_end_non_oracle_guided']} | cli_ok={cli_ok}",
        flush=True,
    )
    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "k_max": k_max,
        "num_perms": num_perms,
        "formation_time_sec": round(form_time, 4),
        "formation_lean_calls": form_calls,
        "mean_base_time_sec": round(mean_base, 5),
        "mean_non_oracle_guided_base_time_sec": round(mean_ng_base, 5),
        "non_oracle_base_speedup_ratio": round(mean_base / mean_ng_base, 3) if mean_ng_base > 0 else None,
        "total_non_oracle_axioms_attempted": sum(r["non_oracle_axioms_attempted"] for r in schema_records),
        "total_non_oracle_axioms_proved": sum(r["non_oracle_axioms_proved"] for r in schema_records),
        "total_non_oracle_matched_bundles": sum(r["non_oracle_matched_bundles"] for r in schema_records),
        "total_d_solved": sum(r["d_solved"] for r in schema_records),
        "total_e_solved": sum(r["e_solved"] for r in schema_records),
        "break_even_distribution": dist,
        "verification": {
            "total_decls": len(all_decls),
            "used_axioms": used_axioms,
            "false_accepted": false_accepted,
            "cli_verified": cli_ok,
            "cli_output": cli_out[:400],
        },
    }


def write_report(out_dir: Path, summary: dict[str, Any]) -> None:
    p1 = summary["part1"]
    p2 = summary["part2"]
    lines = [
        "# MathGenesis v4.2: D1-D4 Transfer Benchmark & Break-Even Report",
        "",
        f"- Total elapsed: `{summary['total_elapsed_sec']}s`",
        f"- Budget per target: `{p1['budget_sec']}s` | Targets: `{p1['num_targets']}` across `{p1['num_unseen_schemas']}` unseen schemas",
        f"- Part 1 Lean CLI: `cli_verified={p1['verification']['cli_verified']}`, `used_axioms={p1['verification']['used_axioms']}`, `false_accepted={p1['verification']['false_accepted']}`",
        "",
        "## Part 1: 8-Condition Transfer Results",
        "",
        "| Condition | Solved | Rate | Wall Time (s) | Mean Proof AST Nodes |",
        "|---|---:|---:|---:|---:|",
    ]
    for c in CONDITIONS:
        r = p1["conditions"][c]
        lines.append(f"| `{c}` | {r['solved']}/{r['total']} | **{r['rate']*100:.1f}%** | {r['wall_time_sec']} | {r['mean_proof_ast_nodes']} |")

    lines += [
        "",
        f"- D4 strategy breakdown: `{p1['d4_strategy_counts']}`",
        "",
        "### Pairwise Comparisons (Exact Two-Sided McNemar + 2,000 Paired Bootstrap 95% CI)",
        "",
        "| Comparison | A vs B Solved | Discordant (a_only, b_only) | Diff (95% CI) | Two-Sided McNemar p |",
        "|---|---:|---:|---:|---:|",
    ]
    for k, st in p1["pairwise"].items():
        pval = st["mcnemar_two_sided_p"]
        p_str = f"{pval:.2e}" if (pval > 0 and pval < 1e-4) else f"{pval:.6f}"
        lines.append(
            f"| `{k}` | {st['a_solved']} vs {st['b_solved']} | ({st['a_only']}, {st['b_only']}) | "
            f"{st['diff']:+.4f} [{st['ci95'][0]:+.4f}, {st['ci95'][1]:+.4f}] | `{p_str}` |"
        )

    dist = p2["break_even_distribution"]
    mt = dist["marginal_transfer"]
    ts = dist["total_end_to_end_shared_base"]
    tng = dist["total_end_to_end_non_oracle_guided"]
    lines += [
        "",
        "## Part 2: Multi-Order Break-Even Distribution & Non-Oracle Base-Axiom Speedup",
        "",
        f"- Schemas: `K={p2['k_max']}` | Permutations: `{p2['num_perms']}` | Formation time: `{p2['formation_time_sec']}s`",
        f"- Base axiom time (full discovery): mean `{p2['mean_base_time_sec']}s` -> **TRUE non-oracle bundle-guided** (decl+ops+obs-screening+all failed/proved induction): mean `{p2['mean_non_oracle_guided_base_time_sec']}s` (speedup `{p2['non_oracle_base_speedup_ratio']}x`)",
        f"- Non-oracle bundle axiom attempts/proved/matched bundles: `{p2['total_non_oracle_axioms_attempted']}` attempted / `{p2['total_non_oracle_axioms_proved']}` proved / `{p2['total_non_oracle_matched_bundles']}` matched bundles",
        f"- Solved counts: `D={p2['total_d_solved']}`, `E={p2['total_e_solved']}`",
        f"- Marginal transfer K*: `median={mt['median']}`, `IQR={mt['iqr']}`, `min={mt['min']}`, `max={mt['max']}`, `crossing={mt['pct_crossing']}%`",
        f"- Total end-to-end K* (shared full base): `median={ts['median']}`, `IQR={ts['iqr']}`, `min={ts['min']}`, `max={ts['max']}`, `crossing={ts['pct_crossing']}%`",
        f"- Total end-to-end K* (TRUE non-oracle guided base for D vs full base for E): `median={tng['median']}`, `IQR={tng['iqr']}`, `min={tng['min']}`, `max={tng['max']}`, `crossing={tng['pct_crossing']}%`",
        f"- Part 2 Lean CLI: `cli_verified={p2['verification']['cli_verified']}`, `used_axioms={p2['verification']['used_axioms']}`, `false_accepted={p2['verification']['false_accepted']}`",
    ]
    (out_dir / "d1_d4_transfer_report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser(description="MathGenesis v4.2 D1-D4 Transfer & Break-Even Experiment")
    ap.add_argument("--num-targets", type=int, default=None)
    ap.add_argument("--k-max", type=int, default=None)
    ap.add_argument("--num-perms", type=int, default=None)
    ap.add_argument("--budget-sec", type=float, default=1.0)
    ap.add_argument("--out-dir", type=str, default="runs/v42_d1_d4_transfer")
    ap.add_argument("--part2-only", action="store_true", help="Reuse existing Part 1 from out-dir summary JSON and re-run Part 2 only.")
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_args()

    num_targets = args.num_targets if args.num_targets is not None else (15 if args.smoke else 210)
    k_max = args.k_max if args.k_max is not None else (10 if args.smoke else 100)
    num_perms = args.num_perms if args.num_perms is not None else (3 if args.smoke else 20)

    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = ROOT / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    t_all = time.perf_counter()
    existing_summary = out_dir / "d1_d4_transfer_summary.json"
    if args.part2_only and existing_summary.exists():
        prev = json.loads(existing_summary.read_text(encoding="utf-8"))
        p1 = prev["part1"]
        # Recompute exact unrounded two-sided McNemar p-values cleanly
        for st in p1["pairwise"].values():
            st["mcnemar_two_sided_p"] = exact_two_sided_mcnemar_p(st["a_only"], st["b_only"])
    else:
        p1 = run_part1(out_dir, num_targets=num_targets, budget_sec=args.budget_sec, smoke=args.smoke)
    p2 = run_part2(out_dir, k_max=k_max, num_perms=num_perms)

    summary = {
        "experiment": "v4.2_d1_d4_transfer_and_breakeven",
        "smoke": args.smoke,
        "total_elapsed_sec": round(time.perf_counter() - t_all, 3),
        "part1": p1,
        "part2": p2,
    }
    (out_dir / "d1_d4_transfer_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    write_report(out_dir, summary)
    print(f"[v4.2] COMPLETE in {summary['total_elapsed_sec']}s -> {out_dir / 'd1_d4_transfer_summary.json'}", flush=True)


if __name__ == "__main__":
    main()
