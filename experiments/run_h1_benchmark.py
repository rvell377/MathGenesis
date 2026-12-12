"""H1 Benchmark Runner: Controlled Comparison of B0 / B1 / B2 on Holdout Tasks.

Implements docs/RESEARCH_PROTOCOL.md Sections 4-7:
  - Identical F1 foundation, exploration carriers/operations, holdout task bank,
    and per-task resource budgets across B0, B1, and B2.
  - B0: concrete exhaustive proof within fixed case budget only.
  - B1: B0 + concrete proved lemmas from exploration (bounded BFS rewriting).
  - B2: B1 + discovered abstract theories, internal theorems, and instantiation
        + 1-step transfer (with ALL instantiation & axiom-proof costs billed!).
  - Reports BOTH Total Cost (formation + utilization) and Utilization Cost only,
    cumulative cost curves, total library AST code length (MDL), true-task solve
    rate, zero false acceptance verification, and independent Lean CLI verification.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import sys
import time
import tracemalloc
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.abstract_prover import AbstractTheoryProver, _instantiate_target_prop
from engine.ast_types import TYPE0, Term, app, apps, arrow, bvar, const, define_decl, inductive_decl, lam, prove_decl
from engine.concrete_rewriter import parse_concrete_eq, prove_by_concrete_rewriting
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import EQ_SYMM_NAME
from engine.strict_finite import (
    FiniteCarrier,
    TableOperation,
    commit,
    discover_equations,
    exhaustive_proof,
    generate_carriers,
    generate_operations,
    table_value,
)
from engine.structural_search import key
from engine.theory_bundler import BundledTheory, TheoryBundler
from evaluator.holdout_bank import HoldoutBank, HoldoutTask, build_holdout_bank, canonical_equation_key


@dataclass(frozen=True)
class H1Config:
    foundation: str = "F1"
    exploration_max_card: int = 3
    exploration_max_ops: int = 6
    exploration_op_candidates: int = 64
    exploration_max_vars: int = 2
    exploration_max_term_size: int = 5
    exploration_max_terms: int = 60
    exploration_max_laws_per_op: int = 8
    max_bundles: int = 4
    max_internal_theorems: int = 4
    # Holdout bank config
    unseen_ops_per_size: int = 3
    out_of_size_card: int = 4
    out_of_size_ops_count: int = 4
    max_true_per_op: int = 4
    max_false_per_op: int = 2
    # Fixed solver budgets (shared identically across B0, B1, B2)
    max_exhaustive_cases: int = 27  # 3^3=27, 4^2=16 pass; 4^3=64 hits budget cliff!
    per_task_timeout_sec: float = 2.0
    rewrite_max_nodes: int = 80
    rewrite_max_depth: int = 3
    drop_unused_var_laws: bool = False


class MeteredClient:
    """Thin wrapper around KernelClient that meters calls and Lean check_time_ms per phase."""

    def __init__(self, inner: KernelClient) -> None:
        self.inner = inner
        self.calls = 0
        self.lean_ms = 0.0

    def reset_metrics(self) -> tuple[int, float]:
        snap = (self.calls, self.lean_ms)
        self.calls = 0
        self.lean_ms = 0.0
        return snap

    def init(self, *args: Any, **kwargs: Any) -> dict[str, Any]:
        return self.inner.init(*args, **kwargs)

    def check_decl(self, decl: dict[str, Any], commit: bool = False) -> dict[str, Any]:
        res = self.inner.check_decl(decl, commit=commit)
        self.calls += 1
        self.lean_ms += float(res.get("check_time_ms") or 0.0)
        return res

    def export_lean(self) -> dict[str, Any]:
        return self.inner.export_lean()

    def list_constants(self) -> dict[str, Any]:
        return self.inner.list_constants()


def _instantiate_raw_law(law_ast: Term, carrier_name: str, field_names: list[str]) -> Term:
    """Substitute carrier=bvar(k), field_i=bvar(k-1-i) in a raw BundledTheory law_ast."""
    k = len(field_names)

    def _walk(node: Term, depth: int) -> Term:
        tag = node["tag"]
        if tag == "bvar":
            idx = node["idx"]
            if idx < depth:
                return dict(node)
            rel = idx - depth
            if rel == k:
                return const(carrier_name)
            if 0 <= rel < k:
                return const(field_names[k - 1 - rel])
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
        return dict(node)

    return _walk(law_ast, 0)


def _flip_eq_proof(carrier_name: str, goal: Term, flipped_proof: Term) -> Term | None:
    """Given proof of ``∀ x..., Eq T rhs lhs``, wrap with ``eq_symm`` to prove ``∀ x..., Eq T lhs rhs``."""
    parsed = parse_concrete_eq(goal, carrier_name)
    if parsed is None:
        return None
    nv, lhs, rhs = parsed
    T = const(carrier_name)
    args = [bvar(nv - 1 - i) for i in range(nv)]
    pf = apps(const(EQ_SYMM_NAME, [1]), T, rhs, lhs, apps(flipped_proof, *args))
    for _ in range(nv):
        pf = lam(T, pf)
    return pf


def _register_holdout_environment(
    client: MeteredClient,
    db: KnowledgeDB,
    carriers: list[FiniteCarrier],
    bank: HoldoutBank,
    oos_card: int,
) -> dict[str, FiniteCarrier]:
    """Declare holdout carriers & unseen operations identically across B0, B1, B2."""
    carrier_by_name = {c.name: c for c in carriers}
    carrier_by_size = {len(c.constructors): c for c in carriers}

    # Declare out-of-size carrier if not already present
    oos_name = f"MG.Type.{oos_card - 1:04d}"
    if oos_name not in carrier_by_name:
        cs = [f"{oos_name}.c{i}" for i in range(oos_card)]
        commit(client, db, inductive_decl(oos_name, TYPE0, [(c, const(oos_name)) for c in cs]), origin="search")
        oos_c = FiniteCarrier(oos_name, cs)
        carrier_by_name[oos_name] = oos_c
        carrier_by_size[oos_card] = oos_c

    for spec in list(bank.unseen_ops) + list(bank.out_of_size_ops):
        c = carrier_by_size[spec.carrier_size]
        ty = const(c.name)
        for _ in range(spec.arity):
            ty = arrow(const(c.name), ty)
        commit(client, db, define_decl(spec.op_id, ty, table_value(c, spec.arity, spec.table)), origin="search")
    return carrier_by_name


def run_condition(
    *,
    condition: str,  # "B0" | "B1" | "B2"
    world_seed: int,
    cfg: H1Config,
    bank: HoldoutBank,
    out_dir: Path,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    if condition not in ("B0", "B1", "B2"):
        raise ValueError(f"Unknown condition: {condition}")
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    tracemalloc.start()
    t_form_start = time.perf_counter()

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as raw_client:
        client = MeteredClient(raw_client)
        assert client.init(cfg.foundation, classical_axioms=[]).get("ok")
        db.create_run(f"{condition}_seed{world_seed}", cfg.foundation, classical_axioms=[], seed=world_seed, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)
        # Mark logical helpers as foundation origin per PLAN_STRICT_DISCOVERY.md
        db._conn.execute("UPDATE declarations SET origin = 'foundation' WHERE name LIKE 'MG.H.%' OR name LIKE 'MG.Helper.%'")
        db._conn.commit()

        # Exploration phase: identical carriers & operations across all conditions
        carriers = generate_carriers(client, db, cfg.exploration_max_card)
        exp_ops_by_carrier: list[tuple[FiniteCarrier, list[TableOperation]]] = []
        op_count = 0
        for i, carrier in enumerate(carriers):
            ops, _ = generate_operations(
                client, db, carrier,
                seed=world_seed + i,
                max_operations=cfg.exploration_max_ops,
                candidate_budget=cfg.exploration_op_candidates,
                start_id=op_count + 1,
            )
            op_count += len(ops)
            exp_ops_by_carrier.append((carrier, ops))

        concrete_lemmas_by_op: dict[str, list[tuple[str, Term]]] = {}
        bundles: list[BundledTheory] = []
        abstract_thms_by_theory: dict[str, list[tuple[str, Term]]] = {}

        if condition in ("B1", "B2"):
            law_id = 1
            for carrier, ops in exp_ops_by_carrier:
                laws, _ = discover_equations(
                    client, db, carrier, ops,
                    max_variables=cfg.exploration_max_vars,
                    max_term_size=cfg.exploration_max_term_size,
                    max_terms=cfg.exploration_max_terms,
                    max_laws_per_operation=cfg.exploration_max_laws_per_op,
                    start_id=law_id,
                )
                law_id += len(laws)
                for rec in laws:
                    concrete_lemmas_by_op.setdefault(rec["operation"], []).append((rec["name"], rec["type"]))

        if condition == "B2":
            bundles = TheoryBundler(
                structural_only=True,
                drop_unused_var_laws=cfg.drop_unused_var_laws,
            ).discover_bundles(
                client, db, max_bundles=cfg.max_bundles
            )
            prover = AbstractTheoryProver()
            for th in bundles:
                rep = prover.explore_theory(client, db, th, max_theorems=cfg.max_internal_theorems)
                # Recover each abstract theorem's target_prop from the DB declaration's rec.{1} minor
                for athm in rep["abstract_theorems"]:
                    d = db.get_declaration(athm["name"])
                    if d is not None:
                        # Store (thm_name, target_prop) extracted from type_ast:
                        # ∀ M, (fun M => rec.{1} (fun _ => Prop) (fun A f.. h.. => target_prop) M) M
                        body_app = d["type_ast"]["body"]
                        pred_lam = body_app["fn"]["body"]  # apps(rec, motive, pred_minor, bvar(0))
                        pred_minor = pred_lam["fn"]["arg"]
                        # Peel 1 + k + m lambdas to get target_prop
                        cur = pred_minor
                        for _ in range(1 + len(th.field_kinds) + len(th.law_asts)):
                            cur = cur["body"]
                        abstract_thms_by_theory.setdefault(th.name, []).append((athm["name"], cur))

        formation_wall_sec = time.perf_counter() - t_form_start
        form_calls, form_lean_ms = client.reset_metrics()

        # Register holdout carriers & unseen operations (excluded from formation cost; identical for B0/B1/B2)
        carrier_by_name = _register_holdout_environment(client, db, carriers, bank, cfg.out_of_size_card)
        client.reset_metrics()  # Do not charge environment setup as utilization cost

        # Evaluation phase (Utilization Cost metered per task)
        t_util_start = time.perf_counter()
        # Cache for B2 theory instantiation on (op_name, theory_name):
        # None -> checked and failed; dict -> {"inst_name": str, "axioms": list[(thm_name, goal)]}
        inst_cache: dict[tuple[str, str], dict[str, Any] | None] = {}
        hold_inst_counter = 1
        hold_ax_counter = 1
        solved_counter = 1

        task_records: list[dict[str, Any]] = []
        cum_util_sec = 0.0
        cum_util_lean_ms = 0.0
        theories_applicable_ops: set[tuple[str, str]] = set()
        theories_tested_ops: set[tuple[str, str]] = set()

        for task in bank.tasks:
            t_task_0 = time.perf_counter()
            c_before = client.calls
            ms_before = client.lean_ms
            carrier = carrier_by_name[task.carrier_name]
            status = "unsolved"  # solved | budget_exceeded | timeout | unsolved
            method = "none"
            proof_ast_size = 0

            def _try_commit_solution(pf: Term, used_method: str) -> bool:
                nonlocal solved_counter, status, method, proof_ast_size
                sol_name = f"MG.Sol.{condition}.{solved_counter:05d}"
                decl = prove_decl(sol_name, task.goal, pf)
                res = client.check_decl(decl, commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    solved_counter += 1
                    db.record_declaration("theorem", sol_name, task.goal, value_ast=pf, used_axioms=[], origin="search")
                    status = "solved"
                    method = used_method
                    proof_ast_size = db.get_declaration(sol_name)["ast_size"]
                    return True
                return False

            # --- B2: Abstract Theory Instantiation + 1-Step Transfer + Axiom Rewriting ---
            if condition == "B2" and status != "solved":
                req_kind = "u1" if task.op_arity == 1 else "b2"
                for th in bundles:
                    if time.perf_counter() - t_task_0 > cfg.per_task_timeout_sec:
                        status = "timeout"
                        break
                    if th.field_kinds != [req_kind]:
                        continue
                    cache_key = (task.op_name, th.name)
                    if cache_key not in inst_cache:
                        theories_tested_ops.add(cache_key)
                        # Bill ALL axiom checks & instantiation to Utilization Cost!
                        ax_thms: list[tuple[str, Term]] = []
                        ok_all = True
                        for law_ast in th.law_asts:
                            if time.perf_counter() - t_task_0 > cfg.per_task_timeout_sec:
                                ok_all = False
                                break
                            conc_law = _instantiate_raw_law(law_ast, carrier.name, [task.op_name])
                            parsed_l = parse_concrete_eq(conc_law, carrier.name)
                            if parsed_l is None:
                                ok_all = False
                                break
                            nv_l = parsed_l[0]
                            if (len(carrier.constructors) ** nv_l) > cfg.max_exhaustive_cases:
                                ok_all = False
                                break
                            ax_pf = exhaustive_proof(conc_law, carrier)
                            ax_name = f"MG.HoldAx.{hold_ax_counter:05d}"
                            res_ax = client.check_decl(prove_decl(ax_name, conc_law, ax_pf), commit=True)
                            if not res_ax.get("ok") or res_ax.get("used_axioms"):
                                ok_all = False
                                break
                            hold_ax_counter += 1
                            db.record_declaration("theorem", ax_name, conc_law, value_ast=ax_pf, used_axioms=[], origin="abstraction")
                            ax_thms.append((ax_name, conc_law))
                        if ok_all and len(ax_thms) == len(th.law_asts):
                            inst_name = f"MG.HoldInst.{hold_inst_counter:05d}"
                            inst_val = apps(const(th.ctor_name), const(carrier.name), const(task.op_name), *(const(n) for n, _ in ax_thms))
                            res_i = client.check_decl(define_decl(inst_name, const(th.name), inst_val), commit=True)
                            if res_i.get("ok") and not res_i.get("used_axioms"):
                                hold_inst_counter += 1
                                db.record_declaration("def", inst_name, const(th.name), value_ast=inst_val, used_axioms=[], origin="abstraction")
                                inst_cache[cache_key] = {"inst_name": inst_name, "axioms": ax_thms}
                                theories_applicable_ops.add(cache_key)
                            else:
                                inst_cache[cache_key] = None
                        else:
                            inst_cache[cache_key] = None

                    entry = inst_cache.get(cache_key)
                    if entry is None:
                        continue
                    # 1) Try 1-step transfer of proved abstract theorems MG.TThm.*
                    for athm_name, target_prop in abstract_thms_by_theory.get(th.name, []):
                        inst_prop = _instantiate_target_prop(target_prop, th, carrier.name, [task.op_name])
                        if key(inst_prop) == key(task.goal):
                            if _try_commit_solution(app(const(athm_name), const(entry["inst_name"])), "b2_transfer"):
                                break
                        elif canonical_equation_key(inst_prop) == task.eq_key:
                            flipped = _flip_eq_proof(carrier.name, task.goal, app(const(athm_name), const(entry["inst_name"])))
                            if flipped is not None and _try_commit_solution(flipped, "b2_transfer_symm"):
                                break
                    if status == "solved":
                        break
                    # 2) Try direct axiom match or bounded BFS rewriting from instantiated theory axioms
                    rw_pf = prove_by_concrete_rewriting(
                        carrier.name, task.op_name, task.op_arity, entry["axioms"], task.goal,
                        max_nodes=cfg.rewrite_max_nodes, max_depth=cfg.rewrite_max_depth,
                    )
                    if rw_pf is not None and _try_commit_solution(rw_pf, "b2_axiom_rewrite"):
                        break

            # --- B1 (and B2 fallback): Concrete Lemma Rewriting ---
            if condition in ("B1", "B2") and status == "unsolved":
                lemmas = concrete_lemmas_by_op.get(task.op_name, [])
                if lemmas and (time.perf_counter() - t_task_0) <= cfg.per_task_timeout_sec:
                    rw_pf = prove_by_concrete_rewriting(
                        carrier.name, task.op_name, task.op_arity, lemmas, task.goal,
                        max_nodes=cfg.rewrite_max_nodes, max_depth=cfg.rewrite_max_depth,
                    )
                    if rw_pf is not None:
                        _try_commit_solution(rw_pf, "b1_concrete_rewrite")

            # --- B0 (and B1/B2 fallback): Exhaustive Finite Proof within Fixed Case Budget ---
            if status == "unsolved":
                if (time.perf_counter() - t_task_0) > cfg.per_task_timeout_sec:
                    status = "timeout"
                elif (task.carrier_size ** task.num_vars) > cfg.max_exhaustive_cases:
                    status = "budget_exceeded"
                else:
                    ex_pf = exhaustive_proof(task.goal, carrier)
                    _try_commit_solution(ex_pf, "b0_exhaustive")

            task_wall_sec = time.perf_counter() - t_task_0
            task_calls = client.calls - c_before
            task_lean_ms = client.lean_ms - ms_before
            cum_util_sec += task_wall_sec
            cum_util_lean_ms += task_lean_ms
            task_records.append(
                {
                    "task_id": task.task_id,
                    "split": task.split,
                    "carrier_size": task.carrier_size,
                    "num_vars": task.num_vars,
                    "unused_var": task.unused_var,
                    "status": status,
                    "method": method,
                    "wall_sec": round(task_wall_sec, 6),
                    "lean_calls": task_calls,
                    "lean_ms": round(task_lean_ms, 4),
                    "proof_ast_size": proof_ast_size,
                    "cum_util_sec": round(cum_util_sec, 6),
                    "cum_total_sec": round(formation_wall_sec + cum_util_sec, 6),
                }
            )

        util_wall_sec = time.perf_counter() - t_util_start
        util_calls, util_lean_ms = client.reset_metrics()

        # Total library MDL code length (all non-foundation declarations in DB)
        all_decls = db.list_declarations()
        non_found_decls = [d for d in all_decls if d["origin"] != "foundation"]
        total_library_ast_nodes = sum(int(d["ast_size"]) for d in non_found_decls)
        any_axioms = any(d["used_axioms"] for d in all_decls)

        exported = client.export_lean()
        assert exported.get("ok")
        source = exported["source"]
        (out_dir / "exported.lean").write_text(source, encoding="utf-8")

    _, peak_mem_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    cli_ok, cli_out = verify_lean_file_cli(source, lean_backend_dir.resolve()) if verify_cli else (None, "not_run")

    # Offline evaluation against evaluator's private ground_truth
    splits: dict[str, dict[str, Any]] = {}
    for split_name in ("all", "unseen_props", "unseen_ops", "out_of_size"):
        subset = task_records if split_name == "all" else [r for r in task_records if r["split"] == split_name]
        true_recs = [r for r in subset if bank.ground_truth[r["task_id"]]]
        false_recs = [r for r in subset if not bank.ground_truth[r["task_id"]]]
        true_solved = sum(1 for r in true_recs if r["status"] == "solved")
        false_accepted = sum(1 for r in false_recs if r["status"] == "solved")
        budget_exceeded = sum(1 for r in true_recs if r["status"] == "budget_exceeded")
        timeouts = sum(1 for r in true_recs if r["status"] == "timeout")
        splits[split_name] = {
            "num_tasks": len(subset),
            "num_true": len(true_recs),
            "num_false": len(false_recs),
            "true_solved": true_solved,
            "true_solve_rate": round(true_solved / len(true_recs), 4) if true_recs else None,
            "false_accepted": false_accepted,
            "true_budget_exceeded": budget_exceeded,
            "true_timeouts": timeouts,
        }

    method_counts: dict[str, int] = {}
    for r in task_records:
        if r["status"] == "solved":
            method_counts[r["method"]] = method_counts.get(r["method"], 0) + 1

    result = {
        "condition": condition,
        "world_seed": world_seed,
        "formation_cost": {
            "wall_sec": round(formation_wall_sec, 4),
            "lean_calls": form_calls,
            "lean_ms": round(form_lean_ms, 3),
        },
        "utilization_cost": {
            "wall_sec": round(util_wall_sec, 4),
            "lean_calls": util_calls,
            "lean_ms": round(util_lean_ms, 3),
        },
        "total_cost": {
            "wall_sec": round(formation_wall_sec + util_wall_sec, 4),
            "lean_calls": form_calls + util_calls,
            "lean_ms": round(form_lean_ms + util_lean_ms, 3),
        },
        "total_library_ast_nodes": total_library_ast_nodes,
        "peak_memory_mb": round(peak_mem_bytes / (1024 * 1024), 3),
        "num_bundles": len(bundles),
        "theory_applicability_rate": (
            round(len(theories_applicable_ops) / len(theories_tested_ops), 4)
            if theories_tested_ops
            else None
        ),
        "method_counts": method_counts,
        "splits": splits,
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
        "tasks": task_records,
    }
    (out_dir / "condition_result.json").write_text(json.dumps(result, indent=2, ensure_ascii=False), encoding="utf-8")
    return result


def build_world_holdout_bank(world_seed: int, cfg: H1Config, lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR) -> HoldoutBank:
    """Run the exploration phase once in an ephemeral DB to construct the shared HoldoutBank."""
    import tempfile

    with tempfile.TemporaryDirectory(prefix="mg_h1_bank_") as td:
        with KnowledgeDB(Path(td) / "k.db") as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
            assert client.init(cfg.foundation, classical_axioms=[]).get("ok")
            db.create_run("bank_build", cfg.foundation, classical_axioms=[], seed=world_seed, reward_weights={}, lean_version="4.24.0")
            carriers = generate_carriers(client, db, cfg.exploration_max_card)
            exp_ops: list[tuple[FiniteCarrier, TableOperation]] = []
            proved_goals: list[Term] = []
            op_count = 0
            law_id = 1
            for i, carrier in enumerate(carriers):
                ops, _ = generate_operations(
                    client, db, carrier,
                    seed=world_seed + i,
                    max_operations=cfg.exploration_max_ops,
                    candidate_budget=cfg.exploration_op_candidates,
                    start_id=op_count + 1,
                )
                op_count += len(ops)
                for op in ops:
                    exp_ops.append((carrier, op))
                laws, _ = discover_equations(
                    client, db, carrier, ops,
                    max_variables=cfg.exploration_max_vars,
                    max_term_size=cfg.exploration_max_term_size,
                    max_terms=cfg.exploration_max_terms,
                    max_laws_per_operation=cfg.exploration_max_laws_per_op,
                    start_id=law_id,
                )
                law_id += len(laws)
                proved_goals.extend(rec["type"] for rec in laws)

    return build_holdout_bank(
        exploration_carriers=carriers,
        exploration_ops=exp_ops,
        exploration_proved_goals=proved_goals,
        holdout_seed=world_seed * 10007 + 7919,
        unseen_ops_per_size=cfg.unseen_ops_per_size,
        out_of_size_card=cfg.out_of_size_card,
        out_of_size_ops_count=cfg.out_of_size_ops_count,
        max_true_per_op=cfg.max_true_per_op,
        max_false_per_op=cfg.max_false_per_op,
        out_of_size_carrier_name=f"MG.Type.{cfg.out_of_size_card - 1:04d}",
    )


def run_h1_suite(
    *,
    seeds: list[int],
    cfg: H1Config,
    out_dir: Path,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    world_results: list[dict[str, Any]] = []

    for seed in seeds:
        bank = build_world_holdout_bank(seed, cfg, lean_backend_dir=lean_backend_dir)
        cond_res: dict[str, Any] = {}
        for cond in ("B0", "B1", "B2"):
            cond_res[cond] = run_condition(
                condition=cond,
                world_seed=seed,
                cfg=cfg,
                bank=bank,
                out_dir=out_dir / f"world_seed{seed}" / cond,
                verify_cli=verify_cli,
                lean_backend_dir=lean_backend_dir,
            )
        world_results.append(
            {
                "seed": seed,
                "num_holdout_tasks": len(bank.tasks),
                "num_true_tasks": sum(1 for v in bank.ground_truth.values() if v),
                "num_false_tasks": sum(1 for v in bank.ground_truth.values() if not v),
                "B0": cond_res["B0"],
                "B1": cond_res["B1"],
                "B2": cond_res["B2"],
            }
        )

    # Aggregate across worlds (world/seed is the independent statistical unit!)
    agg: dict[str, Any] = {}
    for cond in ("B0", "B1", "B2"):
        rates_all = [w[cond]["splits"]["all"]["true_solve_rate"] for w in world_results if w[cond]["splits"]["all"]["true_solve_rate"] is not None]
        rates_oos = [w[cond]["splits"]["out_of_size"]["true_solve_rate"] for w in world_results if w[cond]["splits"]["out_of_size"]["true_solve_rate"] is not None]
        rates_unseen_ops = [w[cond]["splits"]["unseen_ops"]["true_solve_rate"] for w in world_results if w[cond]["splits"]["unseen_ops"]["true_solve_rate"] is not None]
        rates_unseen_props = [w[cond]["splits"]["unseen_props"]["true_solve_rate"] for w in world_results if w[cond]["splits"]["unseen_props"]["true_solve_rate"] is not None]
        agg[cond] = {
            "mean_true_solve_rate_all": round(sum(rates_all) / len(rates_all), 4) if rates_all else None,
            "mean_true_solve_rate_unseen_props": round(sum(rates_unseen_props) / len(rates_unseen_props), 4) if rates_unseen_props else None,
            "mean_true_solve_rate_unseen_ops": round(sum(rates_unseen_ops) / len(rates_unseen_ops), 4) if rates_unseen_ops else None,
            "mean_true_solve_rate_out_of_size": round(sum(rates_oos) / len(rates_oos), 4) if rates_oos else None,
            "total_false_accepted": sum(w[cond]["splits"]["all"]["false_accepted"] for w in world_results),
            "mean_formation_sec": round(sum(w[cond]["formation_cost"]["wall_sec"] for w in world_results) / len(world_results), 4),
            "mean_utilization_sec": round(sum(w[cond]["utilization_cost"]["wall_sec"] for w in world_results) / len(world_results), 4),
            "mean_total_sec": round(sum(w[cond]["total_cost"]["wall_sec"] for w in world_results) / len(world_results), 4),
            "mean_utilization_lean_ms": round(sum(w[cond]["utilization_cost"]["lean_ms"] for w in world_results) / len(world_results), 3),
            "mean_total_lean_ms": round(sum(w[cond]["total_cost"]["lean_ms"] for w in world_results) / len(world_results), 3),
            "mean_library_ast_nodes": round(sum(w[cond]["total_library_ast_nodes"] for w in world_results) / len(world_results), 1),
            "all_cli_verified": all(w[cond]["cli_verified"] is True for w in world_results) if verify_cli else None,
            "any_axioms": any(w[cond]["any_axioms"] for w in world_results),
        }

    # Paired per-world differences (B2 - B1, B2 - B0)
    paired_diffs = []
    for w in world_results:
        r0 = w["B0"]["splits"]["all"]["true_solve_rate"] or 0.0
        r1 = w["B1"]["splits"]["all"]["true_solve_rate"] or 0.0
        r2 = w["B2"]["splits"]["all"]["true_solve_rate"] or 0.0
        o0 = w["B0"]["splits"]["out_of_size"]["true_solve_rate"] or 0.0
        o1 = w["B1"]["splits"]["out_of_size"]["true_solve_rate"] or 0.0
        o2 = w["B2"]["splits"]["out_of_size"]["true_solve_rate"] or 0.0
        paired_diffs.append(
            {
                "seed": w["seed"],
                "all_diff_B2_minus_B1": round(r2 - r1, 4),
                "all_diff_B2_minus_B0": round(r2 - r0, 4),
                "oos_diff_B2_minus_B1": round(o2 - o1, 4),
                "oos_diff_B2_minus_B0": round(o2 - o0, 4),
                "total_sec_B2_minus_B1": round(w["B2"]["total_cost"]["wall_sec"] - w["B1"]["total_cost"]["wall_sec"], 4),
                "util_sec_B2_minus_B1": round(w["B2"]["utilization_cost"]["wall_sec"] - w["B1"]["utilization_cost"]["wall_sec"], 4),
                "b2_methods": w["B2"]["method_counts"],
            }
        )

    summary = {
        "config": asdict(cfg),
        "seeds": seeds,
        "aggregate": agg,
        "paired_diffs": paired_diffs,
        "worlds": [
            {
                "seed": w["seed"],
                "num_holdout_tasks": w["num_holdout_tasks"],
                "num_true_tasks": w["num_true_tasks"],
                "num_false_tasks": w["num_false_tasks"],
                **{
                    c: {k: v for k, v in w[c].items() if k != "tasks"}
                    for c in ("B0", "B1", "B2")
                },
            }
            for w in world_results
        ],
    }
    (out_dir / "h1_summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    # Markdown report
    lines = [
        "# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)",
        "",
        f"- **Foundation**: `{cfg.foundation}` | **Worlds (independent seeds)**: `{seeds}` | **Max Exhaustive Cases**: `{cfg.max_exhaustive_cases}`",
        "",
        "## Aggregate Summary Across Worlds",
        "",
        "| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for c in ("B0", "B1", "B2"):
        a = agg[c]
        fmt = lambda x: f"{x*100:.1f}%" if x is not None else "N/A"
        lines.append(
            f"| `{c}` | {fmt(a['mean_true_solve_rate_all'])} | {fmt(a['mean_true_solve_rate_unseen_props'])} "
            f"| {fmt(a['mean_true_solve_rate_unseen_ops'])} | {fmt(a['mean_true_solve_rate_out_of_size'])} "
            f"| {a['total_false_accepted']} | {a['mean_formation_sec']:.3f} | {a['mean_utilization_sec']:.3f} "
            f"| {a['mean_total_sec']:.3f} | {a['mean_library_ast_nodes']:.0f} | {'PASS' if a['all_cli_verified'] else 'FAIL'} |"
        )
    lines.extend(["", "## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)", "", "| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |", "|---:|---:|---:|---:|---:|---|"])
    for d in paired_diffs:
        lines.append(
            f"| {d['seed']} | {d['all_diff_B2_minus_B1']*100:+.1f}pt | {d['oos_diff_B2_minus_B1']*100:+.1f}pt "
            f"| {d['util_sec_B2_minus_B1']:+.3f}s | {d['total_sec_B2_minus_B1']:+.3f}s | `{d['b2_methods']}` |"
        )
    (out_dir / "h1_report.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run H1 B0/B1/B2 holdout comparison.")
    parser.add_argument("--seeds", type=int, nargs="+", default=[0, 1, 2])
    parser.add_argument("--max-exhaustive-cases", type=int, default=27)
    parser.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "h1_dev_v1")
    parser.add_argument("--no-cli", action="store_true")
    args = parser.parse_args()
    cfg = H1Config(max_exhaustive_cases=args.max_exhaustive_cases)
    run_h1_suite(seeds=args.seeds, cfg=cfg, out_dir=args.out_dir, verify_cli=not args.no_cli)
    print((args.out_dir / "h1_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
