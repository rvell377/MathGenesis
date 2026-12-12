"""Track 4: Stage 1 x Stage 3 Integration — Exogenous Neural Theory-Fit Filter (B2_neural).

Addresses the exact negative finding from Stage 1 (B2 checking every discovered theory
against every unseen holdout op incurred heavy Lean verification overhead).
Trains a randomly-initialized PyTorch scorer strictly on binary exogenous Lean
instantiation outcomes (1 = theory axioms proved on op, 0 = failed) using domain-free
permutation-invariant table statistics + theory AST statistics.
Evaluates frozen weights on strictly unseen worlds comparing B2_all vs B2_neural.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import torch
import torch.nn as nn

from engine.abstract_prover import AbstractTheoryProver, _instantiate_target_prop
from engine.ast_types import Term, app, apps, ast_size, const, define_decl, prove_decl
from engine.concrete_rewriter import parse_concrete_eq, prove_by_concrete_rewriting
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.strict_finite import (
    FiniteCarrier,
    TableOperation,
    discover_equations,
    exhaustive_proof,
    generate_carriers,
    generate_operations,
)
from engine.structural_search import key
from engine.theory_bundler import BundledTheory, TheoryBundler
from evaluator.holdout_bank import HoldoutBank, canonical_equation_key
from experiments.run_h1_benchmark import (
    H1Config,
    MeteredClient,
    _flip_eq_proof,
    _instantiate_raw_law,
    _register_holdout_environment,
    build_world_holdout_bank,
)


def extract_op_theory_features(
    n: int, arity: int, table: tuple[int, ...], theory: BundledTheory
) -> list[float]:
    """Domain-free, permutation-invariant table stats + theory AST stats (10 dims)."""
    counts = [0] * n
    for v in table:
        counts[v] += 1
    total = float(max(1, len(table)))
    img_ratio = sum(1 for c in counts if c > 0) / float(n)
    max_freq = max(counts) / total
    ent = -sum((c / total) * math.log(c / total) for c in counts if c > 0) / max(1e-6, math.log(n))
    if arity == 1:
        diag_fixed = sum(1 for i in range(n) if table[i] == i) / float(n)
        sym_ratio = 0.0
    else:
        diag_fixed = sum(1 for i in range(n) if table[i * n + i] == i) / float(n)
        sym_pairs = sum(1 for i in range(n) for j in range(i + 1, n) if table[i * n + j] == table[j * n + i])
        sym_ratio = sym_pairs / float(max(1, n * (n - 1) // 2))
    avg_law_sz = sum(ast_size(lw) for lw in theory.law_asts) / float(max(1, len(theory.law_asts)))
    return [
        1.0 / float(n),
        float(arity) / 2.0,
        img_ratio,
        max_freq,
        ent,
        diag_fixed,
        sym_ratio,
        float(len(theory.law_asts)) / 6.0,
        avg_law_sz / 40.0,
        float(len(theory.distinct_types)) / 4.0,
    ]


class TheoryFitNet(nn.Module):
    def __init__(self, in_dim: int = 10, hidden_dim: int = 48) -> None:
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(in_dim, hidden_dim),
            nn.GELU(),
            nn.Linear(hidden_dim, hidden_dim),
            nn.GELU(),
            nn.Linear(hidden_dim, 1),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.net(x).squeeze(-1)

    @torch.no_grad()
    def predict_prob(self, feat: list[float]) -> float:
        self.eval()
        return float(torch.sigmoid(self.forward(torch.tensor([feat], dtype=torch.float32)))[0].item())


def _train_fit_net(model: TheoryFitNet, xs: list[list[float]], ys: list[float], *, seed: int = 42) -> dict[str, float]:
    if len(xs) < 4:
        return {"samples": float(len(xs)), "final_loss": 0.0}
    torch.manual_seed(seed)
    x = torch.tensor(xs, dtype=torch.float32)
    y = torch.tensor(ys, dtype=torch.float32)
    pos = max(1.0, float(y.sum().item()))
    neg = max(1.0, float(len(ys) - pos))
    pos_weight = torch.tensor([min(8.0, neg / pos)], dtype=torch.float32)
    opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=1e-4)
    loss_fn = nn.BCEWithLogitsLoss(pos_weight=pos_weight)
    model.train()
    last_loss = 0.0
    for _ in range(25):
        perm = torch.randperm(x.shape[0])
        for i in range(0, x.shape[0], 16):
            idx = perm[i : i + 16]
            opt.zero_grad()
            loss = loss_fn(model(x[idx]), y[idx])
            loss.backward()
            opt.step()
            last_loss = float(loss.item())
    return {"samples": float(len(xs)), "pos": pos, "final_loss": round(last_loss, 4)}


def _run_b2_variant(
    *,
    world_seed: int,
    cfg: H1Config,
    bank: HoldoutBank,
    out_dir: Path,
    fit_model: TheoryFitNet | None,
    fit_threshold: float,
    collect_fit_data: bool,
    verify_cli: bool,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> tuple[dict[str, Any], list[list[float]], list[float]]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    fit_xs: list[list[float]] = []
    fit_ys: list[float] = []

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as raw_client:
        client = MeteredClient(raw_client)
        assert client.init(cfg.foundation, classical_axioms=[]).get("ok")
        db.create_run(f"B2var_s{world_seed}", cfg.foundation, classical_axioms=[], seed=world_seed, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        carriers = generate_carriers(client, db, cfg.exploration_max_card)
        op_table_map: dict[str, tuple[int, int, tuple[int, ...]]] = {}
        concrete_lemmas_by_op: dict[str, list[tuple[str, Term]]] = {}
        op_count = 0
        law_id = 1
        for i, carrier in enumerate(carriers):
            ops, _ = generate_operations(
                client, db, carrier, seed=world_seed + i,
                max_operations=cfg.exploration_max_ops, candidate_budget=cfg.exploration_op_candidates,
                start_id=op_count + 1,
            )
            op_count += len(ops)
            for op in ops:
                op_table_map[op.name] = (len(carrier.constructors), op.arity, op.table)
            laws, _ = discover_equations(
                client, db, carrier, ops,
                max_variables=cfg.exploration_max_vars, max_term_size=cfg.exploration_max_term_size,
                max_terms=cfg.exploration_max_terms, max_laws_per_operation=cfg.exploration_max_laws_per_op,
                start_id=law_id,
            )
            law_id += len(laws)
            for rec in laws:
                concrete_lemmas_by_op.setdefault(rec["operation"], []).append((rec["name"], rec["type"]))

        bundles = TheoryBundler(structural_only=True, drop_unused_var_laws=cfg.drop_unused_var_laws).discover_bundles(
            client, db, max_bundles=cfg.max_bundles
        )
        prover = AbstractTheoryProver()
        abstract_thms_by_theory: dict[str, list[tuple[str, Term]]] = {}
        for th in bundles:
            rep = prover.explore_theory(client, db, th, max_theorems=cfg.max_internal_theorems)
            for athm in rep["abstract_theorems"]:
                d = db.get_declaration(athm["name"])
                if d is not None:
                    cur = d["type_ast"]["body"]["fn"]["body"]["fn"]["arg"]
                    for _ in range(1 + len(th.field_kinds) + len(th.law_asts)):
                        cur = cur["body"]
                    abstract_thms_by_theory.setdefault(th.name, []).append((athm["name"], cur))

        carrier_by_name = _register_holdout_environment(client, db, carriers, bank, cfg.out_of_size_card)
        for spec in list(bank.unseen_ops) + list(bank.out_of_size_ops):
            op_table_map[spec.op_id] = (spec.carrier_size, spec.arity, spec.table)
        client.reset_metrics()

        t_util = time.perf_counter()
        inst_cache: dict[tuple[str, str], dict[str, Any] | None] = {}
        hold_inst_counter = 1
        hold_ax_counter = 1
        solved_counter = 1
        skipped_by_neural = 0
        checked_theories = 0
        task_statuses: list[tuple[str, str, str]] = []  # (task_id, split, status)

        for task in bank.tasks:
            carrier = carrier_by_name[task.carrier_name]
            status = "unsolved"
            req_kind = "u1" if task.op_arity == 1 else "b2"
            n_op, ar_op, tbl_op = op_table_map[task.op_name]

            def _commit_sol(pf: Term) -> bool:
                nonlocal solved_counter, status
                sn = f"MG.T4Sol.{solved_counter:05d}"
                res = client.check_decl(prove_decl(sn, task.goal, pf), commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    solved_counter += 1
                    db.record_declaration("theorem", sn, task.goal, value_ast=pf, used_axioms=[], origin="search")
                    status = "solved"
                    return True
                return False

            for th in bundles:
                if th.field_kinds != [req_kind]:
                    continue
                ck = (task.op_name, th.name)
                if ck not in inst_cache:
                    feat = extract_op_theory_features(n_op, ar_op, tbl_op, th)
                    if fit_model is not None and fit_model.predict_prob(feat) < fit_threshold:
                        inst_cache[ck] = None
                        skipped_by_neural += 1
                        continue
                    checked_theories += 1
                    ax_thms: list[tuple[str, Term]] = []
                    ok_all = True
                    for law_ast in th.law_asts:
                        conc_law = _instantiate_raw_law(law_ast, carrier.name, [task.op_name])
                        pl = parse_concrete_eq(conc_law, carrier.name)
                        if pl is None or (len(carrier.constructors) ** pl[0]) > cfg.max_exhaustive_cases:
                            ok_all = False
                            break
                        ax_pf = exhaustive_proof(conc_law, carrier)
                        ax_name = f"MG.T4Ax.{hold_ax_counter:05d}"
                        res_ax = client.check_decl(prove_decl(ax_name, conc_law, ax_pf), commit=True)
                        if not res_ax.get("ok") or res_ax.get("used_axioms"):
                            ok_all = False
                            break
                        hold_ax_counter += 1
                        db.record_declaration("theorem", ax_name, conc_law, value_ast=ax_pf, used_axioms=[], origin="abstraction")
                        ax_thms.append((ax_name, conc_law))
                    if ok_all and len(ax_thms) == len(th.law_asts):
                        inm = f"MG.T4Inst.{hold_inst_counter:05d}"
                        ival = apps(const(th.ctor_name), const(carrier.name), const(task.op_name), *(const(nm) for nm, _ in ax_thms))
                        ri = client.check_decl(define_decl(inm, const(th.name), ival), commit=True)
                        if ri.get("ok") and not ri.get("used_axioms"):
                            hold_inst_counter += 1
                            db.record_declaration("def", inm, const(th.name), value_ast=ival, used_axioms=[], origin="abstraction")
                            inst_cache[ck] = {"inst_name": inm, "axioms": ax_thms}
                        else:
                            inst_cache[ck] = None
                    else:
                        inst_cache[ck] = None
                    if collect_fit_data:
                        fit_xs.append(feat)
                        fit_ys.append(1.0 if inst_cache[ck] is not None else 0.0)

                entry = inst_cache.get(ck)
                if entry is None:
                    continue
                for athm_name, target_prop in abstract_thms_by_theory.get(th.name, []):
                    inst_prop = _instantiate_target_prop(target_prop, th, carrier.name, [task.op_name])
                    if key(inst_prop) == key(task.goal):
                        if _commit_sol(app(const(athm_name), const(entry["inst_name"]))):
                            break
                    elif canonical_equation_key(inst_prop) == task.eq_key:
                        fl = _flip_eq_proof(carrier.name, task.goal, app(const(athm_name), const(entry["inst_name"])))
                        if fl is not None and _commit_sol(fl):
                            break
                if status == "solved":
                    break
                rw_pf = prove_by_concrete_rewriting(
                    carrier.name, task.op_name, task.op_arity, entry["axioms"], task.goal,
                    max_nodes=cfg.rewrite_max_nodes, max_depth=cfg.rewrite_max_depth,
                )
                if rw_pf is not None and _commit_sol(rw_pf):
                    break

            if status == "unsolved":
                lems = concrete_lemmas_by_op.get(task.op_name, [])
                if lems:
                    rw_pf = prove_by_concrete_rewriting(
                        carrier.name, task.op_name, task.op_arity, lems, task.goal,
                        max_nodes=cfg.rewrite_max_nodes, max_depth=cfg.rewrite_max_depth,
                    )
                    if rw_pf is not None:
                        _commit_sol(rw_pf)

            if status == "unsolved" and (task.carrier_size ** task.num_vars) <= cfg.max_exhaustive_cases:
                _commit_sol(exhaustive_proof(task.goal, carrier))

            task_statuses.append((task.task_id, task.split, status))

        util_sec = time.perf_counter() - t_util
        util_calls, util_lean_ms = client.reset_metrics()
        exported = client.export_lean()
        assert exported.get("ok")
        src = exported["source"]
        (out_dir / "exported.lean").write_text(src, encoding="utf-8")

    cli_ok, _ = verify_lean_file_cli(src, lean_backend_dir.resolve()) if verify_cli else (None, "")

    def _rate(sp: str) -> tuple[float | None, int]:
        sub = task_statuses if sp == "all" else [t for t in task_statuses if t[1] == sp]
        tr = [t for t in sub if bank.ground_truth[t[0]]]
        fa = [t for t in sub if not bank.ground_truth[t[0]]]
        return (round(sum(1 for t in tr if t[2] == "solved") / len(tr), 4) if tr else None, sum(1 for t in fa if t[2] == "solved"))

    r_all, fa_all = _rate("all")
    r_uops, _ = _rate("unseen_ops")
    return (
        {
            "world_seed": world_seed,
            "all_true_solve_rate": r_all,
            "unseen_ops_solve_rate": r_uops,
            "false_accepted": fa_all,
            "util_sec": round(util_sec, 4),
            "util_lean_calls": util_calls,
            "util_lean_ms": round(util_lean_ms, 3),
            "checked_theories": checked_theories,
            "skipped_by_neural": skipped_by_neural,
            "cli_verified": cli_ok,
        },
        fit_xs,
        fit_ys,
    )


def run_track4_b2_neural(
    *,
    train_seeds: list[int],
    eval_seeds: list[int],
    out_dir: Path,
    cfg: H1Config | None = None,
    fit_threshold: float = 0.35,
    verify_cli_on_eval: bool = True,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    hcfg = cfg or H1Config(max_exhaustive_cases=16, drop_unused_var_laws=True)

    # 1. Collect exogenous Lean fit/unfit labels on training worlds
    all_xs: list[list[float]] = []
    all_ys: list[float] = []
    for s in train_seeds:
        bank = build_world_holdout_bank(s, hcfg)
        _, xs, ys = _run_b2_variant(
            world_seed=s, cfg=hcfg, bank=bank, out_dir=out_dir / "train" / f"s{s}",
            fit_model=None, fit_threshold=0.0, collect_fit_data=True, verify_cli=False,
        )
        all_xs.extend(xs)
        all_ys.extend(ys)

    torch.manual_seed(42)
    fit_net = TheoryFitNet()
    train_stats = _train_fit_net(fit_net, all_xs, all_ys, seed=42)

    # 2. Evaluate frozen fit_net on strictly unseen worlds: B2_all vs B2_neural
    eval_all: list[dict[str, Any]] = []
    eval_neur: list[dict[str, Any]] = []
    for s in eval_seeds:
        bank = build_world_holdout_bank(s, hcfg)
        r_all, _, _ = _run_b2_variant(
            world_seed=s, cfg=hcfg, bank=bank, out_dir=out_dir / "eval" / f"s{s}" / "B2_all",
            fit_model=None, fit_threshold=0.0, collect_fit_data=False, verify_cli=verify_cli_on_eval,
        )
        r_neu, _, _ = _run_b2_variant(
            world_seed=s, cfg=hcfg, bank=bank, out_dir=out_dir / "eval" / f"s{s}" / "B2_neural",
            fit_model=fit_net, fit_threshold=fit_threshold, collect_fit_data=False, verify_cli=verify_cli_on_eval,
        )
        eval_all.append(r_all)
        eval_neur.append(r_neu)

    def _agg(recs: list[dict[str, Any]]) -> dict[str, Any]:
        ra = [r["all_true_solve_rate"] for r in recs if r["all_true_solve_rate"] is not None]
        ru = [r["unseen_ops_solve_rate"] for r in recs if r["unseen_ops_solve_rate"] is not None]
        return {
            "worlds": len(recs),
            "mean_all_solve_rate": round(sum(ra) / len(ra), 4) if ra else None,
            "mean_unseen_ops_solve_rate": round(sum(ru) / len(ru), 4) if ru else None,
            "total_false_accepted": sum(r["false_accepted"] for r in recs),
            "mean_util_sec": round(sum(r["util_sec"] for r in recs) / len(recs), 4),
            "mean_util_lean_calls": round(sum(r["util_lean_calls"] for r in recs) / len(recs), 2),
            "mean_util_lean_ms": round(sum(r["util_lean_ms"] for r in recs) / len(recs), 3),
            "mean_skipped_by_neural": round(sum(r["skipped_by_neural"] for r in recs) / len(recs), 2),
            "all_cli_verified": all(r["cli_verified"] is True for r in recs) if verify_cli_on_eval else None,
        }

    summary = {
        "train_worlds": len(train_seeds),
        "eval_worlds": len(eval_seeds),
        "fit_threshold": fit_threshold,
        "train_stats": train_stats,
        "B2_all": _agg(eval_all),
        "B2_neural": _agg(eval_neur),
    }
    (out_dir / "track4_summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
    return summary
