"""v0.2 Multi-Generation Neural-Guided Open-Ended Discovery Runner (`V02_random` vs `V02_neural`).

Starts from data-free Foundation-1 (zero Nat, zero axioms):
  - Progressively generates new inductive types across generations ((0,0), (0,0,0), (0,1), (0,2), (0,1,1))
  - Synthesizes generic T.rec ops and computes non-degeneracy image entropy D(d)
  - Builds a multi-framework candidate goal pool (equational, ∀∃ inverse, R_f preorder Horn clauses)
  - Selects strictly up to `max_proof_attempts_per_gen` goals via random vs randomly-initialized Transformer
  - Extracts cross-type abstractions (MG.XAbs.*), scores with V02RewardEvaluator + MAP-Elites Archive
  - Warm-start trains the Transformer every generation via RWR + pos/neg Value Head

Usage:
    uv run python experiments/run_v02_neural.py --config experiments/configs/V02_neural_open.yaml --out-dir runs/v02_neural_v0.1
"""

from __future__ import annotations

import argparse
import json
import random
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import torch

from engine.ast_types import Term, app, apps, arrow, bvar, const, forall_, lam
from engine.inductive_synth import (
    DiscoveredOp,
    GenericRecursorOpSynthesizer,
    InductiveSpec,
    InductiveTypeSynthesizer,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import (
    EXISTS_NAME,
    RelationSynthesizer,
    UniversalProver,
    _eq_t,
    ensure_f1_eq_helpers,
)
from engine.v02_reward import (
    MAPElitesArchive,
    V02RewardEvaluator,
    compute_image_entropy_multiplier,
)
from experiments.run import load_config
from experiments.run_v02_open import discover_cross_type_abstractions
from models.tokenizer import ASTTokenizer
from models.train import ReplayBuffer, make_neural_scorer, train_generation
from models.transformer import MathGenesisTransformer, TransformerConfig


@dataclass
class CandidateGoal:
    goal_id: str
    kind: str  # involution, right_identity, comm, assoc, exists_inverse, rel_refl, rel_trans
    spec: InductiveSpec
    op: DiscoveredOp
    type_ast: Term
    e_ctor: str | None = None
    rel_name: str | None = None
    attempted: bool = False
    proved_name: str | None = None


def _build_candidate_goals_for_type(
    client: KernelClient,
    db: KnowledgeDB,
    spec: InductiveSpec,
    ops: list[DiscoveredOp],
    rel_synth: RelationSynthesizer,
    step: int,
) -> tuple[list[CandidateGoal], dict[str, str]]:
    """Build candidate goals across equational, ∀∃ inverse, and relational Horn-clause frameworks."""
    T = const(spec.name)
    goals: list[CandidateGoal] = []
    op_to_rel: dict[str, str] = {}
    base_ctors = [c for c, a in zip(spec.ctor_names, spec.ctor_arities) if a == 0]

    for op in ops:
        if op.arity == 1:
            u = const(op.name)
            inv_ty = forall_(T, _eq_t(T, app(u, app(u, bvar(0))), bvar(0)), name="x")
            goals.append(CandidateGoal(f"{op.name}:inv", "involution", spec, op, inv_ty))
            if spec.is_finite:
                idem_ty = forall_(T, _eq_t(T, app(u, app(u, bvar(0))), app(u, bvar(0))), name="x")
                goals.append(CandidateGoal(f"{op.name}:idem", "idempotence", spec, op, idem_ty))
        elif op.arity == 2:
            f = const(op.name)
            # Synthesize factor relation R_f right away so relational goals can compete in the same pool!
            rel_rec = rel_synth.synthesize_factor_relation(client, db, spec, op, step=step)
            rel_name = rel_rec["name"] if rel_rec is not None else None
            if rel_name:
                op_to_rel[op.name] = rel_name

            for c_name in base_ctors[:2]:
                e = const(c_name)
                rid_ty = forall_(T, _eq_t(T, apps(f, bvar(0), e), bvar(0)), name="x")
                goals.append(CandidateGoal(f"{op.name}:rid:{c_name}", "right_identity", spec, op, rid_ty, e_ctor=c_name))
                if spec.is_finite:
                    pred_x = lam(T, _eq_t(T, apps(f, bvar(1), bvar(0)), e), name="y")
                    inv_ex_ty = forall_(T, apps(const(EXISTS_NAME, [1]), T, pred_x), name="x")
                    goals.append(CandidateGoal(f"{op.name}:exinv:{c_name}", "exists_inverse", spec, op, inv_ex_ty, e_ctor=c_name))
            if spec.is_finite:
                comm_ty = forall_(T, forall_(T, _eq_t(T, apps(f, bvar(1), bvar(0)), apps(f, bvar(0), bvar(1))), name="y"), name="x")
                goals.append(CandidateGoal(f"{op.name}:comm", "commutativity", spec, op, comm_ty))
            assoc_ty = forall_(
                T,
                forall_(
                    T,
                    forall_(T, _eq_t(T, apps(f, apps(f, bvar(2), bvar(1)), bvar(0)), apps(f, bvar(2), apps(f, bvar(1), bvar(0)))), name="z"),
                    name="y",
                ),
                name="x",
            )
            goals.append(CandidateGoal(f"{op.name}:assoc", "associativity", spec, op, assoc_ty))
            if rel_name is not None:
                R = const(rel_name)
                refl_ty = forall_(T, apps(R, bvar(0), bvar(0)), name="x")
                trans_ty = forall_(
                    T,
                    forall_(
                        T,
                        forall_(T, arrow(apps(R, bvar(2), bvar(1)), arrow(apps(R, bvar(1), bvar(0)), apps(R, bvar(2), bvar(0)))), name="z"),
                        name="y",
                    ),
                    name="x",
                )
                goals.append(CandidateGoal(f"{rel_name}:refl", "rel_refl", spec, op, refl_ty, rel_name=rel_name))
                goals.append(CandidateGoal(f"{rel_name}:trans", "rel_trans", spec, op, trans_ty, rel_name=rel_name))
    return goals, op_to_rel


def _attempt_goal(
    prover: UniversalProver,
    client: KernelClient,
    db: KnowledgeDB,
    g: CandidateGoal,
    proved_rid: dict[str, tuple[str, str]],  # op_name -> (thm_name, e_ctor)
    proved_assoc: dict[str, str],  # op_name -> thm_name
    step: int,
) -> dict[str, Any] | None:
    spec, op = g.spec, g.op
    f = const(op.name)
    if g.kind == "involution":
        if spec.is_finite:
            return prover._prove_finite_eq(
                client, db, spec, 1, lambda a, u=f: app(u, app(u, a[0])), lambda a: a[0],
                [(spec.name, "type_uses"), (op.name, "type_uses")], step=step, tag="involution",
            )
        return prover._prove_recursive_involution(client, db, spec, op.name, step=step)
    if g.kind == "idempotence" and spec.is_finite:
        return prover._prove_finite_eq(
            client, db, spec, 1, lambda a, u=f: app(u, app(u, a[0])), lambda a, u=f: app(u, a[0]),
            [(spec.name, "type_uses"), (op.name, "type_uses")], step=step, tag="idempotence",
        )
    if g.kind == "right_identity" and g.e_ctor is not None:
        e = const(g.e_ctor)
        if spec.is_finite:
            res = prover._prove_finite_eq(
                client, db, spec, 1, lambda a, f=f, e=e: apps(f, a[0], e), lambda a: a[0],
                [(spec.name, "type_uses"), (op.name, "type_uses")], step=step, tag="right_identity",
            )
            if res is not None:
                proved_rid[op.name] = (res["name"], g.e_ctor)
            return res
        id_thm, id_ctor, _ = prover._prove_recursive_right_id_and_assoc(client, db, spec, op.name, step=step)
        if id_thm is not None and id_ctor is not None:
            proved_rid[op.name] = (id_thm["name"], id_ctor)
        return id_thm
    if g.kind == "commutativity" and spec.is_finite:
        return prover._prove_finite_eq(
            client, db, spec, 2, lambda a, f=f: apps(f, a[0], a[1]), lambda a, f=f: apps(f, a[1], a[0]),
            [(spec.name, "type_uses"), (op.name, "type_uses")], step=step, tag="commutativity",
        )
    if g.kind == "associativity":
        if spec.is_finite:
            res = prover._prove_finite_eq(
                client, db, spec, 3,
                lambda a, f=f: apps(f, apps(f, a[0], a[1]), a[2]),
                lambda a, f=f: apps(f, a[0], apps(f, a[1], a[2])),
                [(spec.name, "type_uses"), (op.name, "type_uses")], step=step, tag="associativity",
            )
        else:
            _, _, res = prover._prove_recursive_right_id_and_assoc(client, db, spec, op.name, step=step)
        if res is not None:
            proved_assoc[op.name] = res["name"]
        return res
    if g.kind == "exists_inverse" and spec.is_finite and g.e_ctor is not None:
        return prover._prove_finite_inverse_exists(client, db, spec, op.name, g.e_ctor, step=step)
    if g.kind == "rel_refl" and g.rel_name is not None:
        rid = proved_rid.get(op.name)
        if rid is None:
            return None
        return prover._prove_relation_refl(client, db, spec, g.rel_name, op.name, rid[1], rid[0], step=step)
    if g.kind == "rel_trans" and g.rel_name is not None:
        assoc_n = proved_assoc.get(op.name)
        if assoc_n is None:
            return None
        return prover._prove_relation_trans(client, db, spec, g.rel_name, op.name, assoc_n, step=step)
    return None


def run_v02_neural_experiment(
    config: dict[str, Any],
    *,
    mode: str = "V02_neural",
    run_dir: Path,
    seed_override: int | None = None,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    if mode not in ("V02_random", "V02_neural"):
        raise ValueError(f"Unknown mode: {mode}")

    t0 = time.perf_counter()
    seed = int(seed_override if seed_override is not None else config.get("seed", 42))
    sigs = [tuple(s) for s in config.get("inductive_signatures", [(0, 0), (0, 0, 0), (0, 1), (0, 2), (0, 1, 1)])]
    mg = config.get("multigen", {})
    n_cfg = config.get("neural", {})
    generations = int(mg.get("generations", len(sigs)))
    max_unary = int(mg.get("max_unary_per_type", 4))
    max_binary = int(mg.get("max_binary_per_type", 5))
    budget_per_gen = int(mg.get("max_proof_attempts_per_gen", 12))
    eps_start = float(mg.get("epsilon_start", 0.25))
    eps_end = float(mg.get("epsilon_end", 0.05))
    alpha_reward = float(mg.get("alpha_reward", 0.75))
    max_xabs = int(mg.get("max_cross_abstractions", 12))
    niche_quota = int(mg.get("niche_quota_per_gen", 0))
    xabs_interval = int(mg.get("xabs_interval", 0))

    run_dir.mkdir(parents=True, exist_ok=True)
    db_path = run_dir / "knowledge.db"
    rng = random.Random(seed)

    archive = MAPElitesArchive(max_per_niche=8)
    v02_eval = V02RewardEvaluator(weights=config.get("v02_reward_weights"), archive=archive)
    type_synth = InductiveTypeSynthesizer()
    op_synth = GenericRecursorOpSynthesizer()
    rel_synth = RelationSynthesizer()
    prover = UniversalProver()

    model: MathGenesisTransformer | None = None
    tokenizer: ASTTokenizer | None = None
    replay: ReplayBuffer | None = None
    if mode == "V02_neural":
        torch.manual_seed(seed)
        tokenizer = ASTTokenizer(max_vocab_size=int(n_cfg.get("vocab_size", 1024)))
        model = MathGenesisTransformer(
            TransformerConfig(
                vocab_size=tokenizer.max_vocab_size,
                n_layers=int(n_cfg.get("n_layers", 2)),
                d_model=int(n_cfg.get("d_model", 128)),
                n_heads=int(n_cfg.get("n_heads", 4)),
                d_ff=int(n_cfg.get("d_ff", 256)),
                max_seq_len=int(n_cfg.get("max_seq_len", 256)),
                pad_id=tokenizer.pad_id,
            )
        )
        replay = ReplayBuffer()

    all_goals: list[CandidateGoal] = []
    op_nondeg: dict[str, float] = {}
    proved_rid: dict[str, tuple[str, str]] = {}
    proved_assoc: dict[str, str] = {}
    trajectory: list[dict[str, Any]] = []
    total_attempts = 0
    total_hits = 0
    cross_abs: list[dict[str, Any]] = []
    seen_xabs_sigs: set[str] = set()
    next_xabs_idx = 1

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        db.create_run(f"{mode}_seed{seed}", "F1", classical_axioms=[], seed=seed, reward_weights=v02_eval.weights, lean_version="4.24.0")
        assert client.init("F1", classical_axioms=[]).get("ok")
        ensure_f1_eq_helpers(client, db)

        for gen in range(generations):
            frac = gen / max(1, generations - 1)
            epsilon = eps_start + (eps_end - eps_start) * frac

            # 1. Introduce a new inductive type for this generation (if available)
            if gen < len(sigs):
                new_specs = type_synth.synthesize_types(client, db, signatures=[sigs[gen]], max_types=1, step_offset=gen * 20)
                for sp in new_specs:
                    ops = op_synth.synthesize_ops_for_type(client, db, sp, max_unary=max_unary, max_binary=max_binary, step_offset=gen * 20)
                    closed = type_synth.generate_closed_terms(sp, max_depth=2, max_terms=4)
                    for op in ops:
                        op_nondeg[op.name] = compute_image_entropy_multiplier(client, const(op.name), closed, op.arity)
                    new_goals, _ = _build_candidate_goals_for_type(client, db, sp, ops, rel_synth, step=gen + 1)
                    all_goals.extend(new_goals)

            # 2. Select up to `budget_per_gen` unproved goals
            # Note: rel_refl / rel_trans can be re-tried if prerequisites now exist!
            eligible = [
                g for g in all_goals
                if g.proved_name is None and (not g.attempted or g.kind in ("rel_refl", "rel_trans"))
            ]
            scorer: Callable[[Term], float] | None = None
            if mode == "V02_neural" and model is not None and tokenizer is not None and gen > 0:
                scorer = make_neural_scorer(model, tokenizer, alpha_reward=alpha_reward)

            selected: list[CandidateGoal] = []
            pool = list(eligible)
            if mode == "V02_random" or scorer is None:
                rng.shuffle(pool)
                selected = pool[:budget_per_gen]
            else:
                scored = [(scorer(g.type_ast), idx, g) for idx, g in enumerate(pool)]
                scored.sort(key=lambda x: x[0], reverse=True)
                rem = [item[2] for item in scored]

                # Optional MAP-Elites niche protection quota (ensures relational & under-explored niches keep growing)
                if niche_quota > 0 and rem:
                    def _is_ready_relational(cand: CandidateGoal) -> bool:
                        if cand.kind == "rel_refl" and cand.op.name in proved_rid:
                            return True
                        if cand.kind == "rel_trans" and cand.op.name in proved_assoc:
                            return True
                        return False

                    quota_left = min(niche_quota, budget_per_gen)
                    # 1) Prioritize ready relational Horn-clause goals (prerequisites already proved)
                    i = 0
                    while i < len(rem) and quota_left > 0:
                        if _is_ready_relational(rem[i]):
                            selected.append(rem.pop(i))
                            quota_left -= 1
                        else:
                            i += 1
                    # 2) If relational niche is still underrepresented, nurture prerequisites (right_identity / associativity)
                    rel_count = archive.summary().get("relational_horn", {}).get("count", 0)
                    if quota_left > 0 and rel_count < 4:
                        i = 0
                        while i < len(rem) and quota_left > 0:
                            if rem[i].kind in ("right_identity", "associativity"):
                                selected.append(rem.pop(i))
                                quota_left -= 1
                            else:
                                i += 1

                while rem and len(selected) < budget_per_gen:
                    if rng.random() < epsilon:
                        pick = rng.randrange(len(rem))
                    else:
                        pick = 0
                    selected.append(rem.pop(pick))

            # 3. Attempt proofs & collect negatives
            gen_hits = 0
            failed_asts: list[Term] = []
            for g in selected:
                g.attempted = True
                total_attempts += 1
                res = _attempt_goal(prover, client, db, g, proved_rid, proved_assoc, step=gen + 1)
                if res is not None:
                    g.proved_name = res["name"]
                    gen_hits += 1
                    total_hits += 1
                    d_mult = op_nondeg.get(g.op.name, 1.0)
                    v02_eval.score_declaration(db, res["name"], step=gen + 1, nondeg_multiplier=d_mult, record=True)
                else:
                    failed_asts.append(g.type_ast)

            # 4. Run cross-type abstraction periodically (if xabs_interval > 0) and on final generation
            run_xabs_now = (gen == generations - 1) or (
                xabs_interval > 0 and gen >= 1 and (gen + 1) % xabs_interval == 0
            )
            new_xabs_count = 0
            if run_xabs_now and len(cross_abs) < max_xabs:
                new_xabs = discover_cross_type_abstractions(
                    client,
                    db,
                    max_abstractions=max_xabs - len(cross_abs),
                    step=gen + 1,
                    existing_sigs=seen_xabs_sigs,
                    start_idx=next_xabs_idx,
                )
                next_xabs_idx += len(new_xabs)
                new_xabs_count = len(new_xabs)
                for xa in new_xabs:
                    cross_abs.append(xa)
                    v02_eval.score_declaration(
                        db,
                        xa["name"],
                        step=gen + 1,
                        nondeg_multiplier=1.0,
                        num_instances=xa["num_instances"],
                        num_distinct_types=len(xa["distinct_types"]),
                        explicit_niche=xa["niche"],
                        record=True,
                    )

            # 5. Warm-start neural self-learning
            train_stats = None
            if mode == "V02_neural" and model is not None and tokenizer is not None and replay is not None:
                replay.add_positives_from_db(db)
                replay.add_negatives(failed_asts)
                if replay.summary()["num_positives"] >= 2:
                    train_stats = train_generation(
                        model,
                        tokenizer,
                        replay,
                        epochs=int(n_cfg.get("epochs_per_gen", 6)),
                        batch_size=int(n_cfg.get("batch_size", 8)),
                        lr=float(n_cfg.get("lr", 5e-4)),
                        rwr_temp=float(n_cfg.get("rwr_temp", 2.0)),
                        value_weight=float(n_cfg.get("value_weight", 0.6)),
                        seed=seed + gen * 31,
                    )

            trajectory.append(
                {
                    "generation": gen,
                    "eligible_pool": len(eligible),
                    "attempts": len(selected),
                    "hits": gen_hits,
                    "hit_rate": round(gen_hits / max(1, len(selected)), 4),
                    "cum_hits": total_hits,
                    "new_xabs": new_xabs_count,
                    "cum_xabs": len(cross_abs),
                    "active_niches": len(archive.summary()),
                    "train_stats": train_stats,
                }
            )

        export_resp = client.export_lean()
        assert export_resp.get("ok")
        exported_path = run_dir / "exported_theory.lean"
        exported_path.write_text(export_resp["source"], encoding="utf-8")

        cli_ok = None
        cli_out = ""
        if verify_cli:
            cli_ok, cli_out = verify_lean_file_cli(export_resp["source"], lean_backend_dir.resolve())

        # Total v0.2 reward across all scored declarations
        r_rows = db._conn.execute(
            "SELECT decl_id, MAX(R_total) AS best_r FROM reward_logs GROUP BY decl_id"
        ).fetchall()
        total_v02_reward = round(sum(float(row["best_r"]) for row in r_rows), 4)

    elapsed = round(time.perf_counter() - t0, 3)
    summary = {
        "mode": mode,
        "seed": seed,
        "generations": generations,
        "elapsed_sec": elapsed,
        "total_attempts": total_attempts,
        "total_hits": total_hits,
        "hit_rate": round(total_hits / max(1, total_attempts), 4),
        "total_v02_reward": total_v02_reward,
        "num_cross_abstractions": len(cross_abs),
        "cross_abstractions": cross_abs,
        "map_elites": archive.summary(),
        "cli_verified": cli_ok,
        "trajectory": trajectory,
        "db_path": str(db_path),
        "exported_lean_path": str(exported_path),
    }
    if cli_ok is False:
        summary["cli_error"] = cli_out
    (run_dir / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
    return summary


def run_v02_comparison(
    config: dict[str, Any],
    *,
    out_dir: Path,
    seed: int = 42,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    r_rand = run_v02_neural_experiment(
        config, mode="V02_random", run_dir=out_dir / f"V02_random_seed{seed}", seed_override=seed, verify_cli=verify_cli, lean_backend_dir=lean_backend_dir
    )
    r_neur = run_v02_neural_experiment(
        config, mode="V02_neural", run_dir=out_dir / f"V02_neural_seed{seed}", seed_override=seed, verify_cli=verify_cli, lean_backend_dir=lean_backend_dir
    )

    lines = [
        "# MathGenesis v0.2 Neural-Guided Open-Ended Discovery Report (`V02_random` vs `V02_neural`)",
        "",
        f"- **Foundation**: `F1` (ZERO pre-given data types, ZERO `Nat`, ZERO axioms)",
        f"- **Seed**: `{seed}` | **Generations**: `{config.get('multigen', {}).get('generations', 5)}` | **Proof Budget/Gen**: `{config.get('multigen', {}).get('max_proof_attempts_per_gen', 12)}`",
        "",
        "## Comparative Summary",
        "",
        "| Mode | Attempts | Proved Thms | Hit Rate | Cross-Type Abs | Active MAP-Elites Niches | Total $R_{\\text{v0.2}}$ | CLI Verify |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for r in (r_rand, r_neur):
        lines.append(
            f"| `{r['mode']}` | {r['total_attempts']} | {r['total_hits']} | {r['hit_rate']*100:.1f}% "
            f"| {r['num_cross_abstractions']} | {len(r['map_elites'])} | {r['total_v02_reward']:.3f} | {'PASS' if r['cli_verified'] else 'FAIL'} |"
        )

    lines.extend(["", "## Generation Trajectory (`V02_neural`)", "", "| Gen | Eligible Pool | Attempts | Hits | Hit Rate | Cum Hits | Cum XAbs | Niches | Train Loss |", "|---:|---:|---:|---:|---:|---:|---:|---:|---|"])
    for row in r_neur["trajectory"]:
        ts = row.get("train_stats")
        lstr = f"{ts['initial_loss']:.2f} -> {ts['final_loss']:.2f}" if isinstance(ts, dict) else "-"
        lines.append(
            f"| {row['generation']} | {row['eligible_pool']} | {row['attempts']} | {row['hits']} "
            f"| {row['hit_rate']*100:.1f}% | {row['cum_hits']} | {row.get('cum_xabs', 0)} | {row.get('active_niches', 0)} | {lstr} |"
        )

    lines.extend(["", "## Discovered Cross-Type Abstractions (`V02_neural`)", "", "| Structure | Niche | Distinct Types | Instances | $R_{\\text{v0.2}}$ | Law |", "|---|---|---:|---:|---:|---|"])
    for xa in r_neur["cross_abstractions"]:
        lines.append(
            f"| `{xa['name']}` | `{xa['niche']}` | {len(xa['distinct_types'])} | {xa['num_instances']} | {xa['R_v02']:.3f} | `{xa['formula']}` |"
        )

    lines.extend(["", "## MAP-Elites Archive Summary (`V02_neural`)", "", "| Niche | Elites | Top Score | Top Structure |", "|---|---:|---:|---|"])
    for niche, info in r_neur["map_elites"].items():
        lines.append(f"| `{niche}` | {info['count']} | {info['top_score']:.3f} | `{info['top_name']}` |")

    (out_dir / "v02_neural_report.md").write_text("\n".join(lines), encoding="utf-8")
    payload = {"seed": seed, "V02_random": r_rand, "V02_neural": r_neur}
    (out_dir / "v02_neural_report.json").write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Run v0.2 multi-gen neural-guided open-ended discovery.")
    parser.add_argument("--config", type=Path, default=REPO_ROOT / "experiments" / "configs" / "V02_neural_open.yaml")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--out-dir", type=Path, default=REPO_ROOT / "runs" / "v02_neural_v0.1")
    args = parser.parse_args()
    cfg = load_config(args.config)
    run_v02_comparison(cfg, out_dir=args.out_dir, seed=args.seed, verify_cli=True)
    print((args.out_dir / "v02_neural_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
