"""Phase 2 (v4.0-alpha) Experiment Runner: Autonomous Concept Invention via
Observational Congruence & Invariant Maps on zero-axiom Foundation-1.

Tests across ALL 6 standard Reality-C infinite inductive schemas:
  (0, 1), (0, 1, 1), (0, 1, 1, 1), (0, 2), (0, 1, 2), (0, 0, 1)

For each schema & synthesized binary op:
  1. Behavioral Partition Detection (left & right).
  2. Degeneracy / Compression Trigger (2 <= k < |S| and k/|S| <= 0.75).
  3. Minimal Invariant Map Synthesis (phi : T -> T via T.rec.{1}).
  4. Zero-Axiom Formalization & Proof in Lean 4.24.0 F1 (phi, Ker, Factorization,
     Observational Congruence, Idempotence & Image Reduction laws).
  5. Exogenous Utility Evaluation:
     - Held-out complex equations (size 6-12):
       Structural Induction Only vs Concrete Lemmas vs Invented Concept (Induction-Free)
       vs Concept + Fallback Induction.
     - Gross proof AST savings and Net Library MDL (honestly reported per concept).
  6. Falsification check (false_accepted == 0) + 100% Independent Lean CLI verification.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import prove_decl
from engine.concept_invention import (
    InventedConcept,
    detect_behavioral_partition,
    evaluate_concept_utility,
    formalize_and_prove_concept,
    generate_heldout_equations,
    prove_by_concept_rewriting,
)
from engine.infinite_inductive import (
    _build_eq_goal_ast,
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers


ALL_REALITY_C_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 1, 1),
    (0, 1, 1, 1),
    (0, 2),
    (0, 1, 2),
    (0, 0, 1),
]


def _render_markdown_report(summary: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("# MathGenesis v4.0-alpha: Autonomous Concept Invention Report\n")
    lines.append(f"- **Foundation**: `F1` (zero classical axioms, `any_axioms = {summary['any_axioms']}`)")
    lines.append(f"- **Independent Lean 4.24.0 CLI Verification**: `cli_verified = {summary['cli_verified']}`")
    lines.append(f"- **Falsification Check**: `false_tested = {summary['false_tested']}`, `false_accepted = {summary['false_accepted']}`")
    lines.append(f"- **Elapsed Time**: `{summary['elapsed_sec']:.2f}s`")
    lines.append(f"- **Schemas Tested**: `{len(summary['schemas'])}` (`{summary['schemas']}`)")
    lines.append(f"- **Binary Ops Synthesized**: `{summary['total_binary_ops']}`")
    lines.append(f"- **Behavioral Collapses Triggered**: `{summary['total_triggered_partitions']}`")
    lines.append(f"- **Concepts Formalized (`phi` + `Ker`)**: `{summary['total_concepts_formalized']}`")
    lines.append(f"- **Concepts with Proved Factorization + Congruence**: `{summary['total_concepts_with_congruence']}`")
    lines.append(f"- **Total Concept Theorems Proved in F1**: `{summary['total_concept_theorems']}`\n")

    agg = summary["aggregate_heldout"]
    lines.append("## Aggregate Held-Out Solve Rate & MDL Compression\n")
    lines.append("| Metric | Value |")
    lines.append("|---|---|")
    lines.append(f"| Total Held-Out Complex Equations (size 6-12) | {agg['heldout_total']} |")
    lines.append(f"| Structural Induction Only | {agg['solve_ind_only']} / {agg['heldout_total']} ({agg['solve_rate_ind_only']*100:.1f}%) |")
    lines.append(f"| Concrete Lemmas + Induction | {agg['solve_concrete_lemmas']} / {agg['heldout_total']} ({agg['solve_rate_concrete_lemmas']*100:.1f}%) |")
    lines.append(f"| **Invented Concept `phi` (Induction-Free Rewriting)** | **{agg['solve_concept_only']} / {agg['heldout_total']} ({agg['solve_rate_concept_only']*100:.1f}%)** |")
    lines.append(f"| **Invented Concept `phi` + Fallback Induction** | **{agg['solve_concept_plus_ind']} / {agg['heldout_total']} ({agg['solve_rate_concept_plus_ind']*100:.1f}%)** |")
    lines.append(f"| Shared Equations (IndOnly ∩ ConceptOnly) | {agg['shared_vs_ind_equations']} |")
    lines.append(f"| Gross Proof AST (IndOnly on Shared) | {agg['gross_proof_ast_ind_shared']} |")
    lines.append(f"| Gross Proof AST (ConceptOnly on Shared Ind) | {agg['gross_proof_ast_concept_shared_ind']} |")
    lines.append(f"| **Gross Proof Savings vs IndOnly** | **{agg['gross_savings_vs_ind_only_ast']} AST nodes** |")
    lines.append(f"| Shared Compressed Equations (ConcreteLemmas ∩ ConceptOnly) | {agg['shared_compressed_equations']} |")
    lines.append(f"| Baseline Total Library AST (incl. concrete lemmas overhead) | {agg['baseline_lib_with_lemmas_ast']} |")
    lines.append(f"| Concept Library Total AST (incl. concept overhead) | {agg['concept_library_total_ast']} |")
    lines.append(f"| Net MDL Delta (BaselineLib - ConceptLib) | {agg['net_mdl_delta_ast']} |")
    lines.append(f"| Concepts with Positive Net MDL Compression | {agg['concepts_positive_net_mdl']} / {agg['concepts_evaluated']} |\n")

    lines.append("## Per-Schema Summary\n")
    lines.append("| Schema | Binary Ops | Triggered | Concepts Formalized | With Congruence | Concept Theorems |")
    lines.append("|---|---|---|---|---|---|")
    for sc in summary["per_schema"]:
        lines.append(
            f"| `{tuple(sc['arity_sig'])}` | {sc['num_binary_ops']} | {sc['num_triggered']} | "
            f"{sc['num_concepts_formalized']} | {sc['num_concepts_with_congruence']} | {sc['num_concept_theorems']} |"
        )
    lines.append("")

    lines.append("## Per-Concept Results (Held-Out Solve Rate & Honest MDL)\n")
    lines.append(
        "| ID | Schema | Op | Part | Laws | HeldOut | IndOnly | Lemmas | ConceptOnly | Concept+Ind | SaveVsInd | Overhead | NetMDL |"
    )
    lines.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for ev in summary["concept_evaluations"]:
        laws_str = ",".join(sorted(ev["proved_laws"].keys()))
        lines.append(
            f"| {ev['concept_id']} | `{tuple(ev['arity_sig'])}` | `{ev['op_name']}` | "
            f"{ev['partition_classes']}/{ev['partition_samples']} | `{laws_str}` | {ev['heldout_total']} | "
            f"{ev['solve_ind_only']} | {ev['solve_concrete_lemmas']} | {ev['solve_concept_only']} | "
            f"{ev['solve_concept_plus_ind']} | {ev['gross_savings_vs_ind_only_ast']} | "
            f"{ev['concept_overhead_ast']} | {ev['net_mdl_delta_ast']} |"
        )
    lines.append("")

    # Spotlight on (0, 1, 1) case study
    cs = summary.get("case_study_011")
    if cs is not None:
        lines.append("## Case Study Spotlight: `(0, 1, 1)` Constructor-Counting Normalizer (`N_2`)\n")
        lines.append(f"- **Operation**: `{cs['op_name']}` with branches `{cs['op_branches']}`")
        lines.append(f"- **Behavioral Partition (left)**: `{cs['partition_classes']}/{cs['partition_samples']}` classes (ratio `{cs['partition_ratio']}`)")
        lines.append(f"- **Autonomously Synthesized Concept**: `{cs['phi_name']}` with branches `{cs['phi_branches']}`")
        lines.append(f"- **Kernel Equivalence Relation**: `{cs['ker_name']}` (`Eq T (phi x1) (phi x2)`, zero `Quotient` axiom)")
        lines.append(f"- **Proved Laws**: `{list(cs['proved_laws'].keys())}`")
        lines.append(
            f"- **Held-Out Solve Rate**: IndOnly `{cs['solve_ind_only']}/{cs['heldout_total']}` "
            f"vs ConcreteLemmas `{cs['solve_concrete_lemmas']}/{cs['heldout_total']}` "
            f"vs **ConceptOnly (induction-free) `{cs['solve_concept_only']}/{cs['heldout_total']}`**"
        )
        lines.append(
            f"- **MDL**: Gross Proof Savings vs IndOnly = `{cs['gross_savings_vs_ind_only_ast']}` AST nodes "
            f"(`{cs['gross_proof_ast_ind_shared']}` -> `{cs['gross_proof_ast_concept_shared_ind']}` on `{cs['shared_vs_ind_equations']}` shared equations), "
            f"Concept Overhead = `{cs['concept_overhead_ast']}` AST nodes, "
            f"Baseline Lemmas Overhead = `{cs['baseline_lemmas_overhead_ast']}` AST nodes, "
            f"Net MDL Delta (BaselineLib - ConceptLib) = `{cs['net_mdl_delta_ast']}` AST nodes.\n"
        )

    return "\n".join(lines) + "\n"


def run_v40_concept_invention(
    *,
    schemas: list[tuple[int, ...]] | None = None,
    max_binary_per_schema: int = 8,
    max_heldout_per_concept: int = 20,
    out_dir: Path | None = None,
    verify_cli: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    target_schemas = schemas if schemas is not None else ALL_REALITY_C_SCHEMAS
    out_path = out_dir if out_dir is not None else (ROOT / "runs" / "v40_concept_invention")
    out_path.mkdir(parents=True, exist_ok=True)
    db_path = out_path / "v40_concept_invention.db"
    if db_path.exists():
        db_path.unlink()

    per_schema_reports: list[dict[str, Any]] = []
    concept_evaluations: list[dict[str, Any]] = []
    invented_concepts: list[InventedConcept] = []
    case_study_011: dict[str, Any] | None = None

    total_binary_ops = 0
    total_triggered = 0
    total_formalized = 0
    total_with_congruence = 0
    total_concept_theorems = 0
    false_tested = 0
    false_accepted = 0

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        init_res = client.init("F1", classical_axioms=[])
        assert init_res.get("ok"), init_res
        db.create_run(
            "v40_concept_invention",
            "F1",
            classical_axioms=[],
            seed=42,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)

        next_op_id = 1
        next_thm_id = 1
        next_concept_id = 1
        next_eval_thm_id = 1

        for s_idx, sig in enumerate(target_schemas, 1):
            schema = declare_infinite_schema(client, db, name=f"MG.Type.{s_idx:04d}", arity_sig=sig)
            ops = synthesize_grammar_ops(
                client,
                db,
                schema,
                max_unary=2,
                max_binary=max_binary_per_schema,
                start_op_id=next_op_id,
            )
            next_op_id += len(ops) + 1
            bops = [o for o in ops if o.arity == 2]
            total_binary_ops += len(bops)

            # Baseline concrete lemma discovery for Condition B
            baseline_proved, _ = discover_infinite_theorems(
                client,
                db,
                schema,
                bops,
                max_rounds=2,
                start_thm_id=next_thm_id,
                allow_induction=True,
                allow_lemma_reuse=True,
                allow_auto_lemmas=True,
                max_auto_lemmas=8,
            )
            next_thm_id += len(baseline_proved) + 1
            baseline_keys = {(eq.num_vars, eq.lhs_sym, eq.rhs_sym) for eq in baseline_proved}

            sc_triggered = 0
            sc_formalized = 0
            sc_with_cong = 0
            sc_concept_thms = 0
            sc_ops_info: list[dict[str, Any]] = []

            for op in bops:
                part_l = detect_behavioral_partition(schema, op, side="left", max_depth=3, max_samples=12)
                part_r = detect_behavioral_partition(schema, op, side="right", max_depth=3, max_samples=12)

                op_entry: dict[str, Any] = {
                    "op_name": op.name,
                    "branches": [str(b) for b in op.branch_templates],
                    "left_classes": f"{part_l.num_classes}/{part_l.sample_size}",
                    "left_ratio": round(part_l.compression_ratio, 4),
                    "left_triggered": part_l.triggered,
                    "right_classes": f"{part_r.num_classes}/{part_r.sample_size}",
                    "right_ratio": round(part_r.compression_ratio, 4),
                    "right_triggered": part_r.triggered,
                }

                for part in (part_l, part_r):
                    if not part.triggered:
                        continue
                    sc_triggered += 1
                    total_triggered += 1

                    concept = formalize_and_prove_concept(
                        client, db, schema, op, part, concept_id=next_concept_id
                    )
                    if concept is None:
                        continue

                    next_concept_id += 1
                    sc_formalized += 1
                    total_formalized += 1
                    sc_concept_thms += len(concept.laws)
                    total_concept_theorems += len(concept.laws)
                    invented_concepts.append(concept)

                    has_cong = ("cong_left" in concept.laws) or ("cong_right" in concept.laws)
                    if has_cong:
                        sc_with_cong += 1
                        total_with_congruence += 1

                        # Generate held-out complex equations and evaluate utility + MDL
                        heldout = generate_heldout_equations(
                            schema,
                            op,
                            exclude_keys=baseline_keys,
                            min_total_size=6,
                            max_total_size=12,
                            max_term_size=7,
                            max_equations=max_heldout_per_concept,
                        )
                        ev = evaluate_concept_utility(
                            client,
                            db,
                            concept,
                            baseline_proved,
                            heldout,
                            start_eval_thm_id=next_eval_thm_id,
                        )
                        next_eval_thm_id = ev["next_eval_thm_id"]
                        concept_evaluations.append(ev)

                        # Check if this is the (0, 1, 1) N_2 case study op
                        if sig == (0, 1, 1) and op.branch_templates == (
                            ("var", "y"),
                            ("var", "ih0"),
                            ("ctor", 1, (("var", "ih0"),)),
                        ):
                            case_study_011 = ev

                        # Falsification test: f(v0, v1) = f(v1, v0) or f(v0, v1) = v0
                        v0, v1 = ("var", "v0"), ("var", "v1")
                        for f_lhs, f_rhs in [
                            (("op", op.name, (v0, v1)), ("op", op.name, (v1, v0))),
                            (("op", op.name, (v0, v1)), v0),
                        ]:
                            false_tested += 1
                            f_pf, _ = prove_by_concept_rewriting(concept, 2, f_lhs, f_rhs)
                            if f_pf is not None:
                                f_goal = _build_eq_goal_ast(schema, 2, f_lhs, f_rhs)
                                f_res = client.check_decl(
                                    prove_decl(f"MG.FalseCheck.{false_tested:04d}", f_goal, f_pf),
                                    commit=False,
                                )
                                if f_res.get("ok"):
                                    false_accepted += 1

                sc_ops_info.append(op_entry)

            per_schema_reports.append(
                {
                    "schema": schema.name,
                    "arity_sig": list(sig),
                    "num_binary_ops": len(bops),
                    "num_baseline_proved": len(baseline_proved),
                    "num_triggered": sc_triggered,
                    "num_concepts_formalized": sc_formalized,
                    "num_concepts_with_congruence": sc_with_cong,
                    "num_concept_theorems": sc_concept_thms,
                    "ops": sc_ops_info,
                }
            )

        # Check DB for any axiom usage
        decls = db.list_declarations()
        any_axioms = any(bool(d.get("used_axioms")) for d in decls)
        total_decls_in_db = len(decls)

        # Export Lean source & run independent CLI verification
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_source = exp["source"]
        (out_path / "exported.lean").write_text(lean_source, encoding="utf-8")
        cli_ok = False
        cli_output = ""
        if verify_cli:
            cli_ok, cli_output = verify_lean_file_cli(lean_source, timeout=120.0)

    # Aggregate held-out & MDL metrics
    tot_h = sum(ev["heldout_total"] for ev in concept_evaluations)
    tot_ind = sum(ev["solve_ind_only"] for ev in concept_evaluations)
    tot_lem = sum(ev["solve_concrete_lemmas"] for ev in concept_evaluations)
    tot_con = sum(ev["solve_concept_only"] for ev in concept_evaluations)
    tot_cplus = sum(ev["solve_concept_plus_ind"] for ev in concept_evaluations)
    tot_shared_ind = sum(ev["shared_vs_ind_equations"] for ev in concept_evaluations)
    tot_ind_sh = sum(ev["gross_proof_ast_ind_shared"] for ev in concept_evaluations)
    tot_con_sh_ind = sum(ev["gross_proof_ast_concept_shared_ind"] for ev in concept_evaluations)
    tot_shared = sum(ev["shared_compressed_equations"] for ev in concept_evaluations)
    tot_gb = sum(ev["gross_proof_ast_baseline_shared"] for ev in concept_evaluations)
    tot_gc = sum(ev["gross_proof_ast_concept_shared"] for ev in concept_evaluations)
    tot_base_lib = sum(ev["baseline_total_ast"] for ev in concept_evaluations)
    tot_base_lib_with_lem = sum(ev["baseline_lib_with_lemmas_ast"] for ev in concept_evaluations)
    tot_con_lib = sum(ev["concept_library_total_ast"] for ev in concept_evaluations)
    pos_net_mdl = sum(1 for ev in concept_evaluations if ev["net_mdl_delta_ast"] > 0)

    aggregate_heldout = {
        "concepts_evaluated": len(concept_evaluations),
        "heldout_total": tot_h,
        "solve_ind_only": tot_ind,
        "solve_concrete_lemmas": tot_lem,
        "solve_concept_only": tot_con,
        "solve_concept_plus_ind": tot_cplus,
        "solve_rate_ind_only": round(tot_ind / tot_h, 4) if tot_h else 0.0,
        "solve_rate_concrete_lemmas": round(tot_lem / tot_h, 4) if tot_h else 0.0,
        "solve_rate_concept_only": round(tot_con / tot_h, 4) if tot_h else 0.0,
        "solve_rate_concept_plus_ind": round(tot_cplus / tot_h, 4) if tot_h else 0.0,
        "shared_vs_ind_equations": tot_shared_ind,
        "gross_proof_ast_ind_shared": tot_ind_sh,
        "gross_proof_ast_concept_shared_ind": tot_con_sh_ind,
        "gross_savings_vs_ind_only_ast": tot_ind_sh - tot_con_sh_ind,
        "shared_compressed_equations": tot_shared,
        "gross_proof_ast_baseline_shared": tot_gb,
        "gross_proof_ast_concept_shared": tot_gc,
        "gross_proof_savings_ast": tot_gb - tot_gc,
        "baseline_total_ast": tot_base_lib,
        "baseline_lib_with_lemmas_ast": tot_base_lib_with_lem,
        "concept_library_total_ast": tot_con_lib,
        "net_mdl_delta_ast": tot_base_lib_with_lem - tot_con_lib,
        "concepts_positive_net_mdl": pos_net_mdl,
    }

    elapsed = time.perf_counter() - t0
    summary: dict[str, Any] = {
        "version": "v4.0-alpha",
        "foundation": "F1",
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_output": cli_output,
        "total_decls_in_db": total_decls_in_db,
        "false_tested": false_tested,
        "false_accepted": false_accepted,
        "elapsed_sec": round(elapsed, 2),
        "schemas": [list(s) for s in target_schemas],
        "total_binary_ops": total_binary_ops,
        "total_triggered_partitions": total_triggered,
        "total_concepts_formalized": total_formalized,
        "total_concepts_with_congruence": total_with_congruence,
        "total_concept_theorems": total_concept_theorems,
        "aggregate_heldout": aggregate_heldout,
        "case_study_011": case_study_011,
        "per_schema": per_schema_reports,
        "concept_evaluations": concept_evaluations,
    }

    (out_path / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (out_path / "report.md").write_text(_render_markdown_report(summary), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run MathGenesis v4.0-alpha Concept Invention")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "v40_concept_invention")
    parser.add_argument("--max-binary", type=int, default=8)
    parser.add_argument("--max-heldout", type=int, default=20)
    parser.add_argument("--no-cli", action="store_true")
    args = parser.parse_args()

    summary = run_v40_concept_invention(
        max_binary_per_schema=args.max_binary,
        max_heldout_per_concept=args.max_heldout,
        out_dir=args.out_dir,
        verify_cli=not args.no_cli,
    )
    print(json.dumps({
        "any_axioms": summary["any_axioms"],
        "cli_verified": summary["cli_verified"],
        "false_tested": summary["false_tested"],
        "false_accepted": summary["false_accepted"],
        "elapsed_sec": summary["elapsed_sec"],
        "total_binary_ops": summary["total_binary_ops"],
        "total_triggered_partitions": summary["total_triggered_partitions"],
        "total_concepts_formalized": summary["total_concepts_formalized"],
        "total_concepts_with_congruence": summary["total_concepts_with_congruence"],
        "total_concept_theorems": summary["total_concept_theorems"],
        "aggregate_heldout": summary["aggregate_heldout"],
    }, indent=2))


if __name__ == "__main__":
    main()
