"""MathGenesis v4.1 Experiment (Fix 3):
True Template-Free General `Prop` Relation Grammar (§2.1) &
Lean-Verified Explicit Non-Symmetry Counterexample Proofs (§8).

Runs across 6 infinite inductive schemas:
  (0,1), (0,1,1), (0,1,1,1), (0,2), (0,1,2), (0,0,1)

For every schema:
  1. Synthesizes recursive unary/binary operations from grammar (`T.rec.{1}`).
  2. Discovers equational theorems by generic structural induction (`T.rec.{0}`).
  3. Runs the template-free bottom-up `PropFormula` enumerator (`Eq`, `Exists`, `forall`, `Not`, `And`,
     ZERO hardcoded `R_ex`/`R_exL`/`R_cong`/`R_ker` templates).
  4. Proves reflexivity, symmetry, transitivity, antisymmetry via generic proof dispatch.
  5. Constructs and Lean-verifies explicit zero-axiom F1 `MG.Rel.NotSymm_*` counterexample proofs
     for non-symmetric relations (fixing §8: never calling a reflexive relation a "strict preorder"
     and never inferring non-symmetry from proof failure).
  6. Exports the complete session to `.lean` and independently re-verifies 100% via `lean` CLI
     with `used_axioms == []` and `false_accepted == 0`.
"""

from __future__ import annotations

import json
import time
from collections import Counter
from pathlib import Path
from typing import Any

from engine.ast_types import const, prove_decl
from engine.infinite_inductive import (
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.prop_relations import (
    FALSE_NAME,
    discover_general_prop_relations,
)
from engine.relation_engine import ensure_f1_eq_helpers

SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 1, 1),
    (0, 1, 1, 1),
    (0, 2),
    (0, 1, 2),
    (0, 0, 1),
]

LEGACY_TEMPLATE_PATTERNS = ("R_ex", "R_exL", "R_cong", "R_ker")


def _classify_template_vs_nontemplate(formula: str) -> str:
    """Tag whether an organically discovered formula matches a classic v4.0 pattern or is novel."""
    # Classic v4.0 shapes (purely for post-hoc analytical reporting; NEVER used during search):
    #   Exists T (fun z => y = (op x z))  /  Exists T (fun z => (op x z) = y)
    #   Exists T (fun z => y = (op z x))  /  Exists T (fun z => (op z x) = y)
    #   forall z : T, (op x z) = (op y z)
    #   (op x) = (op y)
    if formula.startswith("fun x y => Not (") or formula.startswith("fun x y => And ("):
        return "novel_boolean_compound"
    if formula.startswith("fun x y => forall "):
        if " x z) = (" in formula and " y z)" in formula:
            return "classic_congruence_emerged"
        return "novel_universal"
    if formula.startswith("fun x y => Exists "):
        if " y = (" in formula and " x z)" in formula:
            return "classic_right_factor_emerged"
        if " y = (" in formula and " z x)" in formula:
            return "classic_left_factor_emerged"
        if " x = (" in formula and (" y z)" in formula or " z y)" in formula):
            return "novel_dual_factor"
        return "novel_existential"
    # Unquantified Eq
    body = formula.removeprefix("fun x y => ")
    parts = body.split(" = ")
    if len(parts) == 2:
        lhs, rhs = parts[0].strip(), parts[1].strip()
        if lhs.startswith("(MG.Op.") and rhs.startswith("(MG.Op.") and lhs.endswith(" x)") and rhs.endswith(" y)"):
            op_l = lhs.split()[0]
            op_r = rhs.split()[0]
            if op_l == op_r and lhs.count("(") == 1 and rhs.count("(") == 1:
                return "classic_unary_kernel_emerged"
    return "novel_equational"


def run_v41_general_prop(
    out_dir: Path = Path("runs/v41_general_prop"),
    *,
    max_term_size: int = 4,
    max_relations_per_schema: int = 36,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "v41_general_prop.db"
    if db_path.exists():
        db_path.unlink()

    t0 = time.time()
    schema_reports: list[dict[str, Any]] = []
    class_totals: Counter[str] = Counter()
    head_totals: Counter[str] = Counter()
    origin_tag_totals: Counter[str] = Counter()

    total_candidates_enumerated = 0
    total_trivial_discarded = 0
    total_obs_dups_discarded = 0
    total_non_trivial_survivors = 0
    total_analyzed_relations = 0
    total_not_symm_proved = 0
    total_refl_proved = 0
    total_symm_proved = 0
    total_trans_proved = 0
    total_antisymm_proved = 0

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        init_res = client.init("F1", classical_axioms=[])
        assert init_res.get("ok"), f"Kernel init failed: {init_res}"
        db.create_run(
            "v41_general_prop",
            "F1",
            classical_axioms=[],
            seed=0,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)

        # Soundness negative control: verify kernel rejects False
        false_accepted = 0
        neg_res = client.check_decl(
            prove_decl("MG.NegControl.False", const(FALSE_NAME), const(FALSE_NAME)),
            commit=False,
        )
        if neg_res.get("ok"):
            false_accepted += 1

        for s_idx, arity_sig in enumerate(SCHEMAS, start=1):
            t_s = time.time()
            schema = declare_infinite_schema(
                client, db, name=f"MG.Type.{s_idx:04d}", arity_sig=arity_sig
            )
            ops = synthesize_grammar_ops(
                client, db, schema, max_unary=2, max_binary=2, start_op_id=s_idx * 10
            )
            thms, _ = discover_infinite_theorems(
                client, db, schema, ops, max_rounds=2, start_thm_id=s_idx * 100
            )
            rels, enum_stats = discover_general_prop_relations(
                client,
                db,
                schema,
                ops,
                thms,
                max_term_size=max_term_size,
                include_not=True,
                include_and=True,
                max_relations=max_relations_per_schema,
            )

            total_candidates_enumerated += enum_stats["total_candidates_enumerated"]
            total_trivial_discarded += enum_stats["trivial_discarded"]
            total_obs_dups_discarded += enum_stats["observational_duplicates_discarded"]
            total_non_trivial_survivors += enum_stats["non_trivial_survivors"]
            total_analyzed_relations += len(rels)

            s_classes: Counter[str] = Counter()
            rel_dicts: list[dict[str, Any]] = []
            for r in rels:
                s_classes[r.classification] += 1
                class_totals[r.classification] += 1
                head_totals[r.kind] += 1
                tag = _classify_template_vs_nontemplate(r.formula)
                origin_tag_totals[tag] += 1
                if r.refl_thm:
                    total_refl_proved += 1
                if r.symm_thm:
                    total_symm_proved += 1
                if r.trans_thm:
                    total_trans_proved += 1
                if r.antisymm_thm:
                    total_antisymm_proved += 1
                if r.not_symm_thm:
                    total_not_symm_proved += 1
                rd = r.to_dict()
                rd["organic_category"] = tag
                rel_dicts.append(rd)

            schema_reports.append(
                {
                    "schema_name": schema.name,
                    "arity_sig": list(arity_sig),
                    "num_ops": len(ops),
                    "num_eq_theorems": len(thms),
                    "enum_stats": enum_stats,
                    "num_analyzed_relations": len(rels),
                    "classifications": dict(s_classes),
                    "elapsed_sec": round(time.time() - t_s, 2),
                    "relations": rel_dicts,
                }
            )

        all_decls = db.list_declarations()
        axioms_used = sorted({ax for d in all_decls for ax in d.get("used_axioms", [])})
        exp = client.export_lean()
        assert exp.get("ok"), f"Export failed: {exp}"
        lean_src = exp["source"]
        lean_path = out_dir / "v41_general_prop.lean"
        lean_path.write_text(lean_src, encoding="utf-8")
        cli_ok, cli_out = verify_lean_file_cli(lean_src, DEFAULT_LEAN_BACKEND_DIR.resolve())

    elapsed = round(time.time() - t0, 2)
    novel_count = sum(v for k, v in origin_tag_totals.items() if k.startswith("novel_"))
    classic_emerged_count = sum(v for k, v in origin_tag_totals.items() if k.startswith("classic_"))

    summary: dict[str, Any] = {
        "experiment": "v41_general_prop",
        "foundation": "F1",
        "schemas": [list(s) for s in SCHEMAS],
        "elapsed_sec": elapsed,
        "total_candidates_enumerated": total_candidates_enumerated,
        "total_trivial_discarded": total_trivial_discarded,
        "total_obs_dups_discarded": total_obs_dups_discarded,
        "total_non_trivial_survivors": total_non_trivial_survivors,
        "total_analyzed_relations": total_analyzed_relations,
        "classifications": dict(class_totals),
        "analyzed_by_head": dict(head_totals),
        "organic_categories": dict(origin_tag_totals),
        "classic_patterns_organically_emerged": classic_emerged_count,
        "novel_non_template_relations": novel_count,
        "proved_property_theorems": {
            "reflexivity": total_refl_proved,
            "symmetry": total_symm_proved,
            "transitivity": total_trans_proved,
            "antisymmetry": total_antisymm_proved,
            "explicit_not_symm_refutations": total_not_symm_proved,
        },
        "total_db_declarations": len(all_decls),
        "used_axioms": axioms_used,
        "false_accepted": false_accepted,
        "lean_cli_verified": cli_ok,
        "lean_cli_output": cli_out if not cli_ok else "OK (exit 0)",
        "lean_file": str(lean_path),
        "schema_reports": schema_reports,
    }

    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Write concise markdown report
    lines = [
        "# MathGenesis v4.1 — Template-Free General `Prop` Relation Grammar & Explicit `NotSymm` Refutations",
        "",
        f"- **Schemas**: `{[list(s) for s in SCHEMAS]}` (6 infinite inductive types)",
        f"- **Total candidate `Prop` formulas enumerated**: `{total_candidates_enumerated}`",
        f"- **Trivial discarded (True / False / Eq)**: `{total_trivial_discarded}`",
        f"- **Observational duplicates discarded**: `{total_obs_dups_discarded}`",
        f"- **Non-trivial observationally distinct survivors**: `{total_non_trivial_survivors}`",
        f"- **Relations Lean-defined & analyzed**: `{total_analyzed_relations}` (`{classic_emerged_count}` classic patterns emerged organically + `{novel_count}` novel non-template relations)",
        f"- **Independent Lean 4.24.0 CLI verification**: `{'PASS' if cli_ok else 'FAIL'}` (`used_axioms = {axioms_used}`, `false_accepted = {false_accepted}`, `{len(all_decls)}` declarations)",
        f"- **Elapsed**: `{elapsed}s`",
        "",
        "## Classification Breakdown (Strict §8 Taxonomy)",
        "",
        "| Classification | Count |",
        "|---|---|",
    ]
    for cls in (
        "equivalence",
        "partial_order",
        "non_symmetric_preorder",
        "preorder_symm_undetermined",
        "symmetric_non_transitive",
        "reflexive",
        "transitive",
        "other",
    ):
        lines.append(f"| `{cls}` | {class_totals.get(cls, 0)} |")

    lines += [
        "",
        "## Proved Property Theorems & Explicit `NotSymm` Refutations",
        "",
        f"- Reflexivity (`∀ x, R x x`): **{total_refl_proved}**",
        f"- Symmetry (`∀ x y, R x y → R y x`): **{total_symm_proved}**",
        f"- Transitivity (`∀ x y z, R x y → R y z → R x z`): **{total_trans_proved}**",
        f"- Antisymmetry (`∀ x y, R x y → R y x → x = y`): **{total_antisymm_proved}**",
        f"- Explicit Lean `F1` Non-Symmetry Refutations (`∃ a b, R a b ∧ ¬ R b a`): **{total_not_symm_proved}**",
        "",
        "## Per-Schema Highlights",
        "",
    ]
    for sr in schema_reports:
        lines.append(
            f"### Schema `{sr['arity_sig']}` (`{sr['schema_name']}`) — "
            f"{sr['enum_stats']['total_candidates_enumerated']} enumerated → "
            f"{sr['enum_stats']['non_trivial_survivors']} non-trivial survivors"
        )
        lines.append(f"- Classifications: `{sr['classifications']}`")
        highlights = [
            r for r in sr["relations"]
            if r["classification"] in ("equivalence", "partial_order", "non_symmetric_preorder", "symmetric_non_transitive", "transitive")
        ][:10]
        for r in highlights:
            ns = f", `NotSymm`: `{r['not_symm_thm']}` witness `{r['not_symm_witness']}`" if r["not_symm_thm"] else ""
            lines.append(f"  - `[{r['classification']}]` ({r['organic_category']}) `{r['formula']}`{ns}")
        lines.append("")

    (out_dir / "report.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_v41_general_prop()
    print(json.dumps({k: v for k, v in res.items() if k != "schema_reports"}, indent=2))
