"""Reality-C Experiment Runner: Strict Infinite Inductive Discovery & Cross-Structure Abstraction.

Runs on Foundation-1 (ZERO Nat, ZERO axioms, ZERO law templates):
  1. Declares heterogeneous infinite inductive schemas purely by arity signatures:
       - (0, 1)    [chain / Peano-like]
       - (0, 2)    [binary tree]
       - (0, 1, 1) [2-symbol string]
  2. Synthesizes unary and binary recursive operations from typed recursor grammar.
  3. Proposes candidate equations by small-sample testing and proves infinite universal
     theorems via generic structural induction (T.rec.{0}) + congruence + lemma rewriting.
  4. Bundles recurring AST law patterns across distinct infinite types via
     TheoryBundler(structural_only=True) and derives abstract internal theorems + transfers.
  5. Independently verifies the exported Lean file via the Lean CLI.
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

from engine.abstract_prover import AbstractTheoryProver
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    declare_infinite_schema,
    discover_infinite_theorems,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.theory_bundler import TheoryBundler


DEFAULT_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 2),
    (0, 1, 1),
]


def run_reality_c_infinite(
    *,
    schemas_sigs: list[tuple[int, ...]] | None = None,
    max_unary_per_type: int = 4,
    max_binary_per_type: int = 4,
    max_bundles: int = 4,
    max_internal_theorems: int = 4,
    out_dir: Path = ROOT / "runs" / "reality_c_infinite_v1",
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    sigs = list(DEFAULT_SCHEMAS if schemas_sigs is None else schemas_sigs)
    t0 = time.perf_counter()

    schemas: list[InfiniteSchema] = []
    all_ops: list[RecursiveOp] = []
    all_theorems: list[ProvedEquation] = []
    per_schema_stats: list[dict[str, Any]] = []
    theory_reports: list[dict[str, Any]] = []

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("reality_c_infinite", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)
        db._conn.execute("UPDATE declarations SET origin = 'foundation' WHERE name LIKE 'MG.H.%' OR name LIKE 'MG.Helper.%'")
        db._conn.commit()

        next_op_id = 1
        next_thm_id = 1
        for idx, sig in enumerate(sigs, start=1):
            t_name = f"MG.Type.{idx:04d}"
            schema = declare_infinite_schema(client, db, name=t_name, arity_sig=sig)
            schemas.append(schema)

            ops = synthesize_grammar_ops(
                client,
                db,
                schema,
                max_unary=max_unary_per_type,
                max_binary=max_binary_per_type,
                start_op_id=next_op_id,
            )
            next_op_id += len(ops)
            all_ops.extend(ops)

            thms, num_props = discover_infinite_theorems(
                client,
                db,
                schema,
                ops,
                max_rounds=2,
                start_thm_id=next_thm_id,
            )
            next_thm_id += len(thms)
            all_theorems.extend(thms)

            per_schema_stats.append({
                "type_name": t_name,
                "arity_sig": list(sig),
                "num_ops": len(ops),
                "num_proposals": num_props,
                "num_proved_theorems": len(thms),
                "methods": {
                    m: sum(1 for t in thms if t.method == m)
                    for m in sorted({t.method for t in thms})
                },
            })

        # Cross-structure abstraction across distinct infinite types
        bundler = TheoryBundler(structural_only=True, drop_unused_var_laws=True)
        bundles = bundler.discover_bundles(client, db, max_bundles=max_bundles)
        prover = AbstractTheoryProver()
        for theory in bundles:
            theory_reports.append(
                prover.explore_theory(client, db, theory, max_theorems=max_internal_theorems)
            )

        all_decls = db.list_declarations()
        any_axioms = any(d["used_axioms"] for d in all_decls)
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_src = exp["source"]
        (out_dir / "exported.lean").write_text(lean_src, encoding="utf-8")

    cli_ok, cli_out = verify_lean_file_cli(lean_src, lean_backend_dir.resolve()) if verify_cli else (None, "not_run")
    elapsed = round(time.perf_counter() - t0, 3)

    summary = {
        "foundation": "F1",
        "elapsed_sec": elapsed,
        "num_infinite_types": len(schemas),
        "num_recursive_ops": len(all_ops),
        "num_infinite_theorems": len(all_theorems),
        "num_cross_type_bundles": len(theory_reports),
        "num_abstract_theorems": sum(len(r["abstract_theorems"]) for r in theory_reports),
        "num_transferred_theorems": sum(len(r["transferred_theorems"]) for r in theory_reports),
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
        "per_schema": per_schema_stats,
        "theories": [
            {
                "theory_name": r["theory_name"],
                "num_instances": r["num_instances"],
                "num_abstract_theorems": len(r["abstract_theorems"]),
                "num_transferred_theorems": len(r["transferred_theorems"]),
            }
            for r in theory_reports
        ],
    }

    (out_dir / "reality_c_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    lines = [
        "# MathGenesis Reality-C Report (Strict Infinite Inductive Discovery)",
        "",
        f"- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates) | **Elapsed**: `{elapsed}s`",
        f"- **Infinite Types**: `{summary['num_infinite_types']}` | **Recursive Ops**: `{summary['num_recursive_ops']}` | **Infinite Theorems**: `{summary['num_infinite_theorems']}`",
        f"- **Cross-Type Bundles**: `{summary['num_cross_type_bundles']}` | **Abstract Internal Thms**: `{summary['num_abstract_theorems']}` | **Transfers**: `{summary['num_transferred_theorems']}`",
        f"- **Independent Lean CLI**: `{'PASS' if cli_ok else ('NOT_RUN' if cli_ok is None else 'FAIL')}`",
        "",
        "## Per-Schema Discovery",
        "",
        "| Type | Arity Sig | Ops | Proposals | Proved Infinite Thms | Methods |",
        "|---|---|---:|---:|---:|---|",
    ]
    for st in per_schema_stats:
        lines.append(
            f"| `{st['type_name']}` | `{st['arity_sig']}` | {st['num_ops']} | {st['num_proposals']} | {st['num_proved_theorems']} | `{st['methods']}` |"
        )
    (out_dir / "reality_c_report.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


def main() -> None:
    p = argparse.ArgumentParser(description="Run Reality-C strict infinite inductive discovery.")
    p.add_argument("--out-dir", type=Path, default=ROOT / "runs" / "reality_c_infinite_v1")
    args = p.parse_args()
    res = run_reality_c_infinite(out_dir=args.out_dir, verify_cli=True)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
