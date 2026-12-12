"""v0.2-Step 2A+2B Runner: Data-Free Foundation-1 -> Inductive Types -> Concrete Laws ->
Structure Bundling (MG.Theory.*) -> Theory-Internal Deduction (MG.TThm.*) ->
1-Step Universal Transfer (MG.Xfer.*) + Independent Lean CLI Verification.

Usage:
    uv run python experiments/run_v02_theory_internal.py --out-dir runs/v02_theory_internal_v0.1
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from engine.abstract_prover import AbstractTheoryProver
from engine.inductive_synth import GenericRecursorOpSynthesizer, InductiveTypeSynthesizer
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import UniversalProver
from engine.theory_bundler import TheoryBundler


def run_theory_internal_experiment(
    *,
    signatures: list[tuple[int, ...]] | None = None,
    out_dir: Path,
    max_unary: int = 4,
    max_binary: int = 5,
    max_bundles: int = 8,
    max_theorems_per_theory: int = 6,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    sigs = signatures or [(0, 0), (0, 0, 0), (0, 1), (0, 2), (0, 1, 1)]
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    type_synth = InductiveTypeSynthesizer()
    op_synth = GenericRecursorOpSynthesizer()
    concrete_prover = UniversalProver()
    bundler = TheoryBundler(structural_only=False)
    abstract_prover = AbstractTheoryProver(legacy_templates=True)

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        db.create_run("v02_theory_internal", "F1", classical_axioms=[], seed=42, reward_weights={}, lean_version="4.24.0")
        assert client.init("F1", classical_axioms=[]).get("ok")

        # Stage 1: Data-free F1 -> Inductive Types -> Ops -> Concrete Laws (Equational, ∀∃, R_f Preorder)
        specs = type_synth.synthesize_types(client, db, signatures=sigs, max_types=len(sigs), step_offset=0)
        total_concrete_thms = 0
        for idx, sp in enumerate(specs):
            ops = op_synth.synthesize_ops_for_type(client, db, sp, max_unary=max_unary, max_binary=max_binary, step_offset=idx * 20)
            res = concrete_prover.explore_type_theories(client, db, sp, ops, step_offset=idx * 50)
            total_concrete_thms += (
                len(res["equational_theorems"])
                + len(res["exists_theorems"])
                + len(res["relation_theorems"])
                + len(res["hindsight_theorems"])
            )

        # Stage 2A: Automatic Multi-Law Structure Bundling -> MG.Theory.XXXX
        bundles = bundler.discover_bundles(
            client, db, min_laws=2, min_types=2, max_bundles=max_bundles, step=200
        )

        # Legacy logic templates + bounded equational rewriting + 1-step transfer.
        theory_reports: list[dict[str, Any]] = []
        total_abstract_thms = 0
        total_transfers = 0
        for b_idx, theory in enumerate(bundles):
            rep = abstract_prover.explore_theory(
                client, db, theory, max_theorems=max_theorems_per_theory, step=300 + b_idx * 10
            )
            rep["formula"] = theory.formula
            rep["field_kinds"] = list(theory.field_kinds)
            theory_reports.append(rep)
            total_abstract_thms += len(rep["abstract_theorems"])
            total_transfers += len(rep["transferred_theorems"])

        export_resp = client.export_lean()
        assert export_resp.get("ok")
        exported_path = out_dir / "exported_theory.lean"
        exported_path.write_text(export_resp["source"], encoding="utf-8")

        cli_ok = None
        cli_out = ""
        if verify_cli:
            cli_ok, cli_out = verify_lean_file_cli(export_resp["source"], lean_backend_dir.resolve())

    elapsed = round(time.perf_counter() - t0, 3)
    summary = {
        "foundation": "F1",
        "knowledge_regime": "legacy_domain_templates",
        "elapsed_sec": elapsed,
        "num_types": len(specs),
        "num_concrete_theorems": total_concrete_thms,
        "num_bundled_theories": len(bundles),
        "num_abstract_internal_theorems": total_abstract_thms,
        "num_one_step_transfers": total_transfers,
        "cli_verified": cli_ok,
        "theories": theory_reports,
        "db_path": str(db_path),
        "exported_lean_path": str(exported_path),
    }
    if cli_ok is False:
        summary["cli_error"] = cli_out

    lines = [
        "# MathGenesis v0.2 Legacy Template Baseline (NOT domain-prior-free)",
        "",
        f"- **Foundation**: `F1` (ZERO pre-given data types, ZERO `Nat`, ZERO axioms)",
        f"- **Generated Inductive Types**: `{len(specs)}` | **Concrete Theorems**: `{total_concrete_thms}`",
        f"- **Bundled Multi-Law Theories (`MG.Theory.*`)**: `{len(bundles)}`",
        f"- **Abstract Internal Theorems (`MG.TThm.*`)**: `{total_abstract_thms}`",
        f"- **1-Step Transferred Concrete Theorems (`MG.Xfer.*`)**: `{total_transfers}`",
        f"- **Independent Lean CLI Verification**: `{'PASS' if cli_ok else 'FAIL'}` ({elapsed}s)",
        "",
        "## Bundled Theories & Internal Reasoning Results",
        "",
        "| Theory | Field Kinds | Bundled Laws | Distinct Types | Instances | Internal Thms | 1-Step Transfers |",
        "|---|---|---|---:|---:|---:|---:|",
    ]
    for tr in theory_reports:
        lines.append(
            f"| `{tr['theory_name']}` | `{tr['field_kinds']}` | `{', '.join(tr['law_tags'])}` "
            f"| {len(tr['distinct_types'])} | {tr['num_instances']} "
            f"| {len(tr['abstract_theorems'])} | {len(tr['transferred_theorems'])} |"
        )
    lines.extend(["", "## Discovered Abstract Internal Theorems (`MG.TThm.*`)", "", "| Theorem | Theory | Engine Tag | 1-Step Transfers | Axioms |", "|---|---|---|---:|---|"])
    for tr in theory_reports:
        for thm in tr["abstract_theorems"]:
            lines.append(
                f"| `{thm['name']}` | `{thm['theory']}` | `{thm['tag']}` | {thm['num_transfers']} | `{thm['used_axioms']}` |"
            )

    (out_dir / "theory_internal_report.md").write_text("\n".join(lines), encoding="utf-8")
    (out_dir / "theory_internal_report.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Stage 2A+2B structure bundling and theory-internal reasoning.")
    parser.add_argument("--out-dir", type=Path, default=REPO_ROOT / "runs" / "v02_theory_internal_v0.1")
    args = parser.parse_args()
    run_theory_internal_experiment(out_dir=args.out_dir, verify_cli=True)
    print((args.out_dir / "theory_internal_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
