"""Reproducible domain-template-free baseline; see docs/PLAN_STRICT_DISCOVERY.md."""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import PROP, arrow, bvar, forall_, prove_decl
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.strict_finite import commit, generate_carriers, generate_operations, discover_equations
from engine.structural_search import PiProver


@dataclass(frozen=True)
class StrictConfig:
    foundation: str = "F1"
    seed: int = 0
    max_cardinality: int = 3
    max_operations: int = 6
    operation_candidates: int = 64
    max_variables: int = 2
    max_term_size: int = 5
    max_terms: int = 60
    max_laws_per_operation: int = 8
    max_bundles: int = 3
    max_internal_theorems: int = 3


def logical_baseline(client, db, *, max_formula_size=7, max_formulas=120, max_proofs=16):
    """Enumerate arrow formulas over two abstract propositions, starting even in F0."""
    levels = {1: [bvar(0), bvar(1)]}
    formulas = list(levels[1])
    for size in range(2, max_formula_size + 1):
        layer = []
        for left_size in range(1, size - 1):
            right_size = size - 1 - left_size
            for left in levels.get(left_size, []):
                for right in levels.get(right_size, []):
                    layer.append(arrow(left, right))
                    if len(formulas) + len(layer) >= max_formulas:
                        break
                if len(formulas) + len(layer) >= max_formulas:
                    break
            if len(formulas) + len(layer) >= max_formulas:
                break
        levels[size] = layer
        formulas.extend(layer)
        if len(formulas) >= max_formulas:
            break
    results, unknown = [], 0
    for formula in formulas:
        goal = forall_(PROP, forall_(PROP, formula))
        proof = PiProver().prove(goal)
        if proof is None:
            unknown += 1
            continue
        name = f"MG.Logic.{len(results) + 1:04d}"
        commit(client, db, prove_decl(name, goal, proof))
        results.append({"name": name, "type": goal, "used_axioms": []})
        if len(results) >= max_proofs:
            break
    return results, unknown


def run_strict(out_dir: Path, config: StrictConfig | None = None, *, verify_cli=True):
    cfg = config or StrictConfig()
    if cfg.foundation not in ("F0", "F1"):
        raise ValueError("Strict experiments allow only F0 or F1")
    if any(getattr(cfg, name) < 1 for name in asdict(cfg) if name not in ("foundation", "seed")):
        raise ValueError("All search bounds must be positive")
    if not 2 <= cfg.max_cardinality <= 5 or cfg.max_variables > 4:
        raise ValueError("Finite baseline supports cardinality 2..5 and at most 4 variables")
    out_dir = Path(out_dir)
    if out_dir.exists() and any(out_dir.iterdir()):
        raise FileExistsError(f"Refusing to overwrite an experiment: {out_dir}")
    out_dir.mkdir(parents=True, exist_ok=True)
    started = time.perf_counter()
    source_files = sorted([*ROOT.glob("engine/*.py"),
                           *ROOT.glob("lean_backend/*.lean"),
                           *ROOT.glob("lean_backend/Foundations/*.lean"),
                           *ROOT.glob("lean_backend/MathGenesisKernel/*.lean"), Path(__file__)])
    artifacts = [ROOT / "lean_backend/.lake/build/bin/mathgenesis-kernel.exe"]
    artifacts += sorted((ROOT / "lean_backend/.lake/build/lib/lean/Foundations").glob("*.olean"))
    manifest = {
        "regime": "no_domain_templates_v1", "config": asdict(cfg),
        "python": platform.python_version(),
        "lean_toolchain": (ROOT / "lean_backend/lean-toolchain").read_text().strip(),
        "pretrained_weights": False, "external_training_data": False,
        "logical_prior": "CIC/Pi only" if cfg.foundation == "F0" else "CIC + declared F1 logical inductives",
        "search_biases": ["finite nullary types of cardinality 2..bound",
                          "uniform sampled unary/binary function tables without replacement",
                          "all arguments essential; unary identity excluded",
                          "single-operation term grammar; bounded variables and size",
                          "Pi introduction/application; bounded equational rewriting",
                          "structural cross-carrier law intersections"],
        "logical_helpers": [] if cfg.foundation == "F0" else [
            "Eq symmetry", "Eq transitivity", "unary/binary congruence (kernel-checked derived rules)"],
        "abstract_search_bounds": {"max_terms": 90, "rewrite_depth": 3,
                                   "max_variables": 4, "max_rewrite_ast_size": 13},
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in source_files},
        "build_artifact_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                  for p in artifacts if p.exists()},
        "status": "running",
    }
    manifest_path = out_dir / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    try:
        with KnowledgeDB(out_dir / "knowledge.db") as db, KernelClient() as client:
            response = client.init(cfg.foundation, classical_axioms=[])
            if not response.get("ok"):
                raise RuntimeError(response)
            manifest["initial_constants"] = sorted(client.list_constants()["constants"])
            if cfg.foundation == "F0" and manifest["initial_constants"]:
                raise RuntimeError("F0 was not empty")
            if cfg.foundation == "F1" and any(not c.startswith("MG.F1.") for c in manifest["initial_constants"]):
                raise RuntimeError("Unexpected initial constants")
            db.create_run("strict", cfg.foundation, seed=cfg.seed, classical_axioms=[],
                          reward_weights={}, lean_version=manifest["lean_toolchain"])
            logic, unknown = logical_baseline(client, db)
            carriers = generate_carriers(client, db, cfg.max_cardinality)
            operations, laws, attempts = [], [], 0
            for i, carrier in enumerate(carriers):
                ops, tried = generate_operations(
                    client, db, carrier, seed=cfg.seed + i, max_operations=cfg.max_operations,
                    candidate_budget=cfg.operation_candidates, start_id=len(operations) + 1)
                operations.extend(ops)
                attempts += tried
                if cfg.foundation == "F1":
                    new_laws, _ = discover_equations(
                        client, db, carrier, ops, max_variables=cfg.max_variables,
                        max_term_size=cfg.max_term_size, max_terms=cfg.max_terms,
                        max_laws_per_operation=cfg.max_laws_per_operation, start_id=len(laws) + 1)
                    laws.extend(new_laws)
            theory_reports = []
            if cfg.foundation == "F1":
                from engine.theory_bundler import TheoryBundler
                from engine.abstract_prover import AbstractTheoryProver
                bundles = TheoryBundler(structural_only=True).discover_bundles(
                    client, db, max_bundles=cfg.max_bundles)
                prover = AbstractTheoryProver()
                for theory in bundles:
                    theory_reports.append(prover.explore_theory(
                        client, db, theory, max_theorems=cfg.max_internal_theorems))
            exported = client.export_lean()
            if not exported.get("ok"):
                raise RuntimeError(exported)
            source = exported["source"]
            (out_dir / "exported.lean").write_text(source, encoding="utf-8")
            declarations = db.list_declarations()
            if any(d["used_axioms"] for d in declarations):
                raise RuntimeError("A declaration depended on an axiom")
        ok, error = verify_lean_file_cli(source) if verify_cli else (None, "not_run")
        report = {
            "regime": manifest["regime"], "foundation": cfg.foundation,
            "num_types": len(carriers), "num_operations": len(operations),
            "operation_candidates_examined": attempts,
            "num_logic_theorems": len(logic), "logic_search_unknown": unknown,
            "num_concrete_equations": len(laws), "num_bundles": len(theory_reports),
            "num_abstract_theorems": sum(len(r["abstract_theorems"]) for r in theory_reports),
            "num_transfers": sum(len(r["transferred_theorems"]) for r in theory_reports),
            "num_rejected_abstract_candidates": sum(len(r["rejected_candidates"]) for r in theory_reports),
            "used_axioms": [], "cli_verified": ok, "cli_error": error if ok is False else "",
            "logical_theorems": logic, "concrete_equations": laws,
            "operations": [asdict(op) for op in operations], "theories": theory_reports,
            "elapsed_seconds": round(time.perf_counter() - started, 3),
            "limitations": ["finite data fragment; not open-ended discovery",
                            "F1 logical primitives are supplied, not discovered",
                            "bounded search failure is unknown, not false",
                            "no general existential elimination, recursive induction, or neural scheduler"],
        }
        (out_dir / "report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")
        (out_dir / "lean_verification.log").write_text(error, encoding="utf-8")
        if ok is False:
            raise RuntimeError(f"Independent Lean verification failed: {error}")
        manifest["status"] = "verified" if ok else "unverified"
        manifest["export_sha256"] = hashlib.sha256(source.encode()).hexdigest()
        manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
        return report
    except Exception as exc:
        manifest.update(status="failed", error=str(exc))
        manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--foundation", choices=("F0", "F1"), default="F1")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--out-dir", type=Path)
    args = parser.parse_args()
    out = args.out_dir or ROOT / "runs" / datetime.now(timezone.utc).strftime("strict_%Y%m%dT%H%M%S_%f")
    report = run_strict(out, StrictConfig(foundation=args.foundation, seed=args.seed))
    print(json.dumps({k: v for k, v in report.items() if not isinstance(v, list)}, indent=2))
    print(f"Artifacts: {out.resolve()}")


if __name__ == "__main__":
    main()
