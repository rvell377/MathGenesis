"""Stage 4 Evaluator: Utility x Structural-Novelty Pareto Analyzer.

Strictly isolated in ``evaluator/`` (NEVER imported by ``engine/`` or fed back
into search/rewards). Inspects completed H1 / strict experiment databases offline:
  1. Extracts every discovered ``MG.Theory.*`` bundle and its lifted equational laws.
  2. Matches each lifted law (up to alpha-equivalence, lhs/rhs symmetry, and variable
     renaming) against a curated catalog of standard human equational laws.
  3. Reports each theory's Utility (actual holdout usage / concrete instances) vs
     Structural Novelty (fraction of laws outside the standard human catalog).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sqlite3
import sys
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.abstraction import format_abstract_law
from engine.ast_types import Term, app, apps, bvar, const, forall_
from engine.search import EQ_NAME
from evaluator.holdout_bank import canonical_equation_key


def _build_standard_law_catalog() -> dict[str, str]:
    """Build canonical equation keys for standard 1-op human equational laws.

    Convention inside a single-op theory law (carrier = bvar(1), op = bvar(0)):
    under nv quantifiers (x0..x_{nv-1}), carrier = bvar(1 + nv), op = bvar(nv).
    """
    catalog: dict[str, str] = {}

    def _reg(name: str, nv: int, lhs: Term, rhs: Term) -> None:
        A = bvar(1 + nv)
        goal: Term = apps(const(EQ_NAME, [1]), A, lhs, rhs)
        for r in range(nv - 1, -1, -1):
            goal = forall_(bvar(1 + r), goal)
        catalog[canonical_equation_key(goal)] = name

    # Unary (nv = 1: op = bvar(1), x = bvar(0))
    u1, x1 = bvar(1), bvar(0)
    _reg("unary_involution", 1, app(u1, app(u1, x1)), x1)
    _reg("unary_idempotence", 1, app(u1, app(u1, x1)), app(u1, x1))
    _reg("unary_period3", 1, app(u1, app(u1, app(u1, x1))), x1)
    _reg("unary_period4", 1, app(u1, app(u1, app(u1, app(u1, x1)))), x1)
    _reg("unary_stabilize2", 1, app(u1, app(u1, app(u1, x1))), app(u1, app(u1, x1)))

    # Binary (nv = 1: f = bvar(1), x = bvar(0))
    f1, x = bvar(1), bvar(0)
    _reg("binary_idempotence", 1, apps(f1, x, x), x)
    _reg("binary_square_idem", 1, apps(f1, apps(f1, x, x), apps(f1, x, x)), apps(f1, x, x))

    # Binary (nv = 2: f = bvar(2), x = bvar(1), y = bvar(0))
    f2, x2, y2 = bvar(2), bvar(1), bvar(0)
    _reg("commutativity", 2, apps(f2, x2, y2), apps(f2, y2, x2))
    _reg("left_absorption_square", 2, apps(f2, x2, apps(f2, x2, y2)), apps(f2, x2, y2))
    _reg("right_absorption_square", 2, apps(f2, apps(f2, x2, y2), y2), apps(f2, x2, y2))
    _reg("left_cancellation_inv", 2, apps(f2, x2, apps(f2, x2, y2)), y2)
    _reg("right_cancellation_inv", 2, apps(f2, apps(f2, x2, y2), y2), x2)
    _reg("left_absorption_x", 2, apps(f2, x2, apps(f2, y2, x2)), x2)
    _reg("right_absorption_x", 2, apps(f2, apps(f2, x2, y2), x2), x2)

    # Binary (nv = 3: f = bvar(3), x = bvar(2), y = bvar(1), z = bvar(0))
    f3, x3, y3, z3 = bvar(3), bvar(2), bvar(1), bvar(0)
    _reg("associativity", 3, apps(f3, apps(f3, x3, y3), z3), apps(f3, x3, apps(f3, y3, z3)))
    _reg("left_self_distributivity", 3, apps(f3, x3, apps(f3, y3, z3)), apps(f3, apps(f3, x3, y3), apps(f3, x3, z3)))
    _reg("right_self_distributivity", 3, apps(f3, apps(f3, x3, y3), z3), apps(f3, apps(f3, x3, z3), apps(f3, y3, z3)))
    return catalog


def _extract_theory_laws_from_ctor(ctor_type: Term) -> list[Term]:
    """Peel ∀ A f0 (h0 : law0) (h1 : shift(law1, 1)) ... -> [law0, law1, ...]."""
    # Peel A and f0
    cur = ctor_type
    if cur.get("tag") != "forall":
        return []
    cur = cur["body"]
    if cur.get("tag") != "forall":
        return []
    cur = cur["body"]
    laws: list[Term] = []
    idx = 0
    while cur.get("tag") == "forall":
        raw_law = cur["binderType"]
        # Shift down by idx to normalize back to (A=bvar(1), f=bvar(0))
        def _unshift(node: Term, depth: int, delta: int) -> Term:
            tag = node["tag"]
            if tag == "bvar":
                return bvar(node["idx"] - delta) if node["idx"] >= depth + delta else dict(node)
            if tag == "app":
                return {"tag": "app", "fn": _unshift(node["fn"], depth, delta), "arg": _unshift(node["arg"], depth, delta)}
            if tag in ("lam", "forall"):
                out = dict(node)
                out["binderType"] = _unshift(node["binderType"], depth, delta)
                out["body"] = _unshift(node["body"], depth + 1, delta)
                return out
            return dict(node)

        laws.append(_unshift(raw_law, 0, idx) if idx > 0 else raw_law)
        idx += 1
        cur = cur["body"]
    return laws


def analyze_h1_run_novelty(run_dir: Path) -> dict[str, Any]:
    """Scan all B2 knowledge.db files under an H1 suite directory for Utility x Novelty."""
    catalog = _build_standard_law_catalog()
    records: list[dict[str, Any]] = []

    for db_path in sorted(run_dir.glob("world_seed*/B2/knowledge.db")):
        world_name = db_path.parent.parent.name
        conn = sqlite3.connect(f"file:{db_path.as_posix()}?mode=ro", uri=True)
        conn.row_factory = sqlite3.Row
        try:
            theories = conn.execute(
                "SELECT name, value_ast_json FROM declarations WHERE kind = 'inductive' AND name LIKE 'MG.Theory.%'"
            ).fetchall()
            hold_insts = conn.execute(
                "SELECT type_ast_json FROM declarations WHERE name LIKE 'MG.HoldInst.%'"
            ).fetchall()
            hold_counts: dict[str, int] = {}
            for hi in hold_insts:
                ty = json.loads(hi["type_ast_json"])
                if ty.get("tag") == "const":
                    hold_counts[ty["name"]] = hold_counts.get(ty["name"], 0) + 1

            for row in theories:
                tname = row["name"]
                val = json.loads(row["value_ast_json"])
                ctor_ty = val["ctors"][0]["type"]
                laws = _extract_theory_laws_from_ctor(ctor_ty)
                matched_std: list[str] = []
                novel_count = 0
                for lw in laws:
                    ek = canonical_equation_key(lw)
                    if ek in catalog:
                        matched_std.append(catalog[ek])
                    else:
                        novel_count += 1
                novelty_ratio = round(novel_count / max(1, len(laws)), 4)
                records.append(
                    {
                        "world": world_name,
                        "theory": tname,
                        "num_laws": len(laws),
                        "matched_standard_laws": matched_std,
                        "novel_laws": novel_count,
                        "novelty_ratio": novelty_ratio,
                        "holdout_instantiations": hold_counts.get(tname, 0),
                        "formula": format_abstract_law(ctor_ty),
                    }
                )
        finally:
            conn.close()

    total_theories = len(records)
    with_novel = sum(1 for r in records if r["novel_laws"] > 0)
    useful_and_novel = [r for r in records if r["novel_laws"] > 0 and r["holdout_instantiations"] > 0]

    report = {
        "run_dir": str(run_dir),
        "total_theories": total_theories,
        "theories_with_nonstandard_laws": with_novel,
        "useful_and_nonstandard_count": len(useful_and_novel),
        "useful_and_nonstandard_theories": useful_and_novel,
        "all_theories": records,
    }
    (run_dir / "novelty_pareto_report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")

    lines = [
        "# Stage 4 Offline Audit: Utility x Structural-Novelty Pareto Report",
        "",
        f"- **Source Run**: `{run_dir}` (Read-only SQLite audit, zero feedback to search)",
        f"- **Total Discovered Theories (`MG.Theory.*`)**: `{total_theories}`",
        f"- **Theories Containing Non-Standard Laws**: `{with_novel}`",
        f"- **Useful (Holdout-Instantiated) & Non-Standard Theories**: `{len(useful_and_novel)}`",
        "",
        "## Useful & Non-Standard Theories (Pareto Candidates)",
        "",
        "| World | Theory | Laws | Matched Standard | Novel Laws | Novelty% | Holdout Insts |",
        "|---|---|---:|---|---:|---:|---:|",
    ]
    for r in useful_and_novel[:20]:
        lines.append(
            f"| `{r['world']}` | `{r['theory']}` | {r['num_laws']} | `{r['matched_standard_laws']}` "
            f"| {r['novel_laws']} | {r['novelty_ratio']*100:.0f}% | {r['holdout_instantiations']} |"
        )
    (run_dir / "novelty_pareto_report.md").write_text("\n".join(lines), encoding="utf-8")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="Offline Utility x Novelty Pareto audit on H1 runs.")
    parser.add_argument("--run-dir", type=Path, default=ROOT / "runs" / "h1_exploratory_10worlds_v1")
    args = parser.parse_args()
    analyze_h1_run_novelty(args.run_dir)
    print((args.run_dir / "novelty_pareto_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
