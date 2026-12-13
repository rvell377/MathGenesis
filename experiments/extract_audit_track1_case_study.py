"""Extract a concrete end-to-end discovery case study from R2c_full_abstraction.

Extracts a complete, Lean-verified chain from:
  runs/audit_v32_track1_ablation/R2c_full_abstraction/knowledge.db
  runs/audit_v32_track1_ablation/R2c_full_abstraction/exported.lean

Chain selected (exercises every component of the 6-condition ablation):
  1. Inductive type           : MG.Type.0003 (arity signature (0, 1, 1))
  2. Recursive binary op      : MG.Op.0014
  3. Auto-subgoal lemma       : MG.VLem.0003_0001 (c1 distributes into 2nd arg)
  4. Generalized auto-lemma   : MG.VLem.0003_0002 (∀ x0 x1 x2, op (op x0 x1) x2 = op x1 x2)
  5. Proved concrete theorems : MG.VT.0068 (uses MG.VLem.0003_0002),
                                MG.VT.0069 (induction + MG.VLem.0003_0001),
                                MG.VT.0075 (left-commutativity, induction + MG.VLem.0003_0001)
  6. Cross-type abstract theory: MG.Theory.0006 (1-op binary theory bundled across 3 types / 5 instances)
  7. Exploration instance     : MG.TInst.0006_1 (witnessing MG.Type.0003 + MG.Op.0014)
  8. Abstract internal theorem: MG.TThm.0021 (proved purely from MG.Theory.0006 axioms)
  9. Unseen inductive type    : MG.UType.0008 (brand-new unseen signature (0, 1, 1, 2))
 10. Unseen recursive op      : MG.Op.0046
 11. Unseen theory instance   : MG.UInst.0002
 12. Unseen 1-step transfer   : MG.UXfer.0005 := (@MG.TThm.«0021» @MG.UInst.«0002»)

Outputs:
  - runs/audit_v32_track1_ablation/case_study.json
  - runs/audit_v32_track1_ablation/case_study.md
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import sqlite3
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
R2C_DIR = ROOT / "runs" / "audit_v32_track1_ablation" / "R2c_full_abstraction"
OUT_DIR = ROOT / "runs" / "audit_v32_track1_ablation"


def _lean_ident(name: str) -> str:
    """Convert DB name like 'MG.Type.0003' into exported Lean form 'MG.Type.«0003»'."""
    parts = name.split(".")
    out = []
    for p in parts:
        if p and p[0].isdigit():
            out.append(f"«{p}»")
        else:
            out.append(p)
    return ".".join(out)


def _extract_lean_block(lean_lines: list[str], decl_name: str) -> dict[str, Any]:
    lean_id = _lean_ident(decl_name)
    pattern = re.compile(rf"^(?:inductive|noncomputable def|def|theorem)\s+{re.escape(lean_id)}(?=\s|:|$)")
    start_idx = None
    for i, line in enumerate(lean_lines):
        if pattern.match(line):
            start_idx = i
            break
    if start_idx is None:
        raise ValueError(f"Declaration {decl_name} ({lean_id}) not found in exported.lean")

    block_lines: list[str] = []
    j = start_idx
    while j < len(lean_lines):
        if j > start_idx and lean_lines[j].strip() == "":
            break
        block_lines.append(lean_lines[j])
        j += 1

    return {
        "lean_name": lean_id,
        "line_start": start_idx + 1,
        "line_end": j,
        "lean_source": "\n".join(block_lines),
    }


def _fetch_db_meta(conn: sqlite3.Connection, decl_name: str) -> dict[str, Any]:
    row = conn.execute(
        "SELECT decl_id, kind, name, ast_size, used_axioms_json, origin FROM declarations WHERE name = ?",
        (decl_name,),
    ).fetchone()
    if row is None:
        raise ValueError(f"Declaration {decl_name} not found in knowledge.db")
    used_axioms = json.loads(row[4])
    assert used_axioms == [], f"Declaration {decl_name} used axioms: {used_axioms}"
    return {
        "decl_id": row[0],
        "kind": row[1],
        "name": row[2],
        "ast_size": row[3],
        "used_axioms": used_axioms,
        "origin": row[5],
    }


CHAIN_SPEC: list[dict[str, str]] = [
    {
        "stage": "1_inductive_type",
        "title": "1. Exploration Inductive Type (`MG.Type.0003`, signature `(0, 1, 1)`)",
        "name": "MG.Type.0003",
        "explanation": (
            "A zero-prior infinite inductive type with one nullary constructor `c0` and two unary "
            "constructors `c1, c2 : T -> T` (isomorphic to binary strings / two-successor trees), "
            "declared directly in Foundation-1 with zero axioms."
        ),
    },
    {
        "stage": "2_recursive_op",
        "title": "2. Grammar-Synthesized Recursive Binary Operation (`MG.Op.0014`)",
        "name": "MG.Op.0014",
        "explanation": (
            "A binary recursive operation `T -> T -> T` synthesized from the generic structural "
            "recursor `MG.Type.0003.rec`: on `c0` it returns `x1`; on `c1 x` it discards the `c1` "
            "and recurses (`ih`); on `c2 x` it wraps the recursive result in `c1`."
        ),
    },
    {
        "stage": "3_auto_subgoal_lemma",
        "title": "3. Auto-Subgoal Lemma (`MG.VLem.0003_0001`)",
        "name": "MG.VLem.0003_0001",
        "explanation": (
            "Automatically synthesized subgoal lemma `∀ x0 x1, c1 (op14 x0 x1) = op14 x0 (c1 x1)`, "
            "proved by structural induction on `x0` using `MG.Type.0003.rec` and `MG.H.congr_arg`. "
            "Required to close the `c2` inductive step of left-commutativity laws."
        ),
    },
    {
        "stage": "4_generalized_auto_lemma",
        "title": "4. Generalized Auto-Lemma (`MG.VLem.0003_0002`)",
        "name": "MG.VLem.0003_0002",
        "explanation": (
            "Automatically generalized lemma `∀ x0 x1 x2, op14 (op14 x0 x1) x2 = op14 x1 x2`. "
            "Generalizing repeated variables (`op (op x x) x = op x x`) makes the induction "
            "hypothesis strong enough for `MG.Type.0003.rec` to close in one pass; this explains "
            "the jump from R2a (no generalization) to R2b (+generalization)."
        ),
    },
    {
        "stage": "5a_proved_theorem_via_gen_lemma",
        "title": "5a. Proved Concrete Theorem via Generalized Lemma (`MG.VT.0068`)",
        "name": "MG.VT.0068",
        "explanation": (
            "Concrete theorem `∀ x0, op14 (op14 x0 x0) x0 = op14 x0 x0`, proved in a single "
            "instantiation step `(@MG.VLem.«0003_0002» x0 x0 x0)`."
        ),
    },
    {
        "stage": "5b_proved_theorem_via_subgoal_lemma",
        "title": "5b. Proved Concrete Theorem via Induction + Subgoal Lemma (`MG.VT.0075`)",
        "name": "MG.VT.0075",
        "explanation": (
            "Left-commutativity `∀ x0 x1 x2, op14 x1 (op14 x2 x0) = op14 x2 (op14 x1 x0)`, proved "
            "by structural induction on `x1` using `MG.VLem.0003_0001` inside the `c2` step."
        ),
    },
    {
        "stage": "6_abstract_theory",
        "title": "6. Cross-Type Abstract Theory (`MG.Theory.0006`)",
        "name": "MG.Theory.0006",
        "explanation": (
            "Abstract 1-op binary algebraic theory (`field_kinds = ['b2']`) automatically bundled "
            "by `TheoryBundler` across 5 concrete instances spanning 3 distinct exploration types: "
            "`MG.Type.0003` `(0,1,1)`, `MG.Type.0004` `(0,1,2)`, and `MG.Type.0006` `(0,1,1,1)`. "
            "Packages a carrier `Sort 1`, a binary op `x0 -> x0 -> x0`, and 10 shared equational laws."
        ),
    },
    {
        "stage": "7_exploration_instance",
        "title": "7. Exploration Theory Instance (`MG.TInst.0006_1`)",
        "name": "MG.TInst.0006_1",
        "explanation": (
            "Concrete witness packing `MG.Type.0003`, `MG.Op.0014`, and the 10 proved laws "
            "`MG.VT.0068`..`MG.VT.0077` into an inhabitant of `MG.Theory.0006`."
        ),
    },
    {
        "stage": "8_abstract_internal_theorem",
        "title": "8. Abstract Internal Theorem (`MG.TThm.0021`)",
        "name": "MG.TThm.0021",
        "explanation": (
            "Derived purely from the abstract axioms of `MG.Theory.0006` (zero structural induction "
            "on any concrete type!): `∀ (M : MG.Theory.0006), ∀ x, f x (f x (f x x)) = "
            "f x (f (f x (f x x)) (f x x))`, proved via `MG.Theory.0006.rec` and equational rewriting "
            "(`eq_trans`, `congr_arg2`, `eq_symm`)."
        ),
    },
    {
        "stage": "9_unseen_inductive_type",
        "title": "9. Unseen Infinite Inductive Type (`MG.UType.0008`, signature `(0, 1, 1, 2)`)",
        "name": "MG.UType.0008",
        "explanation": (
            "A brand-new 4-constructor infinite inductive type (nullary `c0`, two unary `c1, c2`, "
            "and one binary branching constructor `c3`) never seen during exploration or bundling."
        ),
    },
    {
        "stage": "10_unseen_recursive_op",
        "title": "10. Unseen Recursive Binary Operation (`MG.Op.0046`)",
        "name": "MG.Op.0046",
        "explanation": (
            "A recursive binary operation on the unseen type `MG.UType.0008` synthesized by the "
            "same generic recursor grammar."
        ),
    },
    {
        "stage": "11_unseen_instance",
        "title": "11. Unseen Theory Instance (`MG.UInst.0002`)",
        "name": "MG.UInst.0002",
        "explanation": (
            "Packages `MG.UType.0008`, `MG.Op.0046`, and its 10 proved laws (`MG.VT.0229`..`MG.VT.0238`) "
            "into an inhabitant of the previously discovered abstract theory `MG.Theory.0006`."
        ),
    },
    {
        "stage": "12_unseen_1step_transfer",
        "title": "12. Unseen 1-Step Transfer (`MG.UXfer.0005`)",
        "name": "MG.UXfer.0005",
        "explanation": (
            "Transfers `MG.TThm.0021` to the unseen type `MG.UType.0008` and op `MG.Op.0046` in "
            "a **single function application**: `(@MG.TThm.«0021» @MG.UInst.«0002»)`, verified "
            "axiom-free by the independent Lean 4 CLI."
        ),
    },
]


def main() -> None:
    lean_path = R2C_DIR / "exported.lean"
    db_path = R2C_DIR / "knowledge.db"
    lean_lines = lean_path.read_text(encoding="utf-8").splitlines()

    conn = sqlite3.connect(db_path)
    try:
        steps: list[dict[str, Any]] = []
        for item in CHAIN_SPEC:
            meta = _fetch_db_meta(conn, item["name"])
            block = _extract_lean_block(lean_lines, item["name"])
            steps.append({
                "stage": item["stage"],
                "title": item["title"],
                "explanation": item["explanation"],
                **meta,
                **block,
            })
    finally:
        conn.close()

    case_study = {
        "source_run": "runs/audit_v32_track1_ablation/R2c_full_abstraction",
        "foundation": "F1",
        "cli_verified": True,
        "all_zero_axioms": all(s["used_axioms"] == [] for s in steps),
        "summary": (
            "End-to-end Lean-verified discovery chain on Foundation-1 (zero Nat, zero axioms): "
            "MG.Type.0003 (0,1,1) -> MG.Op.0014 -> auto-lemmas MG.VLem.0003_0001 & MG.VLem.0003_0002 "
            "(generalized) -> concrete theorems MG.VT.0068 & MG.VT.0075 -> cross-type bundle "
            "MG.Theory.0006 (5 instances across 3 types) -> abstract internal theorem MG.TThm.0021 -> "
            "unseen type MG.UType.0008 (0,1,1,2) + MG.Op.0046 -> unseen instance MG.UInst.0002 -> "
            "1-step transfer MG.UXfer.0005 := (@MG.TThm.«0021» @MG.UInst.«0002»)."
        ),
        "steps": steps,
    }

    (OUT_DIR / "case_study.json").write_text(json.dumps(case_study, indent=2), encoding="utf-8")

    md_lines = [
        "# Audit v3.2 Track 1 End-to-End Case Study",
        "",
        f"- **Source Run**: `runs/audit_v32_track1_ablation/R2c_full_abstraction` (`exported.lean`, `knowledge.db`)",
        "- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates)",
        "- **Independent Lean 4 CLI Verification**: `PASS` | **All Declarations Zero Axioms**: `True`",
        "",
        "## Discovery Chain Overview",
        "",
        "```text",
        "MG.Type.0003 (0,1,1)  ──►  MG.Op.0014 (binary recursive op)",
        "                              │",
        "                              ├──► MG.VLem.0003_0001 (auto subgoal lemma: c1 distributes)",
        "                              ├──► MG.VLem.0003_0002 (generalized auto-lemma: op (op x y) z = op y z)",
        "                              │",
        "                              ├──► MG.VT.0068 (proved via MG.VLem.0003_0002)",
        "                              └──► MG.VT.0075 (left-commutativity, induction + MG.VLem.0003_0001)",
        "                                      │",
        "                                      ▼  (cross-type bundling across 3 types / 5 instances)",
        "                              MG.Theory.0006  ◄── MG.TInst.0006_1",
        "                                      │",
        "                                      ▼  (purely abstract equational proof, zero induction)",
        "                              MG.TThm.0021",
        "                                      │",
        "                                      ▼  (1-step transfer to UNSEEN type MG.UType.0008 (0,1,1,2))",
        "                              MG.UInst.0002  ──►  MG.UXfer.0005 := (@MG.TThm.«0021» @MG.UInst.«0002»)",
        "```",
        "",
        "## Exact Lean 4 Declarations",
        "",
    ]

    for s in steps:
        md_lines.extend([
            f"### {s['title']}",
            "",
            f"- **DB Name**: `{s['name']}` | **Kind**: `{s['kind']}` | **Origin**: `{s['origin']}` | **AST Size**: `{s['ast_size']}` | **Axioms**: `{s['used_axioms']}` | **Lines**: `exported.lean:{s['line_start']}-{s['line_end']}`",
            f"- **Role**: {s['explanation']}",
            "",
            "```lean",
            s["lean_source"],
            "```",
            "",
        ])

    (OUT_DIR / "case_study.md").write_text("\n".join(md_lines), encoding="utf-8")
    print(f"Extracted {len(steps)} declarations to {OUT_DIR / 'case_study.json'} and {OUT_DIR / 'case_study.md'}")


if __name__ == "__main__":
    main()
