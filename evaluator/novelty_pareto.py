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
from collections import Counter
import functools
import json
import math
from pathlib import Path
import random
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


# ---------------------------------------------------------------------------
# Item 4: Model-Theoretic Reference-Variety Entailment Auditor (Offline Only)
# ---------------------------------------------------------------------------


def clopper_pearson_ci(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact Clopper-Pearson (1 - alpha) confidence interval for a binomial proportion k / n."""
    if n <= 0:
        return (0.0, 1.0)
    k = max(0, min(n, k))

    def _binom_cdf_upper(p: float, k_min: int) -> float:
        # P(X >= k_min) for X ~ Binomial(n, p)
        return sum(math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i)) for i in range(k_min, n + 1))

    def _binom_cdf_lower(p: float, k_max: int) -> float:
        # P(X <= k_max) for X ~ Binomial(n, p)
        return sum(math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i)) for i in range(0, k_max + 1))

    if k == 0:
        lo = 0.0
    else:
        a, b = 0.0, 1.0
        for _ in range(60):
            mid = 0.5 * (a + b)
            if _binom_cdf_upper(mid, k) < alpha / 2.0:
                a = mid
            else:
                b = mid
        lo = 0.5 * (a + b)

    if k == n:
        hi = 1.0
    else:
        a, b = 0.0, 1.0
        for _ in range(60):
            mid = 0.5 * (a + b)
            if _binom_cdf_lower(mid, k) > alpha / 2.0:
                a = mid
            else:
                b = mid
        hi = 0.5 * (a + b)

    return (round(lo, 4), round(hi, 4))


def _count_theory_ops_and_arities(ctor_type: Term) -> list[int]:
    """Inspect a theory constructor ``∀ A (f0 : ...) (f1 : ...) (h0 : ...)`` and return op arities."""
    cur = ctor_type
    if cur.get("tag") != "forall":
        return []
    cur = cur["body"]  # skip carrier A
    arities: list[int] = []
    op_idx = 0
    while cur.get("tag") == "forall":
        bt = cur["binderType"]
        # An op binder has type A -> A (bvar(op_idx) -> bvar(op_idx+1)) or A -> A -> A,
        # whereas a law binder starts with ∀ x : A, ... returning Eq ...
        c = bt
        ar = 0
        is_op = True
        while c.get("tag") == "forall":
            # Domain must be carrier A = bvar(op_idx + ar)
            dom = c["binderType"]
            if dom.get("tag") != "bvar" or dom.get("idx") != op_idx + ar:
                is_op = False
                break
            ar += 1
            c = c["body"]
        if is_op and ar >= 1 and c.get("tag") == "bvar" and c.get("idx") == op_idx + ar:
            arities.append(ar)
            op_idx += 1
            cur = cur["body"]
        else:
            break
    return arities


def _eval_lifted_law_checked(
    law: Term, arity: int, n: int, table: tuple[int, ...]
) -> tuple[bool | None, str | None]:
    """Evaluate a lifted 1-op equational law ``∀ x0..x_{nv-1}, lhs = rhs`` on a finite table.

    Strictly distinguishes mathematical falsification (counterexample) from evaluation errors:
      - ``(True, None)``: law holds for all assignments on ``table``.
      - ``(False, None)``: concrete counterexample assignment found on ``table``.
      - ``(None, reason)``: AST could not be evaluated (e.g., unsupported tag / arity mismatch).
    """
    from itertools import product as _prod

    nv = 0
    cur = law
    while cur.get("tag") == "forall":
        nv += 1
        cur = cur["body"]
    if nv == 0:
        return (None, "no_universal_quantifiers")
    if cur.get("tag") != "app":
        return (None, f"body_not_app:{cur.get('tag')}")
    rhs = cur["arg"]
    fn_part = cur["fn"]
    if fn_part.get("tag") != "app":
        return (None, f"eq_lhs_not_app:{fn_part.get('tag')}")
    lhs = fn_part["arg"]
    eq_head = fn_part["fn"]
    if eq_head.get("tag") != "app" or eq_head["fn"].get("tag") != "const" or eq_head["fn"].get("name") != EQ_NAME:
        return (None, "body_not_mg_eq")

    def _ev(node: Term, env: tuple[int, ...]) -> int:
        tag = node["tag"]
        if tag == "bvar":
            idx_v = node["idx"]
            if idx_v < 0 or idx_v >= nv:
                raise ValueError(f"bvar_out_of_range:{idx_v}_nv:{nv}")
            return env[nv - 1 - idx_v]
        if tag == "app":
            args: list[Term] = []
            c = node
            while c["tag"] == "app":
                args.append(c["arg"])
                c = c["fn"]
            if c.get("tag") != "bvar" or c.get("idx") != nv:
                raise ValueError(f"op_head_mismatch:{c}")
            args.reverse()
            if len(args) != arity:
                raise ValueError(f"arity_mismatch:{len(args)}!={arity}")
            vals = [_ev(a, env) for a in args]
            idx = 0
            for v in vals:
                idx = idx * n + v
            return table[idx]
        raise ValueError(f"unsupported_ast_tag:{tag}")

    try:
        for assign in _prod(range(n), repeat=nv):
            if _ev(lhs, assign) != _ev(rhs, assign):
                return (False, None)
        return (True, None)
    except Exception as exc:
        return (None, str(exc))


def _eval_lifted_law_on_table(law: Term, arity: int, n: int, table: tuple[int, ...]) -> bool:
    """Backward-compatible wrapper that raises ValueError on AST evaluation errors."""
    ok, err = _eval_lifted_law_checked(law, arity, n, table)
    if err is not None:
        raise ValueError(f"Law evaluation error: {err}")
    return bool(ok)


def _is_provably_entailed_by_variety(law: Term, arity: int, variety: str) -> bool:
    """Exact, sound decision procedure for equational entailment V ⊢ law on varieties
    with a canonical normal form (free-algebra word problem):
      - UnaryIdempotent: u^k(x) = u^m(y) iff x=y and (k=m or (k>=1 and m>=1))
      - UnaryInvolution: u^k(x) = u^m(y) iff x=y and k ≡ m (mod 2)
      - Semigroup:       equal sequence of leaf variables (associativity)
      - CommSemigroup:   equal multiset of leaf variables (assoc + comm)
      - Semilattice:     equal set of leaf variables (assoc + comm + idempotence)
    Returns False for varieties without an exact normal-form checker here (e.g., Band, Group),
    which are then handled conservatively via catalog match + bounded counterexample search.
    """
    nv = 0
    cur = law
    while cur.get("tag") == "forall":
        nv += 1
        cur = cur["body"]
    if nv == 0 or cur.get("tag") != "app":
        return False
    rhs = cur["arg"]
    fn_part = cur["fn"]
    if fn_part.get("tag") != "app":
        return False
    lhs = fn_part["arg"]
    eq_head = fn_part["fn"]
    if eq_head.get("tag") != "app" or eq_head["fn"].get("tag") != "const" or eq_head["fn"].get("name") != EQ_NAME:
        return False

    if arity == 1 and variety in ("UnaryIdempotent", "UnaryInvolution"):
        def _unary_nf(node: Term) -> tuple[int, int] | None:
            depth = 0
            c = node
            while c.get("tag") == "app":
                if c["fn"].get("tag") != "bvar" or c["fn"].get("idx") != nv:
                    return None
                depth += 1
                c = c["arg"]
            if c.get("tag") != "bvar" or not (0 <= c["idx"] < nv):
                return None
            return (c["idx"], depth)

        nl = _unary_nf(lhs)
        nr = _unary_nf(rhs)
        if nl is None or nr is None or nl[0] != nr[0]:
            return False
        kl, kr = nl[1], nr[1]
        if variety == "UnaryIdempotent":
            return kl == kr or (kl >= 1 and kr >= 1)
        if variety == "UnaryInvolution":
            return (kl % 2) == (kr % 2)
        return False

    if arity == 2 and variety in ("Semigroup", "CommSemigroup", "Semilattice", "Band", "Group"):
        def _bin_leaves(node: Term) -> list[int] | None:
            tag = node.get("tag")
            if tag == "bvar":
                idx_v = node["idx"]
                return [idx_v] if 0 <= idx_v < nv else None
            if tag == "app":
                args: list[Term] = []
                c = node
                while c.get("tag") == "app":
                    args.append(c["arg"])
                    c = c["fn"]
                if c.get("tag") != "bvar" or c.get("idx") != nv or len(args) != 2:
                    return None
                args.reverse()
                ll = _bin_leaves(args[0])
                rr = _bin_leaves(args[1])
                if ll is None or rr is None:
                    return None
                return ll + rr
            return None

        ll = _bin_leaves(lhs)
        rr = _bin_leaves(rhs)
        if ll is None or rr is None:
            return False
        if variety in ("Semigroup", "Group"):
            # In a 1-binary-op signature without inv/e, Group equational identities == Semigroup identities.
            return ll == rr
        if variety == "Band":
            # Every Band is a Semigroup (sound sufficient condition; non-semigroup Band laws handled below).
            return ll == rr
        if variety == "CommSemigroup":
            return sorted(ll) == sorted(rr)
        if variety == "Semilattice":
            return set(ll) == set(rr)
    return False


# Laws mathematically known to be provably entailed by each reference variety's axioms.
# Used ONLY to certify ``provably_entailed`` when every law in a theory is in this set.
_VARIETY_PROVABLY_ENTAILED_CATALOG_LAWS: dict[str, frozenset[str]] = {
    "UnaryIdempotent": frozenset({"unary_idempotence", "unary_stabilize2"}),
    "UnaryInvolution": frozenset({"unary_involution", "unary_period4"}),
    "Semigroup": frozenset({"associativity"}),
    "CommSemigroup": frozenset({"associativity", "commutativity"}),
    "Band": frozenset({
        "associativity",
        "binary_idempotence",
        "binary_square_idem",
        "left_absorption_square",
        "right_absorption_square",
    }),
    "Semilattice": frozenset({
        "associativity",
        "commutativity",
        "binary_idempotence",
        "binary_square_idem",
        "left_absorption_square",
        "right_absorption_square",
        "left_self_distributivity",
        "right_self_distributivity",
    }),
    "Group": frozenset({"associativity"}),
}


@functools.lru_cache(maxsize=1)
def _standard_algebra_models() -> dict[str, tuple[int, list[tuple[int, tuple[int, ...]]]]]:
    """Finite counterexample-search models of standard reference algebraic varieties.

    Returns ``variety_name -> (arity, list of (carrier_size, flat_table))``.
    Includes:
      - Unary: all tables on n=2 (4) and n=3 (27), plus all n=4 (256) idempotent/involution tables.
      - Binary: all n=2 tables (16), ALL n=3 semigroups (113) / comm semigroups (63) / bands /
        semilattices / C_3, plus representative n=4 models (C_4, V_4, chains, Boolean semilattice,
        left/right-zero bands, nilpotent semigroup).
    """
    from itertools import product as _prod

    # Unary models on n=2, 3, 4
    u_idem: list[tuple[int, tuple[int, ...]]] = []
    u_invol: list[tuple[int, tuple[int, ...]]] = []
    for n in (2, 3, 4):
        for t in _prod(range(n), repeat=n):
            if all(t[t[x]] == t[x] for x in range(n)):
                u_idem.append((n, t))
            if all(t[t[x]] == x for x in range(n)):
                u_invol.append((n, t))

    def _is_assoc(t: tuple[int, ...], n: int) -> bool:
        for x in range(n):
            xn = x * n
            for y in range(n):
                xy = t[xn + y]
                xyn = xy * n
                yn = y * n
                for z in range(n):
                    if t[xyn + z] != t[xn + t[yn + z]]:
                        return False
        return True

    def _is_comm(t: tuple[int, ...], n: int) -> bool:
        return all(t[x * n + y] == t[y * n + x] for x in range(n) for y in range(x + 1, n))

    def _is_idem(t: tuple[int, ...], n: int) -> bool:
        return all(t[x * n + x] == x for x in range(n))

    def _is_group(t: tuple[int, ...], n: int) -> bool:
        if not _is_assoc(t, n):
            return False
        # Must be a Latin square (every row and column is a permutation)
        full = set(range(n))
        for x in range(n):
            if {t[x * n + y] for y in range(n)} != full:
                return False
            if {t[y * n + x] for y in range(n)} != full:
                return False
        return True

    b_sg: list[tuple[int, tuple[int, ...]]] = []
    b_csg: list[tuple[int, tuple[int, ...]]] = []
    b_band: list[tuple[int, tuple[int, ...]]] = []
    b_slat: list[tuple[int, tuple[int, ...]]] = []
    b_grp: list[tuple[int, tuple[int, ...]]] = []

    # Exhaustive n=2 (16 tables) and n=3 (19,683 tables -> 113 semigroups)
    for n in (2, 3):
        for t in _prod(range(n), repeat=n * n):
            if not _is_assoc(t, n):
                continue
            b_sg.append((n, t))
            cm = _is_comm(t, n)
            id_ = _is_idem(t, n)
            if cm:
                b_csg.append((n, t))
            if id_:
                b_band.append((n, t))
            if cm and id_:
                b_slat.append((n, t))
            if _is_group(t, n):
                b_grp.append((n, t))

    # Representative n=4 models (to catch higher-exponent laws like x^2 = x^4, x^3 = x, etc.)
    n4_candidates: list[tuple[int, ...]] = [
        # C_4: addition mod 4
        tuple((x + y) % 4 for x in range(4) for y in range(4)),
        # V_4: Klein four-group (bitwise XOR)
        tuple(x ^ y for x in range(4) for y in range(4)),
        # 4-element chain semilattice (min)
        tuple(min(x, y) for x in range(4) for y in range(4)),
        # 4-element Boolean semilattice (bitwise AND)
        tuple(x & y for x in range(4) for y in range(4)),
        # 4-element left-zero band
        tuple(x for x in range(4) for _y in range(4)),
        # 4-element right-zero band
        tuple(y for _x in range(4) for y in range(4)),
        # 4-element nilpotent commutative semigroup (min(3, x + y + 1) shifted: 0 is zero, a^3=0)
        tuple(min(3, x + y) for x in range(4) for y in range(4)),
        # 4-element non-commutative rectangular band (2x2)
        tuple(((x // 2) * 2 + (y % 2)) for x in range(4) for y in range(4)),
    ]
    for t in n4_candidates:
        if not _is_assoc(t, 4):
            continue
        b_sg.append((4, t))
        cm = _is_comm(t, 4)
        id_ = _is_idem(t, 4)
        if cm:
            b_csg.append((4, t))
        if id_:
            b_band.append((4, t))
        if cm and id_:
            b_slat.append((4, t))
        if _is_group(t, 4):
            b_grp.append((4, t))

    # Non-abelian group S_3 (n=6): smallest non-abelian group so commutative laws are falsified on Group.
    from itertools import permutations as _perms
    _s3_elems = list(_perms((0, 1, 2)))
    _s3_idx = {p: i for i, p in enumerate(_s3_elems)}
    _s3_table = tuple(
        _s3_idx[tuple(p[q[k]] for k in range(3))]
        for p in _s3_elems
        for q in _s3_elems
    )
    b_sg.append((6, _s3_table))
    b_grp.append((6, _s3_table))

    return {
        "UnaryIdempotent": (1, u_idem),
        "UnaryInvolution": (1, u_invol),
        "Semigroup": (2, b_sg),
        "CommSemigroup": (2, b_csg),
        "Band": (2, b_band),
        "Semilattice": (2, b_slat),
        "Group": (2, b_grp),
    }


# ---------------------------------------------------------------------------
# Phase 1c (v3.3 S2): Bidirectional Entailment, Variable-Preservation Bias,
# Binary-Language Group Clarification, Cluster Bootstrap, and Offline ETP Map
# ---------------------------------------------------------------------------

EQUATIONAL_VARIETIES_6: tuple[str, ...] = (
    "UnaryIdempotent",
    "UnaryInvolution",
    "Semigroup",
    "CommSemigroup",
    "Band",
    "Semilattice",
)

REFERENCE_VARIETIES_7: tuple[str, ...] = (
    "UnaryIdempotent",
    "UnaryInvolution",
    "Semigroup",
    "CommSemigroup",
    "Band",
    "Semilattice",
    "Group",
)

VARIETY_METADATA: dict[str, dict[str, Any]] = {
    "UnaryIdempotent": {"arity": 1, "role": "equational_variety", "in_6_equational": True},
    "UnaryInvolution": {"arity": 1, "role": "equational_variety", "in_6_equational": True},
    "Semigroup": {"arity": 2, "role": "equational_variety", "in_6_equational": True},
    "CommSemigroup": {"arity": 2, "role": "equational_variety", "in_6_equational": True},
    "Band": {"arity": 2, "role": "equational_variety", "in_6_equational": True},
    "Semilattice": {"arity": 2, "role": "equational_variety", "in_6_equational": True},
    "Group": {
        "arity": 2,
        "role": "finite_group_subclass_of_semigroup",
        "in_6_equational": False,
        "note": (
            "In a 1-binary-op signature without inv/e, group equational identities "
            "coincide with semigroup identities; Group is tracked as a finite-model "
            "subclass of Semigroup rather than a distinct equational variety."
        ),
    },
}


def _extract_1op_eq_sides(law: Term) -> tuple[int, Term, Term] | None:
    """Parse ``∀ x0..x_{nv-1}, Eq A lhs rhs`` -> ``(nv, lhs, rhs)``."""
    nv = 0
    cur = law
    while cur.get("tag") == "forall":
        nv += 1
        cur = cur["body"]
    if nv == 0 or cur.get("tag") != "app":
        return None
    rhs = cur["arg"]
    fn_part = cur["fn"]
    if fn_part.get("tag") != "app":
        return None
    lhs = fn_part["arg"]
    eq_head = fn_part["fn"]
    if eq_head.get("tag") != "app" or eq_head["fn"].get("tag") != "const" or eq_head["fn"].get("name") != EQ_NAME:
        return None
    return nv, lhs, rhs


def canonical_1op_equation_key(law: Term, arity: int | None = None) -> str | None:
    """Variable-renaming and L/R-symmetry invariant canonical key for a 1-op equation."""
    parsed = _extract_1op_eq_sides(law)
    if parsed is None:
        return None
    nv, lhs, rhs = parsed

    def _to_tree(node: Term) -> Any:
        tag = node.get("tag")
        if tag == "bvar":
            idx = node["idx"]
            if 0 <= idx < nv:
                return ("v", idx)
            return None
        if tag == "app":
            args: list[Term] = []
            c = node
            while c.get("tag") == "app":
                args.append(c["arg"])
                c = c["fn"]
            if c.get("tag") != "bvar" or c.get("idx") != nv:
                return None
            args.reverse()
            if arity is not None and len(args) != arity:
                return None
            children = [_to_tree(a) for a in args]
            if any(ch is None for ch in children):
                return None
            return ("f", tuple(children))
        return None

    tl = _to_tree(lhs)
    tr = _to_tree(rhs)
    if tl is None or tr is None:
        return None

    def _render_pair(a: Any, b: Any) -> str:
        vmap: dict[int, int] = {}

        def _fmt(t: Any) -> str:
            if t[0] == "v":
                vi = t[1]
                if vi not in vmap:
                    vmap[vi] = len(vmap)
                return f"v{vmap[vi]}"
            return "f(" + ",".join(_fmt(c) for c in t[1]) + ")"

        return f"{_fmt(a)}={_fmt(b)}"

    s1 = _render_pair(tl, tr)
    s2 = _render_pair(tr, tl)
    return s1 if s1 <= s2 else s2


def canonical_theory_signature(laws: list[Term], arity: int) -> str:
    """Canonical semantic signature of a 1-op theory law bundle (renaming, L/R, order invariant)."""
    keys = sorted({k for lw in laws if (k := canonical_1op_equation_key(lw, arity)) is not None})
    return f"ar{arity}:" + " ; ".join(keys)


def analyze_variable_preservation(laws: list[Term]) -> dict[str, Any]:
    """Variable-preservation bias diagnostics for 1-op binary equations ``L = R``.

    For each binary equation:
      - ``var_set_preserved``: ``set(vars(L)) == set(vars(R))`` (iff Semilattice |= L=R)
      - ``var_multiset_preserved``: ``Counter(vars(L)) == Counter(vars(R))`` (iff CommSemigroup |= L=R)
      - ``var_order_preserved``: ``list(vars(L)) == list(vars(R))`` (iff Semigroup |= L=R)
    """
    per_law: list[dict[str, Any]] = []
    for lw in laws:
        parsed = _extract_1op_eq_sides(lw)
        if parsed is None:
            continue
        nv, lhs, rhs = parsed

        def _leaves(node: Term) -> list[int] | None:
            tag = node.get("tag")
            if tag == "bvar":
                iv = node["idx"]
                return [iv] if 0 <= iv < nv else None
            if tag == "app":
                args: list[Term] = []
                c = node
                while c.get("tag") == "app":
                    args.append(c["arg"])
                    c = c["fn"]
                if c.get("tag") != "bvar" or c.get("idx") != nv or len(args) != 2:
                    return None
                args.reverse()
                ll = _leaves(args[0])
                rr = _leaves(args[1])
                if ll is None or rr is None:
                    return None
                return ll + rr
            return None

        ll = _leaves(lhs)
        rr = _leaves(rhs)
        if ll is None or rr is None:
            continue
        per_law.append({
            "var_set_preserved": set(ll) == set(rr),
            "var_multiset_preserved": Counter(ll) == Counter(rr),
            "var_order_preserved": ll == rr,
            "lhs_var_count": len(ll),
            "rhs_var_count": len(rr),
        })

    n = len(per_law)
    set_cnt = sum(1 for r in per_law if r["var_set_preserved"])
    mset_cnt = sum(1 for r in per_law if r["var_multiset_preserved"])
    ord_cnt = sum(1 for r in per_law if r["var_order_preserved"])
    return {
        "num_binary_laws": n,
        "var_set_preserved_count": set_cnt,
        "var_multiset_preserved_count": mset_cnt,
        "var_order_preserved_count": ord_cnt,
        "var_set_preserved_rate": round(set_cnt / max(1, n), 4) if n > 0 else 0.0,
        "var_multiset_preserved_rate": round(mset_cnt / max(1, n), 4) if n > 0 else 0.0,
        "var_order_preserved_rate": round(ord_cnt / max(1, n), 4) if n > 0 else 0.0,
        "all_var_set_preserved": (n > 0 and set_cnt == n),
        "all_var_multiset_preserved": (n > 0 and mset_cnt == n),
        "all_var_order_preserved": (n > 0 and ord_cnt == n),
        "per_law": per_law,
    }


@functools.lru_cache(maxsize=1)
def build_etp_catalog() -> dict[str, dict[str, str]]:
    """Offline Equational Theories Project (ETP) magma law catalog keyed by canonical_1op_equation_key."""
    catalog: dict[str, dict[str, str]] = {}

    def _reg(etp_id: str, name: str, nv: int, lhs: Term, rhs: Term) -> None:
        A = bvar(1 + nv)
        goal: Term = apps(const(EQ_NAME, [1]), A, lhs, rhs)
        for r in range(nv - 1, -1, -1):
            goal = forall_(bvar(1 + r), goal)
        ck = canonical_1op_equation_key(goal, 2)
        if ck is not None:
            catalog[ck] = {"etp_id": etp_id, "name": name, "canonical": ck}

    # nv = 1: f = bvar(1), x = bvar(0)
    f1, x = bvar(1), bvar(0)
    _reg("Eq1", "reflexivity (x = x)", 1, x, x)
    _reg("Eq3", "idempotence (x = x*x)", 1, x, apps(f1, x, x))
    _reg("Eq37", "square_absorb_right (x*x = (x*x)*x)", 1, apps(f1, x, x), apps(f1, apps(f1, x, x), x))
    _reg("Named:square_absorb_left", "square_absorb_left (x*x = x*(x*x))", 1, apps(f1, x, x), apps(f1, x, apps(f1, x, x)))
    _reg("Named:square_idempotence", "square_idempotence ((x*x)*(x*x) = x*x)", 1, apps(f1, apps(f1, x, x), apps(f1, x, x)), apps(f1, x, x))

    # nv = 2: f = bvar(2), x = bvar(1), y = bvar(0)
    f2, x2, y2 = bvar(2), bvar(1), bvar(0)
    _reg("Eq2", "trivial_singleton (x = y)", 2, x2, y2)
    _reg("Eq4", "left_projection (x = x*y)", 2, x2, apps(f2, x2, y2))
    _reg("Eq5", "right_projection (x = y*x)", 2, x2, apps(f2, y2, x2))
    _reg("Eq6", "constant_square_x (x = y*y)", 2, x2, apps(f2, y2, y2))
    _reg("Eq14", "symmetric_absorption (x = y*(x*y))", 2, x2, apps(f2, y2, apps(f2, x2, y2)))
    _reg("Eq29", "left_involutive_right (x = y*(y*x))", 2, x2, apps(f2, y2, apps(f2, y2, x2)))
    _reg("Eq38", "left_constant_square (x*x = x*y)", 2, apps(f2, x2, x2), apps(f2, x2, y2))
    _reg("Eq39", "right_constant_square (x*x = y*x)", 2, apps(f2, x2, x2), apps(f2, y2, x2))
    _reg("Eq40", "constant_squares (x*x = y*y)", 2, apps(f2, x2, x2), apps(f2, y2, y2))
    _reg("Eq43", "commutativity (x*y = y*x)", 2, apps(f2, x2, y2), apps(f2, y2, x2))
    _reg("Eq1485", "right_square_identity (x = x*(y*y))", 2, x2, apps(f2, x2, apps(f2, y2, y2)))
    _reg("Named:left_absorption_square", "left_absorption_square (x*(x*y) = x*y)", 2, apps(f2, x2, apps(f2, x2, y2)), apps(f2, x2, y2))
    _reg("Named:right_absorption_square", "right_absorption_square ((x*y)*y = x*y)", 2, apps(f2, apps(f2, x2, y2), y2), apps(f2, x2, y2))
    _reg("Named:left_square_absorption", "left_square_absorption ((x*x)*y = x*y)", 2, apps(f2, apps(f2, x2, x2), y2), apps(f2, x2, y2))
    _reg("Named:right_square_absorption", "right_square_absorption (x*(y*y) = x*y)", 2, apps(f2, x2, apps(f2, y2, y2)), apps(f2, x2, y2))
    _reg("Named:flexible", "flexible ((x*y)*x = x*(y*x))", 2, apps(f2, apps(f2, x2, y2), x2), apps(f2, x2, apps(f2, y2, x2)))
    _reg("Named:left_alternative", "left_alternative ((x*x)*y = x*(x*y))", 2, apps(f2, apps(f2, x2, x2), y2), apps(f2, x2, apps(f2, x2, y2)))
    _reg("Named:right_alternative", "right_alternative ((x*y)*y = x*(y*y))", 2, apps(f2, apps(f2, x2, y2), y2), apps(f2, x2, apps(f2, y2, y2)))
    _reg("Named:left_cancel_inv", "left_cancellation_inv (x*(x*y) = y)", 2, apps(f2, x2, apps(f2, x2, y2)), y2)
    _reg("Named:right_cancel_inv", "right_cancellation_inv ((x*y)*y = x)", 2, apps(f2, apps(f2, x2, y2), y2), x2)
    _reg("Named:left_absorption_x", "left_absorption_x (x*(y*x) = x)", 2, apps(f2, x2, apps(f2, y2, x2)), x2)
    _reg("Named:right_absorption_x", "right_absorption_x ((x*y)*x = x)", 2, apps(f2, apps(f2, x2, y2), x2), x2)

    # nv = 3: f = bvar(3), x = bvar(2), y = bvar(1), z = bvar(0)
    f3, x3, y3, z3 = bvar(3), bvar(2), bvar(1), bvar(0)
    _reg("Eq4512", "associativity (x*(y*z) = (x*y)*z)", 3, apps(f3, x3, apps(f3, y3, z3)), apps(f3, apps(f3, x3, y3), z3))
    _reg("Named:left_commutativity", "left_commutativity (x*(y*z) = y*(x*z))", 3, apps(f3, x3, apps(f3, y3, z3)), apps(f3, y3, apps(f3, x3, z3)))
    _reg("Named:right_commutativity", "right_commutativity ((x*y)*z = (x*z)*y)", 3, apps(f3, apps(f3, x3, y3), z3), apps(f3, apps(f3, x3, z3), y3))
    _reg("Named:left_self_distributivity", "left_self_distributivity (x*(y*z) = (x*y)*(x*z))", 3, apps(f3, x3, apps(f3, y3, z3)), apps(f3, apps(f3, x3, y3), apps(f3, x3, z3)))
    _reg("Named:right_self_distributivity", "right_self_distributivity ((x*y)*z = (x*z)*(y*z))", 3, apps(f3, apps(f3, x3, y3), z3), apps(f3, apps(f3, x3, z3), apps(f3, y3, z3)))
    _reg("Named:central_groupoid", "central_groupoid ((x*y)*(y*z) = y)", 3, apps(f3, apps(f3, x3, y3), apps(f3, y3, z3)), y3)

    # nv = 4: f = bvar(4), x = bvar(3), y = bvar(2), z = bvar(1), w = bvar(0)
    f4, x4, y4, z4, w4 = bvar(4), bvar(3), bvar(2), bvar(1), bvar(0)
    _reg(
        "Named:medial",
        "medial ((x*y)*(z*w) = (x*z)*(y*w))",
        4,
        apps(f4, apps(f4, x4, y4), apps(f4, z4, w4)),
        apps(f4, apps(f4, x4, z4), apps(f4, y4, w4)),
    )
    return catalog


def match_etp_catalog(law: Term) -> dict[str, str] | None:
    """Match a 1-op binary equation against the offline ETP magma catalog."""
    ck = canonical_1op_equation_key(law, 2)
    if ck is None:
        return None
    return build_etp_catalog().get(ck)


def _check_table_satisfies_variety(variety: str, arity: int, n: int, table: tuple[int, ...]) -> bool:
    """Exact check whether finite model ``(n, table)`` satisfies reference variety ``variety``."""
    if arity == 1:
        if variety == "UnaryIdempotent":
            return all(table[table[x]] == table[x] for x in range(n))
        if variety == "UnaryInvolution":
            return all(table[table[x]] == x for x in range(n))
        return False

    def _is_assoc() -> bool:
        for x in range(n):
            xn = x * n
            for y in range(n):
                xy = table[xn + y]
                xyn = xy * n
                yn = y * n
                for z in range(n):
                    if table[xyn + z] != table[xn + table[yn + z]]:
                        return False
        return True

    def _is_comm() -> bool:
        return all(table[x * n + y] == table[y * n + x] for x in range(n) for y in range(x + 1, n))

    def _is_idem() -> bool:
        return all(table[x * n + x] == x for x in range(n))

    if variety == "Semigroup":
        return _is_assoc()
    if variety == "CommSemigroup":
        return _is_assoc() and _is_comm()
    if variety == "Band":
        return _is_assoc() and _is_idem()
    if variety == "Semilattice":
        return _is_assoc() and _is_comm() and _is_idem()
    if variety == "Group":
        if not _is_assoc():
            return False
        full = set(range(n))
        return all({table[x * n + y] for y in range(n)} == full for x in range(n)) and all(
            {table[y * n + x] for y in range(n)} == full for x in range(n)
        )
    return False


@functools.lru_cache(maxsize=2)
def _reverse_candidate_pool(arity: int) -> list[tuple[int, tuple[int, ...]]]:
    """Fast pool of finite models (n in {2, 3, 4}) for reverse entailment refutation (M |= T and M |/= S)."""
    from itertools import product as _prod

    if arity == 1:
        # Exhaustive on n=2 (4), n=3 (27), n=4 (256)
        out: list[tuple[int, tuple[int, ...]]] = []
        for n in (2, 3, 4):
            for t in _prod(range(n), repeat=n):
                out.append((n, t))
        return out

    # Binary: exhaustive n=2 (16 tables)
    pool: list[tuple[int, tuple[int, ...]]] = [(2, t) for t in _prod(range(2), repeat=4)]

    # Structured n=3 magmas: all n=3 semigroups + non-associative commutative/idempotent/quasigroup/random
    std = _standard_algebra_models()
    seen: set[tuple[int, tuple[int, ...]]] = set(pool)
    for n, t in std["Semigroup"][1]:
        if n in (3, 4) and (n, t) not in seen:
            pool.append((n, t))
            seen.add((n, t))

    # Add structured non-associative n=3 magmas (commutative, idempotent, rock-paper-scissors, etc.)
    n3_structured: list[tuple[int, ...]] = [
        # Rock-paper-scissors (commutative, idempotent, non-associative)
        (0, 1, 0, 1, 1, 2, 0, 2, 2),
        # Commutative non-idempotent non-associative: (x + y + 1) mod 3? (assoc) -> use (2*x + 2*y) mod 3 (medial, non-assoc)
        tuple((2 * x + 2 * y) % 3 for x in range(3) for y in range(3)),
        # Subtraction mod 3: (x - y) mod 3 (non-assoc, non-comm)
        tuple((x - y) % 3 for x in range(3) for y in range(3)),
        # (2*x + y) mod 3 (left-distributive, idempotent, non-assoc)
        tuple((2 * x + y) % 3 for x in range(3) for y in range(3)),
        # (x + 2*y) mod 3 (right-distributive, idempotent, non-assoc)
        tuple((x + 2 * y) % 3 for x in range(3) for y in range(3)),
        # max(x, y) if x != y else (x + 1) % 3
        tuple((max(x, y) if x != y else (x + 1) % 3) for x in range(3) for y in range(3)),
        # constant 0 except (2,2)=1 (non-assoc, comm)
        (0, 0, 0, 0, 0, 0, 0, 0, 1),
        # near-semilattice non-assoc: 0 absorbs except 1*2=2, 2*1=2, 1*1=1, 2*2=0
        (0, 0, 0, 0, 1, 2, 0, 2, 0),
        # left-comm non-assoc: x*y = (y + 1) % 3
        tuple((y + 1) % 3 for _x in range(3) for y in range(3)),
        # right-comm non-assoc: x*y = (x + 1) % 3
        tuple((x + 1) % 3 for x in range(3) for _y in range(3)),
    ]
    for t in n3_structured:
        if (3, t) not in seen:
            pool.append((3, t))
            seen.add((3, t))

    # Deterministic sample of 200 diverse n=3 magmas + 60 n=4 magmas
    rng = random.Random(20261213)
    for _ in range(200):
        t = tuple(rng.randrange(3) for _ in range(9))
        if (3, t) not in seen:
            pool.append((3, t))
            seen.add((3, t))
    for _ in range(60):
        t = tuple(rng.randrange(4) for _ in range(16))
        if (4, t) not in seen:
            pool.append((4, t))
            seen.add((4, t))
    return pool


@functools.lru_cache(maxsize=1)
def _defining_axiom_canonical_keys() -> dict[str, frozenset[str]]:
    """Canonical 1-op equation keys for each reference variety's defining axioms."""
    u1, x1 = bvar(1), bvar(0)
    f1, x = bvar(1), bvar(0)
    f2, x2, y2 = bvar(2), bvar(1), bvar(0)
    f3, x3, y3, z3 = bvar(3), bvar(2), bvar(1), bvar(0)

    def _mk(nv: int, lhs: Term, rhs: Term, ar: int) -> str:
        A = bvar(1 + nv)
        g: Term = apps(const(EQ_NAME, [1]), A, lhs, rhs)
        for r in range(nv - 1, -1, -1):
            g = forall_(bvar(1 + r), g)
        ck = canonical_1op_equation_key(g, ar)
        assert ck is not None
        return ck

    k_u_idem = _mk(1, app(u1, app(u1, x1)), app(u1, x1), 1)
    k_u_invol = _mk(1, app(u1, app(u1, x1)), x1, 1)
    k_assoc = _mk(3, apps(f3, apps(f3, x3, y3), z3), apps(f3, x3, apps(f3, y3, z3)), 2)
    k_comm = _mk(2, apps(f2, x2, y2), apps(f2, y2, x2), 2)
    k_idem = _mk(1, apps(f1, x, x), x, 2)
    k_triv_1 = _mk(2, x2, y2, 1)
    k_triv_2 = _mk(2, x2, y2, 2)
    return {
        "UnaryIdempotent": frozenset({k_u_idem}),
        "UnaryInvolution": frozenset({k_u_invol}),
        "Semigroup": frozenset({k_assoc}),
        "CommSemigroup": frozenset({k_assoc, k_comm}),
        "Band": frozenset({k_assoc, k_idem}),
        "Semilattice": frozenset({k_assoc, k_comm, k_idem}),
        # Group is not equational in 1-binary-op signature (no finite equational axiom set defines Group)
        "Group": frozenset(),
        "_trivial_1": frozenset({k_triv_1}),
        "_trivial_2": frozenset({k_triv_2}),
    }


def _summarize_bidirectional_status(
    variety_relations: dict[str, str],
    varieties: tuple[str, ...],
    has_eval_error: bool,
) -> str:
    """Summarize per-variety bidirectional relations into a single theory-level status."""
    if has_eval_error:
        return "evaluation_error"
    rels = [variety_relations[v] for v in varieties if v in variety_relations]
    if not rels:
        return "evaluation_error"
    if any(r == "provably_equivalent" for r in rels):
        return "provably_equivalent"
    if any(r == "entailed_by_ref_only" for r in rels):
        return "entailed_by_ref_only"
    if any(r == "entailed_by_ref_reverse_undetermined" for r in rels):
        return "entailed_by_ref_reverse_undetermined"
    if any(r == "stronger_than_ref_only" for r in rels):
        return "stronger_than_ref_only"
    if all(r == "incomparable" for r in rels):
        return "incomparable"
    return "undetermined"


def classify_bidirectional_entailment(
    laws: list[Term],
    arity: int,
    exhaustive_n3_fallback: bool = True,
) -> dict[str, Any]:
    """4-state bidirectional entailment classification between each reference variety S and theory T.

    Per-variety relation:
      - ``provably_equivalent``: S |= T and T |= S (both provably confirmed)
      - ``entailed_by_ref_only``: S |= T and T |/= S (reverse refuted by finite model M |= T, M |/= S)
      - ``stronger_than_ref_only``: T |= S and S |/= T (forward refuted by finite model M |= S, M |/= T)
      - ``incomparable``: S |/= T and T |/= S (both directions refuted by finite counterexamples)
      - ``entailed_by_ref_reverse_undetermined``: S |= T, reverse T |= S undetermined (never overclaims equivalence!)
      - ``not_entailed_by_ref_reverse_undetermined``: S |/= T, reverse T |= S undetermined
      - ``undetermined``: forward S |= T undetermined
    """
    from itertools import product as _prod

    catalog = _build_standard_law_catalog()
    std_models = _standard_algebra_models()
    def_keys = _defining_axiom_canonical_keys()
    rev_pool = _reverse_candidate_pool(arity)

    matched_std = [catalog[canonical_equation_key(lw)] for lw in laws if canonical_equation_key(lw) in catalog]
    matched_set = set(matched_std)
    all_laws_in_catalog = (len(laws) > 0 and len(matched_std) == len(laws))

    theory_canon_keys = {k for lw in laws if (k := canonical_1op_equation_key(lw, arity)) is not None}
    is_trivial_theory = bool(theory_canon_keys & def_keys[f"_trivial_{arity}"])

    forward_status: dict[str, str] = {}
    reverse_status: dict[str, str] = {}
    variety_relations: dict[str, str] = {}
    fwd_cex_witnesses: dict[str, dict[str, Any]] = {}
    rev_cex_witnesses: dict[str, dict[str, Any]] = {}
    evaluation_errors: list[str] = []

    # Cache which models in rev_pool satisfy ALL laws of T (computed once per theory!)
    t_models_in_pool: list[tuple[int, tuple[int, ...]]] = []
    if laws:
        for n_m, tbl in rev_pool:
            holds_all = True
            for lw in laws:
                ok, err = _eval_lifted_law_checked(lw, arity, n_m, tbl)
                if err is not None:
                    if err not in evaluation_errors:
                        evaluation_errors.append(err)
                    holds_all = False
                    break
                if ok is False:
                    holds_all = False
                    break
            if holds_all:
                t_models_in_pool.append((n_m, tbl))

    for sname, (s_ar, models) in std_models.items():
        if s_ar != arity or not models:
            continue

        # --- Forward: S |= T ---
        entailed_catalog = _VARIETY_PROVABLY_ENTAILED_CATALOG_LAWS.get(sname, frozenset())
        if (all_laws_in_catalog and matched_set.issubset(entailed_catalog)) or (
            len(laws) > 0 and all(_is_provably_entailed_by_variety(lw, arity, sname) for lw in laws)
        ):
            fwd = "entailed"
        else:
            found_cex: tuple[int, tuple[int, ...]] | None = None
            had_error = False
            for n_st, tbl in models:
                for lw in laws:
                    ok, err = _eval_lifted_law_checked(lw, arity, n_st, tbl)
                    if err is not None:
                        had_error = True
                        if err not in evaluation_errors:
                            evaluation_errors.append(err)
                        break
                    if ok is False:
                        found_cex = (n_st, tbl)
                        break
                if found_cex is not None or had_error:
                    break
            if had_error:
                fwd = "evaluation_error"
            elif found_cex is not None:
                fwd = "not_entailed"
                fwd_cex_witnesses[sname] = {"n": found_cex[0], "table": list(found_cex[1])}
            else:
                fwd = "undetermined"

        # --- Reverse: T |= S ---
        req_axioms = def_keys.get(sname, frozenset())
        if evaluation_errors:
            rev = "evaluation_error"
        elif is_trivial_theory:
            # x = y implies |A| <= 1, so every universal equational variety holds vacuously
            rev = "entailed"
        elif req_axioms and req_axioms.issubset(theory_canon_keys):
            rev = "entailed"
        else:
            # Search for M |= T and M |/= S in fast pool
            rev_cex: tuple[int, tuple[int, ...]] | None = None
            for n_m, tbl in t_models_in_pool:
                if not _check_table_satisfies_variety(sname, arity, n_m, tbl):
                    rev_cex = (n_m, tbl)
                    break

            # Targeted exhaustive n=3 fallback for binary ops only if fast pool did not refute
            if rev_cex is None and arity == 2 and exhaustive_n3_fallback and laws:
                for tbl in _prod(range(3), repeat=9):
                    if _check_table_satisfies_variety(sname, 2, 3, tbl):
                        continue
                    holds_t = True
                    for lw in laws:
                        ok, err = _eval_lifted_law_checked(lw, 2, 3, tbl)
                        if err is not None or ok is False:
                            holds_t = False
                            break
                    if holds_t:
                        rev_cex = (3, tbl)
                        break

            if rev_cex is not None:
                rev = "not_entailed"
                rev_cex_witnesses[sname] = {"n": rev_cex[0], "table": list(rev_cex[1])}
            else:
                rev = "undetermined"

        forward_status[sname] = fwd
        reverse_status[sname] = rev

        # Combine into 4-state (+ undetermined) relation
        if fwd == "evaluation_error" or rev == "evaluation_error":
            rel = "evaluation_error"
        elif fwd == "entailed" and rev == "entailed":
            rel = "provably_equivalent"
        elif fwd == "entailed" and rev == "not_entailed":
            rel = "entailed_by_ref_only"
        elif fwd == "entailed" and rev == "undetermined":
            rel = "entailed_by_ref_reverse_undetermined"
        elif fwd == "not_entailed" and rev == "entailed":
            rel = "stronger_than_ref_only"
        elif fwd == "not_entailed" and rev == "not_entailed":
            rel = "incomparable"
        elif fwd == "not_entailed" and rev == "undetermined":
            rel = "not_entailed_by_ref_reverse_undetermined"
        else:
            rel = "undetermined"
        variety_relations[sname] = rel

    has_err = bool(evaluation_errors)
    return {
        "variety_relations": variety_relations,
        "forward_status": forward_status,
        "reverse_status": reverse_status,
        "forward_counterexample_witnesses": fwd_cex_witnesses,
        "reverse_counterexample_witnesses": rev_cex_witnesses,
        "bidirectional_status_7var": _summarize_bidirectional_status(variety_relations, REFERENCE_VARIETIES_7, has_err),
        "bidirectional_status_6var": _summarize_bidirectional_status(variety_relations, EQUATIONAL_VARIETIES_6, has_err),
        "evaluation_errors": evaluation_errors,
    }


def cluster_bootstrap_ci(
    world_to_flags: dict[str, list[bool]],
    n_boot: int = 2000,
    seed: int = 42,
    alpha: float = 0.05,
) -> dict[str, Any]:
    """World-clustered bootstrap confidence interval for a binary indicator across clustered theories."""
    worlds = sorted(world_to_flags.keys())
    w_count = len(worlds)
    all_flags = [bool(f) for w in worlds for f in world_to_flags[w]]
    n_items = len(all_flags)
    if w_count == 0 or n_items == 0:
        return {
            "point_estimate": 0.0,
            "ci_low": 0.0,
            "ci_high": 1.0,
            "n_worlds": w_count,
            "n_items": n_items,
            "n_boot": n_boot,
            "seed": seed,
        }

    point = sum(all_flags) / n_items
    rng = random.Random(seed)
    world_sums = [sum(1 for f in world_to_flags[w] if f) for w in worlds]
    world_lens = [len(world_to_flags[w]) for w in worlds]
    samples: list[float] = []
    for _ in range(n_boot):
        tot_k = 0
        tot_n = 0
        for _ in range(w_count):
            idx = rng.randrange(w_count)
            tot_k += world_sums[idx]
            tot_n += world_lens[idx]
        if tot_n > 0:
            samples.append(tot_k / tot_n)
    samples.sort()
    lo_idx = max(0, int(math.floor((alpha / 2.0) * len(samples))))
    hi_idx = min(len(samples) - 1, int(math.ceil((1.0 - alpha / 2.0) * len(samples))) - 1)
    return {
        "point_estimate": round(point, 4),
        "ci_low": round(samples[lo_idx], 4) if samples else 0.0,
        "ci_high": round(samples[hi_idx], 4) if samples else 1.0,
        "n_worlds": w_count,
        "n_items": n_items,
        "n_boot": n_boot,
        "seed": seed,
    }


def deduplicate_theory_records(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Collapse semantically identical 1-op theory bundles (same canonical_theory_signature) across worlds/orders."""
    grouped: dict[str, dict[str, Any]] = {}
    for rec in records:
        sig = rec.get("canonical_signature") or f"raw:{rec.get('db')}:{rec.get('theory')}"
        if sig not in grouped:
            entry = dict(rec)
            entry["occurrence_count"] = 1
            entry["source_dbs"] = [rec.get("db", "")]
            grouped[sig] = entry
        else:
            grouped[sig]["occurrence_count"] += 1
            db_str = rec.get("db", "")
            if db_str and db_str not in grouped[sig]["source_dbs"]:
                grouped[sig]["source_dbs"].append(db_str)
    return list(grouped.values())


def audit_db_non_reducibility(db_path: Path) -> list[dict[str, Any]]:
    """Audit every ``MG.Theory.*`` in a single SQLite DB against tested reference varieties.

    Uses a rigorous 3-state (+ error/unsupported) classification:
      - ``provably_entailed``: every law in the theory is provably entailed by a tested variety.
      - ``not_entailed_by_tested_reference_varieties``: every tested variety of matching arity
        has a concrete finite counterexample model violating at least one law of the theory.
      - ``undetermined``: no derivation proof confirmed, but at least one tested variety has no
        counterexample in the bounded finite model suite (cannot claim entailment from finite check).
      - ``unsupported_multi_op``: theory has >1 operation (outside the 1-op reference variety suite).
      - ``evaluation_error``: AST evaluation raised an error (never misclassified as counterexample).
    """
    catalog = _build_standard_law_catalog()
    std_models = _standard_algebra_models()
    out: list[dict[str, Any]] = []
    if not db_path.exists():
        return out

    conn = sqlite3.connect(f"file:{db_path.as_posix()}?mode=ro", uri=True)
    conn.row_factory = sqlite3.Row
    try:
        theories = conn.execute(
            "SELECT name, value_ast_json FROM declarations WHERE kind = 'inductive' AND name LIKE 'MG.Theory.%'"
        ).fetchall()
        for row in theories:
            tname = row["name"]
            val = json.loads(row["value_ast_json"])
            ctor_ty = val["ctors"][0]["type"]
            op_arities = _count_theory_ops_and_arities(ctor_ty)
            num_ops = len(op_arities)
            if num_ops != 1:
                out.append({
                    "db": str(db_path),
                    "theory": tname,
                    "num_ops": num_ops,
                    "op_arities": op_arities,
                    "arity": op_arities[0] if op_arities else 0,
                    "num_laws": 0,
                    "matched_standard_laws": [],
                    "novel_laws": 0,
                    "entailment_status": "unsupported_multi_op",
                    "provably_entailed_by": [],
                    "provably_not_entailed_by": [],
                    "undetermined_in_varieties": [],
                    "counterexample_witnesses": {},
                    "evaluation_errors": [],
                    "not_entailed_by_tested_reference_varieties": False,
                    "reducible_to_standard_variety": [],
                    "non_reducible": False,
                    "formula": format_abstract_law(ctor_ty),
                })
                continue

            arity = op_arities[0]
            laws = _extract_theory_laws_from_ctor(ctor_ty)
            matched_std = [catalog[canonical_equation_key(lw)] for lw in laws if canonical_equation_key(lw) in catalog]
            matched_set = set(matched_std)
            all_laws_in_catalog = (len(laws) > 0 and len(matched_std) == len(laws))
            novel_laws = len(laws) - len(matched_std)

            provably_entailed_by: list[str] = []
            provably_not_entailed_by: list[str] = []
            undetermined_in_varieties: list[str] = []
            counterexample_witnesses: dict[str, dict[str, Any]] = {}
            evaluation_errors: list[str] = []

            for sname, (s_ar, models) in std_models.items():
                if s_ar != arity or not models:
                    continue
                # Step A: Check direct provable entailment from reference variety axioms
                # (either via exact free-algebra normal form or certified catalog subset)
                entailed_catalog = _VARIETY_PROVABLY_ENTAILED_CATALOG_LAWS.get(sname, frozenset())
                if (all_laws_in_catalog and matched_set.issubset(entailed_catalog)) or (
                    len(laws) > 0 and all(_is_provably_entailed_by_variety(lw, arity, sname) for lw in laws)
                ):
                    provably_entailed_by.append(sname)
                    continue

                # Step B: Search finite models of sname for a concrete counterexample
                found_cex: tuple[int, tuple[int, ...]] | None = None
                had_error = False
                for n_st, tbl in models:
                    for lw in laws:
                        ok, err = _eval_lifted_law_checked(lw, arity, n_st, tbl)
                        if err is not None:
                            had_error = True
                            if err not in evaluation_errors:
                                evaluation_errors.append(err)
                            break
                        if ok is False:
                            found_cex = (n_st, tbl)
                            break
                    if found_cex is not None or had_error:
                        break

                if had_error:
                    continue
                if found_cex is not None:
                    provably_not_entailed_by.append(sname)
                    counterexample_witnesses[sname] = {"n": found_cex[0], "table": list(found_cex[1])}
                else:
                    undetermined_in_varieties.append(sname)

            if evaluation_errors:
                status = "evaluation_error"
            elif provably_entailed_by:
                status = "provably_entailed"
            elif undetermined_in_varieties:
                status = "undetermined"
            elif provably_not_entailed_by:
                status = "not_entailed_by_tested_reference_varieties"
            else:
                status = "evaluation_error"

            is_not_entailed = (status == "not_entailed_by_tested_reference_varieties")
            out.append({
                "db": str(db_path),
                "theory": tname,
                "num_ops": 1,
                "op_arities": op_arities,
                "arity": arity,
                "num_laws": len(laws),
                "matched_standard_laws": matched_std,
                "novel_laws": novel_laws,
                "entailment_status": status,
                "provably_entailed_by": provably_entailed_by,
                "provably_not_entailed_by": provably_not_entailed_by,
                "undetermined_in_varieties": undetermined_in_varieties,
                "counterexample_witnesses": counterexample_witnesses,
                "evaluation_errors": evaluation_errors,
                "not_entailed_by_tested_reference_varieties": is_not_entailed,
                # Backward-compatible summary fields (strictly reflecting provable entailment / counterexample):
                "reducible_to_standard_variety": provably_entailed_by,
                "non_reducible": is_not_entailed,
                "formula": format_abstract_law(ctor_ty),
            })
    finally:
        conn.close()
    return out


def audit_directory_non_reducibility(root_dir: Path) -> dict[str, Any]:
    """Recursively audit all ``knowledge.db`` files under ``root_dir`` with 3-state classification."""
    all_recs: list[dict[str, Any]] = []
    for dbp in sorted(root_dir.rglob("knowledge.db")):
        all_recs.extend(audit_db_non_reducibility(dbp))
    tested = [r for r in all_recs if r["entailment_status"] not in ("unsupported_multi_op", "evaluation_error")]
    provably_entailed = [r for r in tested if r["entailment_status"] == "provably_entailed"]
    not_entailed = [r for r in tested if r["entailment_status"] == "not_entailed_by_tested_reference_varieties"]
    undetermined = [r for r in tested if r["entailment_status"] == "undetermined"]
    eval_errors = [r for r in all_recs if r["entailment_status"] == "evaluation_error"]
    multi_op = [r for r in all_recs if r["entailment_status"] == "unsupported_multi_op"]

    n_tested = len(tested)
    k_not_ent = len(not_entailed)
    ci_lo, ci_hi = clopper_pearson_ci(k_not_ent, n_tested)
    return {
        "root_dir": str(root_dir),
        "total_theories": len(all_recs),
        "tested_1op_theories": n_tested,
        "provably_entailed_count": len(provably_entailed),
        "not_entailed_by_tested_reference_varieties_count": k_not_ent,
        "undetermined_count": len(undetermined),
        "evaluation_error_count": len(eval_errors),
        "unsupported_multi_op_count": len(multi_op),
        "not_entailed_ratio": round(k_not_ent / max(1, n_tested), 4),
        "not_entailed_95ci_clopper_pearson": [ci_lo, ci_hi],
        # Backward-compatible aliases:
        "reducible_to_standard_count": len(provably_entailed),
        "genuinely_non_reducible_count": k_not_ent,
        "non_reducible_ratio": round(k_not_ent / max(1, n_tested), 4),
        "sample_not_entailed": not_entailed[:15],
        "sample_undetermined": undetermined[:15],
        "sample_provably_entailed": provably_entailed[:15],
        "sample_non_reducible": not_entailed[:15],
        "sample_reducible": provably_entailed[:15],
    }


def _infer_world_cluster_id(db_path: Path, root_dir: Path | None = None) -> str:
    """Infer a stable world/run cluster ID from a knowledge.db path for clustered bootstrap."""
    parts = db_path.relative_to(root_dir).parts if root_dir is not None and db_path.is_relative_to(root_dir) else db_path.parts
    for p in parts:
        if p.startswith("world_"):
            return p
    if len(parts) >= 2:
        return "/".join(parts[:-1])
    return str(db_path.parent)


def audit_db_bidirectional(
    db_path: Path,
    root_dir: Path | None = None,
    exhaustive_n3_fallback: bool = True,
) -> list[dict[str, Any]]:
    """Phase 1c full audit of every ``MG.Theory.*`` in a single SQLite DB:
    4-state bidirectional entailment, variable-preservation bias, ETP mapping, and semantic signature.
    """
    out: list[dict[str, Any]] = []
    if not db_path.exists():
        return out

    world_id = _infer_world_cluster_id(db_path, root_dir)
    conn = sqlite3.connect(f"file:{db_path.as_posix()}?mode=ro", uri=True)
    conn.row_factory = sqlite3.Row
    try:
        theories = conn.execute(
            "SELECT name, value_ast_json FROM declarations WHERE kind = 'inductive' AND name LIKE 'MG.Theory.%'"
        ).fetchall()
        for row in theories:
            tname = row["name"]
            val = json.loads(row["value_ast_json"])
            ctor_ty = val["ctors"][0]["type"]
            op_arities = _count_theory_ops_and_arities(ctor_ty)
            num_ops = len(op_arities)
            if num_ops != 1:
                out.append({
                    "db": str(db_path),
                    "world_cluster_id": world_id,
                    "theory": tname,
                    "num_ops": num_ops,
                    "op_arities": op_arities,
                    "arity": op_arities[0] if op_arities else 0,
                    "num_laws": 0,
                    "canonical_signature": f"multi_op:{op_arities}:{tname}",
                    "bidirectional_status_6var": "unsupported_multi_op",
                    "bidirectional_status_7var": "unsupported_multi_op",
                    "bidirectional": None,
                    "variable_preservation": None,
                    "etp_matches": [],
                    "etp_matched_law_count": 0,
                    "formula": format_abstract_law(ctor_ty),
                })
                continue

            arity = op_arities[0]
            laws = _extract_theory_laws_from_ctor(ctor_ty)
            bidir = classify_bidirectional_entailment(
                laws, arity, exhaustive_n3_fallback=exhaustive_n3_fallback
            )
            var_pres = analyze_variable_preservation(laws) if arity == 2 else None
            etp_matches: list[dict[str, str]] = []
            if arity == 2:
                for lw in laws:
                    m = match_etp_catalog(lw)
                    if m is not None:
                        etp_matches.append(m)

            out.append({
                "db": str(db_path),
                "world_cluster_id": world_id,
                "theory": tname,
                "num_ops": 1,
                "op_arities": op_arities,
                "arity": arity,
                "num_laws": len(laws),
                "canonical_signature": canonical_theory_signature(laws, arity),
                "bidirectional_status_6var": bidir["bidirectional_status_6var"],
                "bidirectional_status_7var": bidir["bidirectional_status_7var"],
                "bidirectional": bidir,
                "variable_preservation": var_pres,
                "etp_matches": etp_matches,
                "etp_matched_law_count": len(etp_matches),
                "formula": format_abstract_law(ctor_ty),
            })
    finally:
        conn.close()
    return out


def audit_directory_bidirectional(
    root_dir: Path,
    n_boot: int = 2000,
    seed: int = 42,
    exhaustive_n3_fallback: bool = True,
) -> dict[str, Any]:
    """Recursively run Phase 1c bidirectional, variable-preservation, cluster-bootstrap, and ETP audit."""
    all_recs: list[dict[str, Any]] = []
    for dbp in sorted(root_dir.rglob("knowledge.db")):
        all_recs.extend(
            audit_db_bidirectional(
                dbp, root_dir=root_dir, exhaustive_n3_fallback=exhaustive_n3_fallback
            )
        )

    tested = [
        r for r in all_recs
        if r["bidirectional_status_6var"] not in ("unsupported_multi_op", "evaluation_error")
    ]
    multi_op = [r for r in all_recs if r["bidirectional_status_6var"] == "unsupported_multi_op"]
    eval_errors = [r for r in all_recs if r["bidirectional_status_6var"] == "evaluation_error"]

    status_counts_6var = dict(Counter(r["bidirectional_status_6var"] for r in tested))
    status_counts_7var = dict(Counter(r["bidirectional_status_7var"] for r in tested))

    # Per-variety relation breakdown
    per_variety_relations: dict[str, dict[str, int]] = {}
    for v in REFERENCE_VARIETIES_7:
        cnts = Counter(
            r["bidirectional"]["variety_relations"][v]
            for r in tested
            if r["bidirectional"] is not None and v in r["bidirectional"]["variety_relations"]
        )
        if cnts:
            per_variety_relations[v] = dict(cnts)

    # Variable-preservation aggregates across binary 1-op theories & laws
    bin_theories = [r for r in tested if r["arity"] == 2 and r["variable_preservation"] is not None]
    tot_bin_laws = sum(r["variable_preservation"]["num_binary_laws"] for r in bin_theories)
    tot_set = sum(r["variable_preservation"]["var_set_preserved_count"] for r in bin_theories)
    tot_mset = sum(r["variable_preservation"]["var_multiset_preserved_count"] for r in bin_theories)
    tot_ord = sum(r["variable_preservation"]["var_order_preserved_count"] for r in bin_theories)
    all_set_th = sum(1 for r in bin_theories if r["variable_preservation"]["all_var_set_preserved"])
    all_mset_th = sum(1 for r in bin_theories if r["variable_preservation"]["all_var_multiset_preserved"])
    all_ord_th = sum(1 for r in bin_theories if r["variable_preservation"]["all_var_order_preserved"])

    # Semantic deduplication
    deduped = deduplicate_theory_records(tested)
    dedup_counts_6var = dict(Counter(r["bidirectional_status_6var"] for r in deduped))
    dedup_counts_7var = dict(Counter(r["bidirectional_status_7var"] for r in deduped))
    n_dedup = len(deduped)
    k_dedup_incomp_6 = dedup_counts_6var.get("incomparable", 0)
    k_dedup_incomp_7 = dedup_counts_7var.get("incomparable", 0)

    # World-clustered bootstrap CIs
    world_incomp_6: dict[str, list[bool]] = {}
    world_incomp_7: dict[str, list[bool]] = {}
    world_entailed_only_6: dict[str, list[bool]] = {}
    for r in tested:
        wid = r["world_cluster_id"]
        world_incomp_6.setdefault(wid, []).append(r["bidirectional_status_6var"] == "incomparable")
        world_incomp_7.setdefault(wid, []).append(r["bidirectional_status_7var"] == "incomparable")
        world_entailed_only_6.setdefault(wid, []).append(r["bidirectional_status_6var"] == "entailed_by_ref_only")

    # ETP catalog match summary
    etp_id_counts: Counter[str] = Counter()
    theories_with_etp = 0
    matched_bin_laws = 0
    for r in bin_theories:
        if r["etp_matches"]:
            theories_with_etp += 1
            matched_bin_laws += len(r["etp_matches"])
            for m in r["etp_matches"]:
                etp_id_counts[m["etp_id"]] += 1

    # Compact sample records per bidirectional status (6var)
    samples_by_status: dict[str, list[dict[str, Any]]] = {}
    for r in tested:
        st = r["bidirectional_status_6var"]
        bucket = samples_by_status.setdefault(st, [])
        if len(bucket) < 5:
            bucket.append({
                "db": r["db"],
                "world_cluster_id": r["world_cluster_id"],
                "theory": r["theory"],
                "arity": r["arity"],
                "num_laws": r["num_laws"],
                "bidirectional_status_6var": st,
                "bidirectional_status_7var": r["bidirectional_status_7var"],
                "variety_relations": r["bidirectional"]["variety_relations"],
                "etp_ids": sorted({m["etp_id"] for m in r["etp_matches"]}),
                "formula": r["formula"],
            })

    return {
        "root_dir": str(root_dir),
        "variety_metadata": VARIETY_METADATA,
        "total_theories": len(all_recs),
        "tested_1op_theories": len(tested),
        "unsupported_multi_op_count": len(multi_op),
        "evaluation_error_count": len(eval_errors),
        "bidirectional_6var_counts": status_counts_6var,
        "bidirectional_7var_counts": status_counts_7var,
        "per_variety_relations": per_variety_relations,
        "semantic_dedup": {
            "unique_1op_theories": n_dedup,
            "dedup_6var_counts": dedup_counts_6var,
            "dedup_7var_counts": dedup_counts_7var,
            "dedup_incomparable_ratio_6var": round(k_dedup_incomp_6 / max(1, n_dedup), 4),
            "dedup_incomparable_95ci_cp_6var": list(clopper_pearson_ci(k_dedup_incomp_6, n_dedup)),
            "dedup_incomparable_ratio_7var": round(k_dedup_incomp_7 / max(1, n_dedup), 4),
            "dedup_incomparable_95ci_cp_7var": list(clopper_pearson_ci(k_dedup_incomp_7, n_dedup)),
        },
        "cluster_bootstrap": {
            "incomparable_6var": cluster_bootstrap_ci(world_incomp_6, n_boot=n_boot, seed=seed),
            "incomparable_7var": cluster_bootstrap_ci(world_incomp_7, n_boot=n_boot, seed=seed),
            "entailed_by_ref_only_6var": cluster_bootstrap_ci(world_entailed_only_6, n_boot=n_boot, seed=seed),
        },
        "variable_preservation": {
            "binary_theories": len(bin_theories),
            "binary_laws": tot_bin_laws,
            "law_var_set_preserved_count": tot_set,
            "law_var_set_preserved_rate": round(tot_set / max(1, tot_bin_laws), 4),
            "law_var_multiset_preserved_count": tot_mset,
            "law_var_multiset_preserved_rate": round(tot_mset / max(1, tot_bin_laws), 4),
            "law_var_order_preserved_count": tot_ord,
            "law_var_order_preserved_rate": round(tot_ord / max(1, tot_bin_laws), 4),
            "theory_all_var_set_preserved_count": all_set_th,
            "theory_all_var_set_preserved_rate": round(all_set_th / max(1, len(bin_theories)), 4),
            "theory_all_var_multiset_preserved_count": all_mset_th,
            "theory_all_var_multiset_preserved_rate": round(all_mset_th / max(1, len(bin_theories)), 4),
            "theory_all_var_order_preserved_count": all_ord_th,
            "theory_all_var_order_preserved_rate": round(all_ord_th / max(1, len(bin_theories)), 4),
        },
        "etp_alignment": {
            "binary_theories_with_etp_match": theories_with_etp,
            "binary_theories_total": len(bin_theories),
            "binary_laws_matched": matched_bin_laws,
            "binary_laws_total": tot_bin_laws,
            "etp_id_counts": dict(etp_id_counts.most_common()),
        },
        "samples_by_status_6var": samples_by_status,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Offline Utility x Novelty Pareto audit on H1 runs.")
    parser.add_argument("--run-dir", type=Path, default=ROOT / "runs" / "h1_exploratory_10worlds_v1")
    args = parser.parse_args()
    analyze_h1_run_novelty(args.run_dir)
    print((args.run_dir / "novelty_pareto_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
