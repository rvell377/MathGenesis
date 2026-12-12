"""Offline human-mathematics concept catalog and read-only run evaluator.

Identifies rediscovered human mathematical concepts purely by:
- Observational input/output behavior on {0, 1, 2} (for Nat operations)
- Structural Core Term AST pattern matching (for algebraic laws & abstract structures)

Never depends on declaration names and never writes to ``knowledge.db``.
"""

from __future__ import annotations

import json
import sqlite3
from dataclasses import dataclass
from pathlib import Path
from typing import Any

Term = dict[str, Any]
_NAT = "MG.F2.Nat"
_ZERO = "MG.F2.Nat.zero"
_SUCC = "MG.F2.Nat.succ"
_REC = "MG.F2.Nat.rec"
_EQ = "MG.F1.Eq"
_TYPE_SENTINEL = object()
_DOMAIN = (0, 1, 2)


@dataclass(frozen=True)
class HumanConcept:
    concept_id: str
    category: str
    title: str
    description: str


HUMAN_CONCEPTS: dict[str, HumanConcept] = {
    # Arithmetic operations (observational on {0, 1, 2})
    "nat_addition": HumanConcept(
        "nat_addition", "arithmetic_ops", "Natural Number Addition", "Binary op f(a, b) = a + b"
    ),
    "nat_multiplication": HumanConcept(
        "nat_multiplication", "arithmetic_ops", "Natural Number Multiplication", "Binary op f(a, b) = a * b"
    ),
    "nat_successor_like": HumanConcept(
        "nat_successor_like", "arithmetic_ops", "Successor / Shifted Addition", "f(a) = a + 1 or f(a, b) = a + b + 1"
    ),
    "nat_predecessor_like": HumanConcept(
        "nat_predecessor_like", "arithmetic_ops", "Predecessor / Truncated Subtraction", "f(a) = max(0, a - 1) or f(a, b) = max(0, a - b)"
    ),
    # Algebraic laws (structural AST match on theorem type_ast)
    "right_identity": HumanConcept(
        "right_identity", "algebraic_laws", "Right Identity", "forall x, op x e = x"
    ),
    "left_identity": HumanConcept(
        "left_identity", "algebraic_laws", "Left Identity", "forall x, op e x = x"
    ),
    "absorbing_zero": HumanConcept(
        "absorbing_zero", "algebraic_laws", "Absorbing Element", "forall x, op x e = e or op e x = e"
    ),
    "commutativity": HumanConcept(
        "commutativity", "algebraic_laws", "Commutativity", "forall x y, op x y = op y x"
    ),
    "associativity": HumanConcept(
        "associativity", "algebraic_laws", "Associativity", "forall x y z, op (op x y) z = op x (op y z)"
    ),
    "distributivity": HumanConcept(
        "distributivity", "algebraic_laws", "Distributivity", "forall x y z, op1 x (op2 y z) = op2 (op1 x y) (op1 x z)"
    ),
    # Abstract algebraic structures (structural AST match on inductives & generic theorems)
    "semigroup_structure": HumanConcept(
        "semigroup_structure", "abstract_structures", "Semigroup Structure", "Inductive packaging (carrier, op, associativity)"
    ),
    "commutative_magma_structure": HumanConcept(
        "commutative_magma_structure", "abstract_structures", "Commutative Magma Structure", "Inductive packaging (carrier, op, commutativity)"
    ),
    "generic_assoc4_consequence": HumanConcept(
        "generic_assoc4_consequence", "abstract_structures", "Generic 4-Term Associativity", "Generic theorem deriving 4-term associativity over an abstract structure"
    ),
    "monoid_structure": HumanConcept(
        "monoid_structure", "abstract_structures", "Monoid Structure", "Composed inductive packaging (carrier, op, identity, associativity, right/left identity)"
    ),
    "monoid_id_uniqueness": HumanConcept(
        "monoid_id_uniqueness", "abstract_structures", "Uniqueness of Monoid Identity", "Generic theorem proving uniqueness of the identity element over a monoid structure"
    ),
}


# ---------------------------------------------------------------------------
# Offline interpreter for MG.F2.Nat.rec ASTs
# ---------------------------------------------------------------------------

class _EvalBudgetExceeded(Exception):
    pass


def _eval_nat_ast(
    term: Term,
    env: tuple[Any, ...],
    defs: dict[str, Term],
    budget: list[int],
) -> Any:
    budget[0] -= 1
    if budget[0] <= 0:
        raise _EvalBudgetExceeded()

    tag = term.get("tag")
    if tag == "bvar":
        return env[term["idx"]]
    if tag == "const":
        name = term["name"]
        if name == _ZERO:
            return 0
        if name == _SUCC:
            return lambda n: n + 1
        if name == _REC:
            def _rec_motive(_motive: Any) -> Any:
                def _rec_base(base: Any) -> Any:
                    def _rec_step(step: Any) -> Any:
                        def _rec_n(n: int) -> Any:
                            if not isinstance(n, int) or n < 0 or n > 64:
                                raise _EvalBudgetExceeded()
                            acc = base
                            for k in range(n):
                                acc = step(k)(acc)
                            return acc
                        return _rec_n
                    return _rec_step
                return _rec_base
            return _rec_motive
        if name in defs:
            return _eval_nat_ast(defs[name], (), defs, budget)
        return _TYPE_SENTINEL
    if tag == "lam":
        body = term["body"]
        return lambda arg: _eval_nat_ast(body, (arg,) + env, defs, budget)
    if tag == "app":
        fn = _eval_nat_ast(term["fn"], env, defs, budget)
        arg = _eval_nat_ast(term["arg"], env, defs, budget)
        if not callable(fn):
            raise TypeError("Non-callable in AST evaluation")
        return fn(arg)
    if tag == "let":
        val = _eval_nat_ast(term["value"], env, defs, budget)
        return _eval_nat_ast(term["body"], (val,) + env, defs, budget)
    return _TYPE_SENTINEL


def _nat_arity(type_ast: Term) -> int | None:
    """Return 1 for Nat -> Nat, 2 for Nat -> Nat -> Nat, else None."""
    binders, body = _strip_foralls(type_ast)
    if len(binders) not in (1, 2):
        return None
    if not all(_is_const(b, _NAT) for b in binders):
        return None
    return len(binders) if _is_const(body, _NAT) else None


def match_arithmetic_op(type_ast: Term, value_ast: Term | None, defs: dict[str, Term]) -> list[str]:
    if value_ast is None:
        return []
    arity = _nat_arity(type_ast)
    if arity is None:
        return []
    try:
        fn = _eval_nat_ast(value_ast, (), defs, [4000])
        if arity == 1:
            vals = [fn(a) for a in _DOMAIN]
            if not all(isinstance(v, int) for v in vals):
                return []
            if vals == [a + 1 for a in _DOMAIN]:
                return ["nat_successor_like"]
            if vals == [max(0, a - 1) for a in _DOMAIN]:
                return ["nat_predecessor_like"]
            return []
        table = {(a, b): fn(a)(b) for a in _DOMAIN for b in _DOMAIN}
        if not all(isinstance(v, int) for v in table.values()):
            return []
    except Exception:
        return []

    matches: list[str] = []
    if all(table[(a, b)] == a + b for a, b in table):
        matches.append("nat_addition")
    if all(table[(a, b)] == a * b for a, b in table):
        matches.append("nat_multiplication")
    if all(table[(a, b)] == a + b + 1 for a, b in table):
        matches.append("nat_successor_like")
    if all(table[(a, b)] == max(0, a - b) for a, b in table):
        matches.append("nat_predecessor_like")
    return matches


# ---------------------------------------------------------------------------
# Structural AST matchers (algebraic laws & abstract structures)
# ---------------------------------------------------------------------------

def _is_const(term: Term, name: str) -> bool:
    return term.get("tag") == "const" and term.get("name") == name


def _is_bvar(term: Term, idx: int) -> bool:
    return term.get("tag") == "bvar" and term.get("idx") == idx


def _has_bvar(term: Term, min_idx: int = 0) -> bool:
    tag = term.get("tag")
    if tag == "bvar":
        return int(term["idx"]) >= min_idx
    if tag == "app":
        return _has_bvar(term["fn"], min_idx) or _has_bvar(term["arg"], min_idx)
    if tag in ("lam", "forall"):
        return _has_bvar(term["binderType"], min_idx) or _has_bvar(term["body"], min_idx + 1)
    if tag == "let":
        return (
            _has_bvar(term["type"], min_idx)
            or _has_bvar(term["value"], min_idx)
            or _has_bvar(term["body"], min_idx + 1)
        )
    return False


def _term_eq(a: Term, b: Term) -> bool:
    tag = a.get("tag")
    if tag != b.get("tag"):
        return False
    if tag == "bvar":
        return a["idx"] == b["idx"]
    if tag == "const":
        return a["name"] == b["name"]
    if tag == "sort":
        return a.get("level") == b.get("level")
    if tag == "app":
        return _term_eq(a["fn"], b["fn"]) and _term_eq(a["arg"], b["arg"])
    if tag in ("lam", "forall"):
        return _term_eq(a["binderType"], b["binderType"]) and _term_eq(a["body"], b["body"])
    return a == b


def _strip_foralls(term: Term) -> tuple[list[Term], Term]:
    binders: list[Term] = []
    cur = term
    while cur.get("tag") == "forall":
        binders.append(cur["binderType"])
        cur = cur["body"]
    return binders, cur


def _strip_lams(term: Term) -> tuple[list[Term], Term]:
    binders: list[Term] = []
    cur = term
    while cur.get("tag") == "lam":
        binders.append(cur["binderType"])
        cur = cur["body"]
    return binders, cur


def _match_eq(term: Term) -> tuple[Term, Term, Term] | None:
    if term.get("tag") != "app":
        return None
    rhs = term["arg"]
    f1 = term["fn"]
    if f1.get("tag") != "app":
        return None
    lhs = f1["arg"]
    f2 = f1["fn"]
    if f2.get("tag") != "app" or not _is_const(f2["fn"], _EQ):
        return None
    return f2["arg"], lhs, rhs


def _match_binop(term: Term) -> tuple[Term, Term, Term] | None:
    if term.get("tag") != "app":
        return None
    b = term["arg"]
    f1 = term["fn"]
    if f1.get("tag") != "app":
        return None
    a = f1["arg"]
    op = f1["fn"]
    if op.get("tag") not in ("const", "bvar"):
        return None
    return op, a, b


def _is_assoc_body(lhs: Term, rhs: Term, x: int = 2, y: int = 1, z: int = 0) -> Term | None:
    for left, right in ((lhs, rhs), (rhs, lhs)):
        m1 = _match_binop(left)
        m2 = _match_binop(right)
        if not m1 or not m2 or not _term_eq(m1[0], m2[0]):
            continue
        m1l = _match_binop(m1[1])
        m2r = _match_binop(m2[2])
        if (
            m1l and m2r
            and _term_eq(m1l[0], m1[0]) and _term_eq(m2r[0], m1[0])
            and _is_bvar(m1l[1], x) and _is_bvar(m1l[2], y) and _is_bvar(m1[2], z)
            and _is_bvar(m2[1], x) and _is_bvar(m2r[1], y) and _is_bvar(m2r[2], z)
        ):
            return m1[0]
    return None


def _is_comm_body(lhs: Term, rhs: Term, x: int = 1, y: int = 0) -> Term | None:
    m1, m2 = _match_binop(lhs), _match_binop(rhs)
    if not m1 or not m2 or not _term_eq(m1[0], m2[0]):
        return None
    if (
        _is_bvar(m1[1], x) and _is_bvar(m1[2], y)
        and _is_bvar(m2[1], y) and _is_bvar(m2[2], x)
    ):
        return m1[0]
    return None


def _is_distrib_body(lhs: Term, rhs: Term) -> bool:
    for left, right in ((lhs, rhs), (rhs, lhs)):
        ml, mr = _match_binop(left), _match_binop(right)
        if not ml or not mr:
            continue
        op1, l1, l2 = ml
        op2, r1, r2 = mr
        if _term_eq(op1, op2):
            continue
        # Left distributivity: op1 x (op2 y z) = op2 (op1 x y) (op1 x z)
        m_inner = _match_binop(l2)
        m_r1, m_r2 = _match_binop(r1), _match_binop(r2)
        if (
            _is_bvar(l1, 2) and m_inner and m_r1 and m_r2
            and _term_eq(m_inner[0], op2) and _term_eq(m_r1[0], op1) and _term_eq(m_r2[0], op1)
            and _is_bvar(m_inner[1], 1) and _is_bvar(m_inner[2], 0)
            and _is_bvar(m_r1[1], 2) and _is_bvar(m_r1[2], 1)
            and _is_bvar(m_r2[1], 2) and _is_bvar(m_r2[2], 0)
        ):
            return True
        # Right distributivity: op1 (op2 x y) z = op2 (op1 x z) (op1 y z)
        m_inner = _match_binop(l1)
        if (
            _is_bvar(l2, 0) and m_inner and m_r1 and m_r2
            and _term_eq(m_inner[0], op2) and _term_eq(m_r1[0], op1) and _term_eq(m_r2[0], op1)
            and _is_bvar(m_inner[1], 2) and _is_bvar(m_inner[2], 1)
            and _is_bvar(m_r1[1], 2) and _is_bvar(m_r1[2], 0)
            and _is_bvar(m_r2[1], 1) and _is_bvar(m_r2[2], 0)
        ):
            return True
    return False


def match_algebraic_law(type_ast: Term) -> list[str]:
    binders, body = _strip_foralls(type_ast)
    eq = _match_eq(body)
    if eq is None:
        return []
    _, lhs, rhs = eq
    n = len(binders)
    matches: list[str] = []

    if n == 1:
        for side, other in ((lhs, rhs), (rhs, lhs)):
            m = _match_binop(side)
            if not m:
                continue
            _, a, b = m
            if _is_bvar(other, 0):
                if _is_bvar(a, 0) and not _has_bvar(b, 0):
                    matches.append("right_identity")
                elif _is_bvar(b, 0) and not _has_bvar(a, 0):
                    matches.append("left_identity")
            elif not _has_bvar(other, 0):
                if (_is_bvar(a, 0) and _term_eq(b, other)) or (_is_bvar(b, 0) and _term_eq(a, other)):
                    matches.append("absorbing_zero")
    elif n == 2:
        if _is_comm_body(lhs, rhs) is not None:
            matches.append("commutativity")
    elif n == 3:
        if _is_assoc_body(lhs, rhs) is not None:
            matches.append("associativity")
        if _is_distrib_body(lhs, rhs):
            matches.append("distributivity")

    return list(dict.fromkeys(matches))


def _is_carrier_binop_type(term: Term, carrier_idx: int = 0) -> bool:
    bs, body = _strip_foralls(term)
    return (
        len(bs) == 2
        and _is_bvar(bs[0], carrier_idx)
        and _is_bvar(bs[1], carrier_idx + 1)
        and _is_bvar(body, carrier_idx + 2)
    )


def match_abstract_structure(kind: str, type_ast: Term, value_ast: Term | None) -> list[str]:
    matches: list[str] = []
    if kind == "inductive" and isinstance(value_ast, dict):
        for ctor in value_ast.get("ctors", []):
            binders, _ = _strip_foralls(ctor.get("type", {}))
            if len(binders) < 3 or binders[0].get("tag") != "sort":
                continue
            if not _is_carrier_binop_type(binders[1], 0):
                continue
            if len(binders) >= 6 and _is_bvar(binders[2], 1):
                # Composed monoid-like structure: (carrier, op, e, assoc, id_right, id_left)
                assoc_bs, assoc_body = _strip_foralls(binders[3])
                eq_a = _match_eq(assoc_body)
                if eq_a is not None and len(assoc_bs) == 3:
                    op_a = _is_assoc_body(eq_a[1], eq_a[2])
                    if op_a is not None and _is_bvar(op_a, 4):
                        matches.append("monoid_structure")
            law_bs, law_body = _strip_foralls(binders[2])
            eq = _match_eq(law_body)
            if eq is None:
                continue
            _, lhs, rhs = eq
            if len(law_bs) == 3:
                op = _is_assoc_body(lhs, rhs)
                if op is not None and _is_bvar(op, 3):
                    matches.append("semigroup_structure")
            elif len(law_bs) == 2:
                op = _is_comm_body(lhs, rhs)
                if op is not None and _is_bvar(op, 2):
                    matches.append("commutative_magma_structure")

    if kind == "theorem":
        if _matches_generic_assoc4(type_ast):
            matches.append("generic_assoc4_consequence")
        if _matches_generic_id_unique(type_ast):
            matches.append("monoid_id_uniqueness")

    return list(dict.fromkeys(matches))


def _matches_generic_id_unique(type_ast: Term) -> bool:
    """Match generic identity-uniqueness theorem over a 6-field composed monoid structure."""
    binders, body = _strip_foralls(type_ast)
    if len(binders) == 1 and body.get("tag") == "app" and _is_bvar(body["arg"], 0):
        fn = body["fn"]
        if fn.get("tag") == "app":
            lam_bs, lam_body = _strip_lams(fn["arg"])
            if len(lam_bs) >= 6 and lam_bs[0].get("tag") == "sort":
                # lam_body: ∀ (e' : carrier), (∀ x : carrier, Eq (op e' x) x) → Eq e' e
                ub, ubody = _strip_foralls(lam_body)
                if len(ub) == 2:
                    eq = _match_eq(ubody)
                    if eq is not None:
                        _, lhs, rhs = eq
                        # e' is bvar(1), e is bvar(5)
                        if (_is_bvar(lhs, 1) and _is_bvar(rhs, 5)) or (_is_bvar(lhs, 5) and _is_bvar(rhs, 1)):
                            return True
    return False


def _is_assoc4_eq(term: Term) -> bool:
    bs, body = _strip_foralls(term)
    if len(bs) != 4:
        return False
    eq = _match_eq(body)
    if eq is None:
        return False
    _, lhs, rhs = eq
    for left, right in ((lhs, rhs), (rhs, lhs)):
        # Left: op (op (op a b) c) d, Right: op a (op b (op c d))
        l_out = _match_binop(left)
        r_out = _match_binop(right)
        if not l_out or not r_out or l_out[0].get("tag") != "bvar" or not _term_eq(l_out[0], r_out[0]):
            continue
        op = l_out[0]
        l_mid = _match_binop(l_out[1])
        r_mid = _match_binop(r_out[2])
        if not l_mid or not r_mid or not _term_eq(l_mid[0], op) or not _term_eq(r_mid[0], op):
            continue
        l_in = _match_binop(l_mid[1])
        r_in = _match_binop(r_mid[2])
        if not l_in or not r_in or not _term_eq(l_in[0], op) or not _term_eq(r_in[0], op):
            continue
        if (
            _is_bvar(l_in[1], 3) and _is_bvar(l_in[2], 2) and _is_bvar(l_mid[2], 1) and _is_bvar(l_out[2], 0)
            and _is_bvar(r_out[1], 3) and _is_bvar(r_mid[1], 2) and _is_bvar(r_in[1], 1) and _is_bvar(r_in[2], 0)
        ):
            return True
    return False


def _matches_generic_assoc4(type_ast: Term) -> bool:
    binders, body = _strip_foralls(type_ast)
    # Case 1: forall s : Abs, Abs.rec motive (fun carrier op law => forall a b c d, ...) s
    if len(binders) == 1 and body.get("tag") == "app" and _is_bvar(body["arg"], 0):
        fn = body["fn"]
        if fn.get("tag") == "app":
            branch = fn["arg"]
            lam_bs, lam_body = _strip_lams(branch)
            if len(lam_bs) >= 3 and lam_bs[0].get("tag") == "sort" and _is_assoc4_eq(lam_body):
                return True
    # Case 2: direct polymorphic forall (carrier : Sort u) (op : ...) (law : ...) (a b c d : carrier), ...
    if len(binders) >= 7 and binders[0].get("tag") == "sort":
        cur = type_ast
        for _ in range(len(binders) - 4):
            cur = cur["body"]
        if _is_assoc4_eq(cur):
            return True
    return False


# ---------------------------------------------------------------------------
# Read-only DB evaluation entry point
# ---------------------------------------------------------------------------

def evaluate_run_db(db_path: Path | str) -> dict[str, Any]:
    """Read ``knowledge.db`` strictly read-only and compute human-concept rediscovery metrics."""
    path = Path(db_path).resolve()
    uri = f"{path.as_uri()}?mode=ro"
    conn = sqlite3.connect(uri, uri=True)
    conn.row_factory = sqlite3.Row
    try:
        run_row = conn.execute(
            "SELECT run_id, foundation_id, seed FROM runs LIMIT 1"
        ).fetchone()
        decls = conn.execute(
            "SELECT decl_id, kind, name, type_ast_json, value_ast_json, step_discovered, origin "
            "FROM declarations ORDER BY decl_id ASC"
        ).fetchall()
        reward_steps = {
            row["decl_id"]: row["step"]
            for row in conn.execute("SELECT decl_id, MIN(step) AS step FROM reward_logs GROUP BY decl_id")
        }
    finally:
        conn.close()

    defs_by_name: dict[str, Term] = {}
    concept_matches: dict[str, list[dict[str, Any]]] = {}
    discovery_timeline: list[dict[str, Any]] = []
    seen_concepts: set[str] = set()

    for row in decls:
        decl_id = int(row["decl_id"])
        kind = str(row["kind"])
        name = str(row["name"])
        origin = str(row["origin"])
        step_raw = int(row["step_discovered"])
        step = step_raw if step_raw > 0 else int(reward_steps.get(decl_id, decl_id))
        type_ast = json.loads(row["type_ast_json"])
        value_ast = json.loads(row["value_ast_json"]) if row["value_ast_json"] else None

        matched_ids: list[str] = []
        if kind == "def":
            matched_ids.extend(match_arithmetic_op(type_ast, value_ast, defs_by_name))
            if value_ast is not None:
                defs_by_name[name] = value_ast
        elif kind == "theorem":
            matched_ids.extend(match_algebraic_law(type_ast))
            matched_ids.extend(match_abstract_structure(kind, type_ast, value_ast))
        elif kind == "inductive":
            matched_ids.extend(match_abstract_structure(kind, type_ast, value_ast))

        for cid in dict.fromkeys(matched_ids):
            concept = HUMAN_CONCEPTS[cid]
            entry = {
                "step_discovered": step,
                "decl_id": decl_id,
                "decl_name": name,
                "human_concept_id": cid,
                "category": concept.category,
                "origin": origin,
            }
            concept_matches.setdefault(cid, []).append(entry)
            if cid not in seen_concepts:
                seen_concepts.add(cid)
                discovery_timeline.append(entry)

    categories = ("arithmetic_ops", "algebraic_laws", "abstract_structures")
    category_rates: dict[str, dict[str, Any]] = {}
    for cat in categories:
        cat_ids = [cid for cid, c in HUMAN_CONCEPTS.items() if c.category == cat]
        matched_cat = [cid for cid in cat_ids if cid in seen_concepts]
        category_rates[cat] = {
            "matched": len(matched_cat),
            "total": len(cat_ids),
            "rate": round(len(matched_cat) / max(1, len(cat_ids)), 4),
            "matched_ids": matched_cat,
        }

    total_concepts = len(HUMAN_CONCEPTS)
    overall_rate = round(len(seen_concepts) / max(1, total_concepts), 4)

    return {
        "db_path": str(path),
        "run_id": run_row["run_id"] if run_row else None,
        "foundation_id": run_row["foundation_id"] if run_row else None,
        "seed": int(run_row["seed"]) if run_row else None,
        "total_declarations": len(decls),
        "matched_count": len(seen_concepts),
        "total_concepts": total_concepts,
        "overall_rediscovery_rate": overall_rate,
        "category_rates": category_rates,
        "matched_concepts": sorted(seen_concepts),
        "unmatched_concepts": sorted(set(HUMAN_CONCEPTS) - seen_concepts),
        "discovery_timeline": discovery_timeline,
        "concept_matches": concept_matches,
    }
