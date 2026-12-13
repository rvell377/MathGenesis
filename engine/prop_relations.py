"""General Typed `Prop` Relation Grammar (`R : A -> A -> Prop`) on Foundation-1.

Autonomously synthesizes binary relations `R : T -> T -> Prop` from discovered
binary/unary operations and `F1` connectives (`MG.F1.Eq`, `MG.F1.Exists`, `forall`):
  - `R_ex(x, y)   := Exists T (fun z => Eq T (f x z) y)`   (right-factor / order / divisibility)
  - `R_exL(x, y)  := Exists T (fun z => Eq T (f z x) y)`   (left-factor dual)
  - `R_cong(x, y) := forall z : T, Eq T (f x z) (f y z)`   (behavioral congruence)
  - `R_ker(x, y)  := Eq T (u x) (u y)`                     (unary kernel equivalence)

Tests candidate structural relation properties (reflexivity, symmetry, transitivity,
compatibility) on finite samples, proves them in Lean 4 Foundation-1 with zero axioms,
and classifies each discovered relation into `equivalence`, `preorder`, etc. purely
from its Lean-verified theorems.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from engine.ast_types import (
    PROP,
    Term,
    app,
    apps,
    arrow,
    bvar,
    const,
    define_decl,
    forall_,
    lam,
    prove_decl,
)
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    SymTerm,
    _build_eq_goal_ast,
    _sym_reduce,
    enumerate_closed_samples,
    prove_equation_by_induction,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import (
    EXISTS_INTRO_NAME,
    EXISTS_NAME,
    EXISTS_REC_NAME,
    ensure_f1_eq_helpers,
)
from engine.search import (
    CONGR_ARG_NAME,
    EQ_NAME,
    EQ_REFL_NAME,
    EQ_SYMM_NAME,
    EQ_TRANS_NAME,
)


def _eq(T: Term, lhs: Term, rhs: Term) -> Term:
    return apps(const(EQ_NAME, [1]), T, lhs, rhs)


def _refl(T: Term, x: Term) -> Term:
    return apps(const(EQ_REFL_NAME, [1]), T, x)


def _next_id(db: KnowledgeDB, prefix: str, start: int = 1) -> int:
    max_n = start - 1
    for d in db.list_declarations():
        name = d["name"]
        if name.startswith(prefix):
            tail = name[len(prefix) :]
            if tail.isdigit():
                max_n = max(max_n, int(tail))
    return max_n + 1


@dataclass
class DiscoveredRelation:
    """A Lean-verified `R : T -> T -> Prop` relation and its proved structural laws."""

    name: str
    kind: str  # "R_ex" | "R_exL" | "R_cong" | "R_ker"
    schema_name: str
    op_name: str
    formula: str
    sample_stats: dict[str, Any] = field(default_factory=dict)
    refl_thm: str | None = None
    symm_thm: str | None = None
    trans_thm: str | None = None
    compat_thm: str | None = None
    classification: str = "other"  # "equivalence" | "preorder" | "reflexive" | "transitive" | "other"
    used_axioms: list[str] = field(default_factory=list)

    @property
    def is_preorder(self) -> bool:
        return self.refl_thm is not None and self.trans_thm is not None

    @property
    def is_equivalence(self) -> bool:
        return self.refl_thm is not None and self.symm_thm is not None and self.trans_thm is not None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "kind": self.kind,
            "schema_name": self.schema_name,
            "op_name": self.op_name,
            "formula": self.formula,
            "sample_stats": self.sample_stats,
            "refl_thm": self.refl_thm,
            "symm_thm": self.symm_thm,
            "trans_thm": self.trans_thm,
            "compat_thm": self.compat_thm,
            "is_preorder": self.is_preorder,
            "is_equivalence": self.is_equivalence,
            "classification": self.classification,
            "used_axioms": self.used_axioms,
        }


# ---------------------------------------------------------------------------
# Finite sample testing for relation properties
# ---------------------------------------------------------------------------


def _sample_test_relation(
    kind: str,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    samples: list[SymTerm],
    witness_pool: list[SymTerm],
) -> dict[str, Any]:
    """Empirically test reflexivity, symmetry, and transitivity on finite samples."""
    rel_pairs: set[tuple[SymTerm, SymTerm]] = set()
    if kind == "R_ex":
        for x in samples:
            for y in samples:
                if any(_sym_reduce(("op", op.name, (x, z)), ops_map) == y for z in witness_pool):
                    rel_pairs.add((x, y))
    elif kind == "R_exL":
        for x in samples:
            for y in samples:
                if any(_sym_reduce(("op", op.name, (z, x)), ops_map) == y for z in witness_pool):
                    rel_pairs.add((x, y))
    elif kind == "R_cong":
        for x in samples:
            for y in samples:
                if all(
                    _sym_reduce(("op", op.name, (x, z)), ops_map)
                    == _sym_reduce(("op", op.name, (y, z)), ops_map)
                    for z in samples
                ):
                    rel_pairs.add((x, y))
    elif kind == "R_ker":
        for x in samples:
            ux = _sym_reduce(("op", op.name, (x,)), ops_map)
            for y in samples:
                uy = _sym_reduce(("op", op.name, (y,)), ops_map)
                if ux == uy:
                    rel_pairs.add((x, y))
    else:
        raise ValueError(f"Unknown relation kind: {kind}")

    emp_refl = all((x, x) in rel_pairs for x in samples)
    emp_symm = all((y, x) in rel_pairs for (x, y) in rel_pairs)
    emp_trans = True
    for (x, y) in rel_pairs:
        for z in samples:
            if (y, z) in rel_pairs and (x, z) not in rel_pairs:
                emp_trans = False
                break
        if not emp_trans:
            break

    return {
        "num_samples": len(samples),
        "pairs_holding": len(rel_pairs),
        "total_pairs": len(samples) * len(samples),
        "empirical_refl": emp_refl,
        "empirical_symm": emp_symm,
        "empirical_trans": emp_trans,
    }


# ---------------------------------------------------------------------------
# Lookup or prove algebraic prerequisites (identity, associativity) in F1
# ---------------------------------------------------------------------------


def _match_identity_eq(eq: ProvedEquation, op_name: str, side: str) -> tuple[int, bool] | None:
    """Check if ``eq`` is ``∀ v0, f v0 c_i = v0`` (side='right') or ``f c_i v0 = v0`` (side='left').

    Returns ``(ctor_idx, is_flipped)`` where ``is_flipped=True`` means ``v0 = f ...``.
    """
    if eq.num_vars != 1:
        return None
    v0: SymTerm = ("var", "v0")
    for lhs, rhs, flipped in ((eq.lhs_sym, eq.rhs_sym, False), (eq.rhs_sym, eq.lhs_sym, True)):
        if rhs != v0:
            continue
        if lhs[0] == "op" and lhs[1] == op_name and len(lhs[2]) == 2:
            a, b = lhs[2]
            if side == "right" and a == v0 and b[0] == "ctor" and not b[2]:
                return (b[1], flipped)
            if side == "left" and b == v0 and a[0] == "ctor" and not a[2]:
                return (a[1], flipped)
    return None


def _match_assoc_eq(eq: ProvedEquation, op_name: str) -> bool | None:
    """Check if ``eq`` is associativity of ``op_name``.

    Returns:
      - ``False`` if ``f (f v0 v1) v2 = f v0 (f v1 v2)``
      - ``True``  if ``f v0 (f v1 v2) = f (f v0 v1) v2`` (flipped)
      - ``None``  otherwise.
    """
    if eq.num_vars != 3:
        return None
    v0, v1, v2 = ("var", "v0"), ("var", "v1"), ("var", "v2")
    left_assoc: SymTerm = ("op", op_name, (("op", op_name, (v0, v1)), v2))
    right_assoc: SymTerm = ("op", op_name, (v0, ("op", op_name, (v1, v2))))
    if eq.lhs_sym == left_assoc and eq.rhs_sym == right_assoc:
        return False
    if eq.lhs_sym == right_assoc and eq.rhs_sym == left_assoc:
        return True
    return None


def _find_or_prove_identity(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    side: str,
) -> tuple[str, str, bool] | None:
    """Find or prove a left/right identity ``∀ x, f x c = x`` (or ``f c x = x``).

    Returns ``(thm_name, ctor_name, is_flipped)`` or ``None``.
    """
    for eq in proved_eqs:
        m = _match_identity_eq(eq, op.name, side)
        if m is not None:
            c_idx, flipped = m
            return (eq.name, schema.ctor_names[c_idx], flipped)

    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
    for c_idx, c_ar in enumerate(schema.arity_sig):
        if c_ar != 0:
            continue
        c_sym: SymTerm = ("ctor", c_idx, ())
        v0: SymTerm = ("var", "v0")
        lhs_sym: SymTerm = ("op", op.name, (v0, c_sym)) if side == "right" else ("op", op.name, (c_sym, v0))
        if not all(
            _sym_reduce(("op", op.name, (s, c_sym) if side == "right" else (c_sym, s)), ops_map) == s
            for s in samples
        ):
            continue
        pf, method = prove_equation_by_induction(schema, ops_map, 1, lhs_sym, v0, proved_eqs, allow_induction=True)
        if pf is None:
            continue
        goal_ast = _build_eq_goal_ast(schema, 1, lhs_sym, v0)
        tid = _next_id(db, "MG.RelAux.")
        thm_name = f"MG.RelAux.{tid:04d}"
        res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
        if res.get("ok") and not res.get("used_axioms"):
            db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="search")
            proved_eqs.append(ProvedEquation(thm_name, schema.name, 1, lhs_sym, v0, goal_ast, method))
            return (thm_name, schema.ctor_names[c_idx], False)
    return None


def _find_or_prove_assoc(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
) -> tuple[str, bool] | None:
    """Find or prove associativity of ``op``. Returns ``(thm_name, is_flipped)`` or ``None``."""
    for eq in proved_eqs:
        flipped = _match_assoc_eq(eq, op.name)
        if flipped is not None:
            return (eq.name, flipped)

    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=3)
    for a in samples:
        for b in samples:
            for c in samples:
                l = _sym_reduce(("op", op.name, (("op", op.name, (a, b)), c)), ops_map)
                r = _sym_reduce(("op", op.name, (a, ("op", op.name, (b, c)))), ops_map)
                if l != r:
                    return None

    v0, v1, v2 = ("var", "v0"), ("var", "v1"), ("var", "v2")
    lhs_sym: SymTerm = ("op", op.name, (("op", op.name, (v0, v1)), v2))
    rhs_sym: SymTerm = ("op", op.name, (v0, ("op", op.name, (v1, v2))))
    pf, method = prove_equation_by_induction(schema, ops_map, 3, lhs_sym, rhs_sym, proved_eqs, allow_induction=True)
    if pf is None:
        return None
    goal_ast = _build_eq_goal_ast(schema, 3, lhs_sym, rhs_sym)
    tid = _next_id(db, "MG.RelAux.")
    thm_name = f"MG.RelAux.{tid:04d}"
    res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
    if res.get("ok") and not res.get("used_axioms"):
        db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="search")
        proved_eqs.append(ProvedEquation(thm_name, schema.name, 3, lhs_sym, rhs_sym, goal_ast, method))
        return (thm_name, False)
    return None


# ---------------------------------------------------------------------------
# Relation definition builders and F1 proof constructors
# ---------------------------------------------------------------------------


def _define_prop_relation(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    kind: str,
) -> tuple[str, str] | None:
    """Declare ``R : T -> T -> Prop`` in Lean F1 and return ``(rel_name, formula)``."""
    T = const(schema.name)
    op_c = const(op.name)
    rel_ty = arrow(T, arrow(T, PROP))

    if kind == "R_ex":
        pred = lam(T, _eq(T, apps(op_c, bvar(2), bvar(0)), bvar(1)), name="z")
        rel_val = lam(T, lam(T, apps(const(EXISTS_NAME, [1]), T, pred), name="y"), name="x")
        formula = f"fun x y => Exists {schema.name} (fun z => {op.name} x z = y)"
    elif kind == "R_exL":
        pred = lam(T, _eq(T, apps(op_c, bvar(0), bvar(2)), bvar(1)), name="z")
        rel_val = lam(T, lam(T, apps(const(EXISTS_NAME, [1]), T, pred), name="y"), name="x")
        formula = f"fun x y => Exists {schema.name} (fun z => {op.name} z x = y)"
    elif kind == "R_cong":
        body = forall_(T, _eq(T, apps(op_c, bvar(2), bvar(0)), apps(op_c, bvar(1), bvar(0))), name="z")
        rel_val = lam(T, lam(T, body, name="y"), name="x")
        formula = f"fun x y => forall z : {schema.name}, {op.name} x z = {op.name} y z"
    elif kind == "R_ker":
        body = _eq(T, app(op_c, bvar(1)), app(op_c, bvar(0)))
        rel_val = lam(T, lam(T, body, name="y"), name="x")
        formula = f"fun x y => {op.name} x = {op.name} y"
    else:
        raise ValueError(f"Unknown relation kind: {kind}")

    rid = _next_id(db, "MG.PropRel.")
    rel_name = f"MG.PropRel.{rid:04d}"
    res = client.check_decl(define_decl(rel_name, rel_ty, rel_val), commit=True)
    if not res.get("ok") or res.get("used_axioms"):
        return None
    db.record_declaration(
        "def",
        rel_name,
        rel_ty,
        value_ast=rel_val,
        used_axioms=[],
        origin="search",
        dependencies=[(schema.name, "type_uses"), (op.name, "proof_uses")],
    )
    return (rel_name, formula)


def _commit_rel_thm(
    client: KernelClient,
    db: KnowledgeDB,
    ty: Term,
    val: Term,
    deps: list[tuple[str, str]],
) -> str | None:
    tid = _next_id(db, "MG.RelThm.")
    name = f"MG.RelThm.{tid:04d}"
    res = client.check_decl(prove_decl(name, ty, val), commit=True)
    if not res.get("ok") or res.get("used_axioms"):
        return None
    db.record_declaration("theorem", name, ty, value_ast=val, used_axioms=[], origin="search", dependencies=deps)
    return name


def _prove_refl(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    rel_name: str,
    kind: str,
) -> str | None:
    T = const(schema.name)
    R = const(rel_name)
    op_c = const(op.name)
    ty = forall_(T, apps(R, bvar(0), bvar(0)), name="x")

    if kind == "R_cong":
        val = lam(T, lam(T, _refl(T, apps(op_c, bvar(1), bvar(0))), name="z"), name="x")
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    if kind == "R_ker":
        val = lam(T, _refl(T, app(op_c, bvar(0))), name="x")
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    if kind in ("R_ex", "R_exL"):
        side = "right" if kind == "R_ex" else "left"
        id_info = _find_or_prove_identity(client, db, schema, op, ops_map, proved_eqs, side)
        if id_info is None:
            return None
        id_thm_name, e_ctor_name, is_flipped = id_info
        e_c = const(e_ctor_name)
        eq_pf: Term = app(const(id_thm_name), bvar(0))
        if is_flipped:
            lhs_term = apps(op_c, bvar(0), e_c) if kind == "R_ex" else apps(op_c, e_c, bvar(0))
            eq_pf = apps(const(EQ_SYMM_NAME, [1]), T, bvar(0), lhs_term, eq_pf)
        if kind == "R_ex":
            pred = lam(T, _eq(T, apps(op_c, bvar(1), bvar(0)), bvar(1)), name="z")
        else:
            pred = lam(T, _eq(T, apps(op_c, bvar(0), bvar(1)), bvar(1)), name="z")
        val = lam(T, apps(const(EXISTS_INTRO_NAME, [1]), T, pred, e_c, eq_pf), name="x")
        return _commit_rel_thm(
            client,
            db,
            ty,
            val,
            [(schema.name, "type_uses"), (rel_name, "type_uses"), (id_thm_name, "proof_uses")],
        )

    return None


def _prove_symm(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    rel_name: str,
    kind: str,
) -> str | None:
    T = const(schema.name)
    R = const(rel_name)
    op_c = const(op.name)
    ty = forall_(
        T,
        forall_(T, arrow(apps(R, bvar(1), bvar(0)), apps(R, bvar(0), bvar(1))), name="y"),
        name="x",
    )

    if kind == "R_cong":
        val = lam(
            T,
            lam(
                T,
                lam(
                    apps(R, bvar(1), bvar(0)),
                    lam(
                        T,
                        apps(
                            const(EQ_SYMM_NAME, [1]),
                            T,
                            apps(op_c, bvar(3), bvar(0)),
                            apps(op_c, bvar(2), bvar(0)),
                            app(bvar(1), bvar(0)),
                        ),
                        name="z",
                    ),
                    name="h",
                ),
                name="y",
            ),
            name="x",
        )
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    if kind == "R_ker":
        val = lam(
            T,
            lam(
                T,
                lam(
                    apps(R, bvar(1), bvar(0)),
                    apps(const(EQ_SYMM_NAME, [1]), T, app(op_c, bvar(2)), app(op_c, bvar(1)), bvar(0)),
                    name="h",
                ),
                name="y",
            ),
            name="x",
        )
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    return None


def _prove_trans(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    rel_name: str,
    kind: str,
) -> str | None:
    T = const(schema.name)
    R = const(rel_name)
    op_c = const(op.name)
    ty = forall_(
        T,
        forall_(
            T,
            forall_(
                T,
                arrow(apps(R, bvar(2), bvar(1)), arrow(apps(R, bvar(1), bvar(0)), apps(R, bvar(2), bvar(0)))),
                name="z",
            ),
            name="y",
        ),
        name="x",
    )

    if kind == "R_cong":
        val = lam(
            T,
            lam(
                T,
                lam(
                    T,
                    lam(
                        apps(R, bvar(2), bvar(1)),
                        lam(
                            apps(R, bvar(2), bvar(1)),
                            lam(
                                T,
                                apps(
                                    const(EQ_TRANS_NAME, [1]),
                                    T,
                                    apps(op_c, bvar(5), bvar(0)),
                                    apps(op_c, bvar(4), bvar(0)),
                                    apps(op_c, bvar(3), bvar(0)),
                                    app(bvar(2), bvar(0)),
                                    app(bvar(1), bvar(0)),
                                ),
                                name="w",
                            ),
                            name="h2",
                        ),
                        name="h1",
                    ),
                    name="z",
                ),
                name="y",
            ),
            name="x",
        )
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    if kind == "R_ker":
        val = lam(
            T,
            lam(
                T,
                lam(
                    T,
                    lam(
                        apps(R, bvar(2), bvar(1)),
                        lam(
                            apps(R, bvar(2), bvar(1)),
                            apps(
                                const(EQ_TRANS_NAME, [1]),
                                T,
                                app(op_c, bvar(4)),
                                app(op_c, bvar(3)),
                                app(op_c, bvar(2)),
                                bvar(1),
                                bvar(0),
                            ),
                            name="h2",
                        ),
                        name="h1",
                    ),
                    name="z",
                ),
                name="y",
            ),
            name="x",
        )
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    if kind in ("R_ex", "R_exL"):
        assoc_info = _find_or_prove_assoc(client, db, schema, op, ops_map, proved_eqs)
        if assoc_info is None:
            return None
        assoc_thm_name, is_flipped = assoc_info

        if kind == "R_ex":
            # Outer 5 lams: x=4, y=3, z=2, h1=1, h2=0
            pred1 = lam(T, _eq(T, apps(op_c, bvar(5), bvar(0)), bvar(4)), name="k1")
            motive1 = lam(apps(const(EXISTS_NAME, [1]), T, pred1), apps(R, bvar(5), bvar(3)), name="_")
            # Inside branch1: x=6, y=5, z=4, h1=3, h2=2, k1=1, hk1=0
            pred2 = lam(T, _eq(T, apps(op_c, bvar(6), bvar(0)), bvar(5)), name="k2")
            motive2 = lam(apps(const(EXISTS_NAME, [1]), T, pred2), apps(R, bvar(7), bvar(5)), name="_")
            # Inside branch2: x=8, y=7, z=6, h1=5, h2=4, k1=3, hk1=2, k2=1, hk2=0
            t_a = apps(op_c, bvar(8), apps(op_c, bvar(3), bvar(1)))
            t_b = apps(op_c, apps(op_c, bvar(8), bvar(3)), bvar(1))
            t_c = apps(op_c, bvar(7), bvar(1))
            assoc_app = apps(const(assoc_thm_name), bvar(8), bvar(3), bvar(1))
            step1 = assoc_app if is_flipped else apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, assoc_app)
            step2 = apps(
                const(CONGR_ARG_NAME, [1, 1]),
                T,
                T,
                lam(T, apps(op_c, bvar(0), bvar(2)), name="t"),
                apps(op_c, bvar(8), bvar(3)),
                bvar(7),
                bvar(2),
            )
            step12 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, step1, step2)
            step123 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(6), step12, bvar(0))
            pred_goal = lam(T, _eq(T, apps(op_c, bvar(9), bvar(0)), bvar(7)), name="k")
            wit_proof = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_goal, apps(op_c, bvar(3), bvar(1)), step123)
            branch2 = lam(T, lam(_eq(T, apps(op_c, bvar(6), bvar(0)), bvar(5)), wit_proof, name="hk2"), name="k2")
            inner_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred2, motive2, branch2, bvar(2))
            branch1 = lam(T, lam(_eq(T, apps(op_c, bvar(5), bvar(0)), bvar(4)), inner_elim, name="hk1"), name="k1")
            outer_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred1, motive1, branch1, bvar(1))
        else:
            # R_exL: Exists k, f k x = y. Witness for R_exL x z is f k2 k1.
            pred1 = lam(T, _eq(T, apps(op_c, bvar(0), bvar(5)), bvar(4)), name="k1")
            motive1 = lam(apps(const(EXISTS_NAME, [1]), T, pred1), apps(R, bvar(5), bvar(3)), name="_")
            pred2 = lam(T, _eq(T, apps(op_c, bvar(0), bvar(6)), bvar(5)), name="k2")
            motive2 = lam(apps(const(EXISTS_NAME, [1]), T, pred2), apps(R, bvar(7), bvar(5)), name="_")
            t_a = apps(op_c, apps(op_c, bvar(1), bvar(3)), bvar(8))
            t_b = apps(op_c, bvar(1), apps(op_c, bvar(3), bvar(8)))
            t_c = apps(op_c, bvar(1), bvar(7))
            assoc_app = apps(const(assoc_thm_name), bvar(1), bvar(3), bvar(8))
            step1 = apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, assoc_app) if is_flipped else assoc_app
            step2 = apps(
                const(CONGR_ARG_NAME, [1, 1]),
                T,
                T,
                lam(T, apps(op_c, bvar(2), bvar(0)), name="t"),
                apps(op_c, bvar(3), bvar(8)),
                bvar(7),
                bvar(2),
            )
            step12 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, step1, step2)
            step123 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(6), step12, bvar(0))
            pred_goal = lam(T, _eq(T, apps(op_c, bvar(0), bvar(9)), bvar(7)), name="k")
            wit_proof = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_goal, apps(op_c, bvar(1), bvar(3)), step123)
            branch2 = lam(T, lam(_eq(T, apps(op_c, bvar(0), bvar(6)), bvar(5)), wit_proof, name="hk2"), name="k2")
            inner_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred2, motive2, branch2, bvar(2))
            branch1 = lam(T, lam(_eq(T, apps(op_c, bvar(0), bvar(5)), bvar(4)), inner_elim, name="hk1"), name="k1")
            outer_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred1, motive1, branch1, bvar(1))

        val = lam(
            T,
            lam(
                T,
                lam(
                    T,
                    lam(
                        apps(R, bvar(2), bvar(1)),
                        lam(apps(R, bvar(2), bvar(1)), outer_elim, name="h2"),
                        name="h1",
                    ),
                    name="z",
                ),
                name="y",
            ),
            name="x",
        )
        return _commit_rel_thm(
            client,
            db,
            ty,
            val,
            [(schema.name, "type_uses"), (rel_name, "type_uses"), (assoc_thm_name, "proof_uses")],
        )

    return None


def _prove_compat(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    rel_name: str,
    kind: str,
) -> str | None:
    T = const(schema.name)
    R = const(rel_name)
    op_c = const(op.name)

    if kind == "R_cong":
        ty = forall_(
            T,
            forall_(
                T,
                forall_(
                    T,
                    arrow(
                        apps(R, bvar(2), bvar(1)),
                        _eq(T, apps(op_c, bvar(2), bvar(0)), apps(op_c, bvar(1), bvar(0))),
                    ),
                    name="z",
                ),
                name="y",
            ),
            name="x",
        )
        val = lam(
            T,
            lam(
                T,
                lam(
                    T,
                    lam(apps(R, bvar(2), bvar(1)), app(bvar(0), bvar(1)), name="h"),
                    name="z",
                ),
                name="y",
            ),
            name="x",
        )
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    if kind == "R_ker":
        ty = forall_(
            T,
            forall_(
                T,
                arrow(apps(R, bvar(1), bvar(0)), _eq(T, app(op_c, bvar(1)), app(op_c, bvar(0)))),
                name="y",
            ),
            name="x",
        )
        val = lam(
            T,
            lam(
                T,
                lam(apps(R, bvar(1), bvar(0)), bvar(0), name="h"),
                name="y",
            ),
            name="x",
        )
        return _commit_rel_thm(client, db, ty, val, [(schema.name, "type_uses"), (rel_name, "type_uses")])

    return None


# ---------------------------------------------------------------------------
# Public API: discover & classify Prop relations on a schema
# ---------------------------------------------------------------------------


def discover_prop_relations(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    proved_eqs: list[ProvedEquation],
    *,
    include_unary_kernel: bool = True,
) -> list[DiscoveredRelation]:
    """Generate `R : T -> T -> Prop` relations from discovered ops, test on finite samples,
    prove structural laws in Lean F1, and classify into preorders / equivalences."""
    ensure_f1_eq_helpers(client, db)
    ops_map = {o.name: o for o in ops}
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
    witness_pool = enumerate_closed_samples(schema, max_depth=3, max_samples=10)
    mutable_eqs = list(proved_eqs)

    discovered: list[DiscoveredRelation] = []

    for op in ops:
        if op.arity == 2:
            kinds = ("R_ex", "R_exL", "R_cong")
        elif op.arity == 1 and include_unary_kernel:
            kinds = ("R_ker",)
        else:
            continue

        for kind in kinds:
            stats = _sample_test_relation(kind, op, ops_map, samples, witness_pool)
            defined = _define_prop_relation(client, db, schema, op, kind)
            if defined is None:
                continue
            rel_name, formula = defined

            refl_thm = _prove_refl(client, db, schema, op, ops_map, mutable_eqs, rel_name, kind) if stats["empirical_refl"] else None
            symm_thm = _prove_symm(client, db, schema, op, rel_name, kind) if stats["empirical_symm"] else None
            trans_thm = _prove_trans(client, db, schema, op, ops_map, mutable_eqs, rel_name, kind) if stats["empirical_trans"] else None
            compat_thm = _prove_compat(client, db, schema, op, rel_name, kind)

            if refl_thm and symm_thm and trans_thm:
                classification = "equivalence"
            elif refl_thm and trans_thm:
                classification = "preorder"
            elif refl_thm:
                classification = "reflexive"
            elif trans_thm:
                classification = "transitive"
            else:
                classification = "other"

            discovered.append(
                DiscoveredRelation(
                    name=rel_name,
                    kind=kind,
                    schema_name=schema.name,
                    op_name=op.name,
                    formula=formula,
                    sample_stats=stats,
                    refl_thm=refl_thm,
                    symm_thm=symm_thm,
                    trans_thm=trans_thm,
                    compat_thm=compat_thm,
                    classification=classification,
                    used_axioms=[],
                )
            )

    return discovered
