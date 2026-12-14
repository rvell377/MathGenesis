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
    shift_bvars,
)
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    SymTerm,
    _build_eq_goal_ast,
    _sym_reduce,
    _sym_size,
    _sym_subst,
    _sym_to_ast,
    _sym_vars,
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
    EQ_REC_NAME,
    EQ_REFL_NAME,
    EQ_SYMM_NAME,
    EQ_TRANS_NAME,
)

TRUE_NAME = "MG.F1.True"
TRUE_INTRO_NAME = "MG.F1.True.intro"
FALSE_NAME = "MG.F1.False"
FALSE_REC_NAME = "MG.F1.False.rec"
AND_NAME = "MG.F1.And"
AND_INTRO_NAME = "MG.F1.And.intro"
AND_REC_NAME = "MG.F1.And.rec"
NOT_NAME = "MG.F1.Not"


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
    kind: str  # legacy: "R_ex"|"R_exL"|"R_cong"|"R_ker"; general: "eq"|"exists"|"forall"|"not"|"and"
    schema_name: str
    op_name: str
    formula: str
    sample_stats: dict[str, Any] = field(default_factory=dict)
    refl_thm: str | None = None
    symm_thm: str | None = None
    trans_thm: str | None = None
    antisymm_thm: str | None = None
    not_symm_thm: str | None = None
    not_symm_witness: tuple[str, str] | None = None
    compat_thm: str | None = None
    classification: str = "other"
    used_axioms: list[str] = field(default_factory=list)
    is_template_free: bool = False

    @property
    def is_preorder(self) -> bool:
        return self.refl_thm is not None and self.trans_thm is not None

    @property
    def is_equivalence(self) -> bool:
        return self.refl_thm is not None and self.symm_thm is not None and self.trans_thm is not None

    @property
    def is_partial_order(self) -> bool:
        return self.refl_thm is not None and self.trans_thm is not None and self.antisymm_thm is not None

    @property
    def is_non_symmetric_preorder(self) -> bool:
        return self.refl_thm is not None and self.trans_thm is not None and self.not_symm_thm is not None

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
            "antisymm_thm": self.antisymm_thm,
            "not_symm_thm": self.not_symm_thm,
            "not_symm_witness": list(self.not_symm_witness) if self.not_symm_witness else None,
            "compat_thm": self.compat_thm,
            "is_preorder": self.is_preorder,
            "is_equivalence": self.is_equivalence,
            "is_partial_order": self.is_partial_order,
            "is_non_symmetric_preorder": self.is_non_symmetric_preorder,
            "classification": self.classification,
            "used_axioms": self.used_axioms,
            "is_template_free": self.is_template_free,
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


# ===========================================================================
# v4.1 True Template-Free General `Prop` Relation Grammar (§2.1)
# & Explicit Lean-Verified Non-Symmetry Refutation (§8)
# ===========================================================================

# PropFormula representation (free variables subset of {"x", "y"}):
#   ("eq", lhs_sym, rhs_sym)             -> MG.F1.Eq T lhs rhs
#   ("exists", "z", lhs_sym, rhs_sym)    -> MG.F1.Exists T (fun z => Eq T lhs rhs)
#   ("forall", "z", lhs_sym, rhs_sym)    -> forall z : T, Eq T lhs rhs
#   ("not", sub_formula)                 -> MG.F1.Not sub
#   ("and", left_formula, right_formula) -> MG.F1.And left right
#   Depth-2 relational combinators (grammar_depth >= 2):
#   ("exists_and", var, f1, f2)          -> MG.F1.Exists T (fun var => MG.F1.And f1 f2)
#   ("forall_imp", var, f1, f2)          -> forall var : T, f1 -> f2
PropFormula = tuple[Any, ...]


def _sym_ops(term: SymTerm) -> set[str]:
    tag = term[0]
    if tag == "var":
        return set()
    if tag == "ctor":
        out: set[str] = set()
        for a in term[2]:
            out |= _sym_ops(a)
        return out
    if tag == "op":
        out = {term[1]}
        for a in term[2]:
            out |= _sym_ops(a)
        return out
    return set()


def _sym_to_str(term: SymTerm, schema: InfiniteSchema) -> str:
    tag = term[0]
    if tag == "var":
        return term[1]
    if tag == "ctor":
        cname = f"c{term[1]}"
        if not term[2]:
            return cname
        args = " ".join(_sym_to_str(a, schema) for a in term[2])
        return f"({cname} {args})"
    if tag == "op":
        args = " ".join(_sym_to_str(a, schema) for a in term[2])
        return f"({term[1]} {args})"
    return str(term)


def prop_formula_free_vars(formula: PropFormula) -> set[str]:
    head = formula[0]
    if head == "eq":
        return _sym_vars(formula[1]) | _sym_vars(formula[2])
    if head in ("exists", "forall"):
        return (_sym_vars(formula[2]) | _sym_vars(formula[3])) - {formula[1]}
    if head == "not":
        return prop_formula_free_vars(formula[1])
    if head == "and":
        return prop_formula_free_vars(formula[1]) | prop_formula_free_vars(formula[2])
    if head in ("exists_and", "forall_imp"):
        return (prop_formula_free_vars(formula[2]) | prop_formula_free_vars(formula[3])) - {formula[1]}
    raise ValueError(f"Unknown PropFormula head: {head}")


def prop_formula_ops(formula: PropFormula) -> set[str]:
    head = formula[0]
    if head == "eq":
        return _sym_ops(formula[1]) | _sym_ops(formula[2])
    if head in ("exists", "forall"):
        return _sym_ops(formula[2]) | _sym_ops(formula[3])
    if head == "not":
        return prop_formula_ops(formula[1])
    if head == "and":
        return prop_formula_ops(formula[1]) | prop_formula_ops(formula[2])
    if head in ("exists_and", "forall_imp"):
        return prop_formula_ops(formula[2]) | prop_formula_ops(formula[3])
    raise ValueError(f"Unknown PropFormula head: {head}")


def prop_formula_size(formula: PropFormula) -> int:
    head = formula[0]
    if head == "eq":
        return 1 + _sym_size(formula[1]) + _sym_size(formula[2])
    if head in ("exists", "forall"):
        return 2 + _sym_size(formula[2]) + _sym_size(formula[3])
    if head == "not":
        return 1 + prop_formula_size(formula[1])
    if head == "and":
        return 1 + prop_formula_size(formula[1]) + prop_formula_size(formula[2])
    if head in ("exists_and", "forall_imp"):
        return 2 + prop_formula_size(formula[2]) + prop_formula_size(formula[3])
    raise ValueError(f"Unknown PropFormula head: {head}")


def _prop_formula_subst(formula: PropFormula, env: dict[str, SymTerm]) -> PropFormula:
    """Substitute free variables according to ``env``, respecting bound quantifiers."""
    head = formula[0]
    if head == "eq":
        return ("eq", _sym_subst(formula[1], env), _sym_subst(formula[2], env))
    if head in ("exists", "forall"):
        var = formula[1]
        env_inner = {k: v for k, v in env.items() if k != var}
        return (head, var, _sym_subst(formula[2], env_inner), _sym_subst(formula[3], env_inner))
    if head == "not":
        return ("not", _prop_formula_subst(formula[1], env))
    if head == "and":
        return ("and", _prop_formula_subst(formula[1], env), _prop_formula_subst(formula[2], env))
    if head in ("exists_and", "forall_imp"):
        var = formula[1]
        env_inner = {k: v for k, v in env.items() if k != var}
        return (head, var, _prop_formula_subst(formula[2], env_inner), _prop_formula_subst(formula[3], env_inner))
    raise ValueError(f"Unknown PropFormula head: {head}")


def prop_formula_subst_xy(formula: PropFormula, x_sym: SymTerm, y_sym: SymTerm) -> PropFormula:
    """Substitute free variables ``x`` and ``y`` in ``formula``."""
    return _prop_formula_subst(formula, {"x": x_sym, "y": y_sym})


def prop_formula_swap_xy(formula: PropFormula) -> PropFormula:
    """Return ``formula(y, x)``."""
    return prop_formula_subst_xy(formula, ("var", "y"), ("var", "x"))


def _prop_body_to_str(formula: PropFormula, schema: InfiniteSchema) -> str:
    head = formula[0]
    if head == "eq":
        return f"{_sym_to_str(formula[1], schema)} = {_sym_to_str(formula[2], schema)}"
    if head == "exists":
        return f"Exists {schema.name} (fun {formula[1]} => {_sym_to_str(formula[2], schema)} = {_sym_to_str(formula[3], schema)})"
    if head == "forall":
        return f"forall {formula[1]} : {schema.name}, {_sym_to_str(formula[2], schema)} = {_sym_to_str(formula[3], schema)}"
    if head == "not":
        return f"Not ({_prop_body_to_str(formula[1], schema)})"
    if head == "and":
        return f"And ({_prop_body_to_str(formula[1], schema)}) ({_prop_body_to_str(formula[2], schema)})"
    if head == "exists_and":
        return (
            f"Exists {schema.name} (fun {formula[1]} => "
            f"And ({_prop_body_to_str(formula[2], schema)}) ({_prop_body_to_str(formula[3], schema)}))"
        )
    if head == "forall_imp":
        return (
            f"forall {formula[1]} : {schema.name}, "
            f"({_prop_body_to_str(formula[2], schema)}) -> ({_prop_body_to_str(formula[3], schema)})"
        )
    raise ValueError(f"Unknown PropFormula head: {head}")


def prop_formula_to_str(formula: PropFormula, schema: InfiniteSchema) -> str:
    return f"fun x y => {_prop_body_to_str(formula, schema)}"


def prop_formula_to_ast(
    formula: PropFormula,
    schema: InfiniteSchema,
    var_to_bvar: dict[str, int],
) -> Term:
    """Translate any ``PropFormula`` into a Lean 4 Foundation-1 Core Term AST."""
    T = const(schema.name)
    head = formula[0]
    if head == "eq":
        return _eq(T, _sym_to_ast(formula[1], schema, var_to_bvar), _sym_to_ast(formula[2], schema, var_to_bvar))
    if head == "exists":
        var = formula[1]
        inner_map = {k: v + 1 for k, v in var_to_bvar.items()}
        inner_map[var] = 0
        pred = lam(
            T,
            _eq(T, _sym_to_ast(formula[2], schema, inner_map), _sym_to_ast(formula[3], schema, inner_map)),
            name=var,
        )
        return apps(const(EXISTS_NAME, [1]), T, pred)
    if head == "forall":
        var = formula[1]
        inner_map = {k: v + 1 for k, v in var_to_bvar.items()}
        inner_map[var] = 0
        return forall_(
            T,
            _eq(T, _sym_to_ast(formula[2], schema, inner_map), _sym_to_ast(formula[3], schema, inner_map)),
            name=var,
        )
    if head == "not":
        return app(const(NOT_NAME), prop_formula_to_ast(formula[1], schema, var_to_bvar))
    if head == "and":
        return apps(
            const(AND_NAME),
            prop_formula_to_ast(formula[1], schema, var_to_bvar),
            prop_formula_to_ast(formula[2], schema, var_to_bvar),
        )
    if head == "exists_and":
        var = formula[1]
        inner_map = {k: v + 1 for k, v in var_to_bvar.items()}
        inner_map[var] = 0
        pred = lam(
            T,
            apps(
                const(AND_NAME),
                prop_formula_to_ast(formula[2], schema, inner_map),
                prop_formula_to_ast(formula[3], schema, inner_map),
            ),
            name=var,
        )
        return apps(const(EXISTS_NAME, [1]), T, pred)
    if head == "forall_imp":
        var = formula[1]
        inner_map = {k: v + 1 for k, v in var_to_bvar.items()}
        inner_map[var] = 0
        return forall_(
            T,
            arrow(
                prop_formula_to_ast(formula[2], schema, inner_map),
                prop_formula_to_ast(formula[3], schema, inner_map),
            ),
            name=var,
        )
    raise ValueError(f"Unknown PropFormula head: {head}")


def eval_prop_formula(
    formula: PropFormula,
    x: SymTerm,
    y: SymTerm,
    ops_map: dict[str, RecursiveOp],
    samples: list[SymTerm],
    witness_pool: list[SymTerm],
    *,
    env: dict[str, SymTerm] | None = None,
) -> bool:
    """Evaluate ``formula(x, y)`` empirically on finite samples / witness pool."""
    cur_env = {"x": x, "y": y} if env is None else env
    head = formula[0]
    if head == "eq":
        return _sym_reduce(_sym_subst(formula[1], cur_env), ops_map) == _sym_reduce(
            _sym_subst(formula[2], cur_env), ops_map
        )
    if head == "exists":
        var = formula[1]
        lhs, rhs = formula[2], formula[3]
        for z in witness_pool:
            env_z = {**cur_env, var: z}
            if _sym_reduce(_sym_subst(lhs, env_z), ops_map) == _sym_reduce(_sym_subst(rhs, env_z), ops_map):
                return True
        return False
    if head == "forall":
        var = formula[1]
        lhs, rhs = formula[2], formula[3]
        for z in samples:
            env_z = {**cur_env, var: z}
            if _sym_reduce(_sym_subst(lhs, env_z), ops_map) != _sym_reduce(_sym_subst(rhs, env_z), ops_map):
                return False
        return True
    if head == "not":
        return not eval_prop_formula(formula[1], x, y, ops_map, samples, witness_pool, env=cur_env)
    if head == "and":
        return eval_prop_formula(formula[1], x, y, ops_map, samples, witness_pool, env=cur_env) and eval_prop_formula(
            formula[2], x, y, ops_map, samples, witness_pool, env=cur_env
        )
    if head == "exists_and":
        var, f1, f2 = formula[1], formula[2], formula[3]
        for w in witness_pool:
            env_w = {**cur_env, var: w}
            if eval_prop_formula(f1, x, y, ops_map, samples, witness_pool, env=env_w) and eval_prop_formula(
                f2, x, y, ops_map, samples, witness_pool, env=env_w
            ):
                return True
        return False
    if head == "forall_imp":
        var, f1, f2 = formula[1], formula[2], formula[3]
        for w in samples:
            env_w = {**cur_env, var: w}
            if eval_prop_formula(f1, x, y, ops_map, samples, witness_pool, env=env_w) and not eval_prop_formula(
                f2, x, y, ops_map, samples, witness_pool, env=env_w
            ):
                return False
        return True
    raise ValueError(f"Unknown PropFormula head: {head}")


def _enumerate_terms_for_op(
    schema: InfiniteSchema,
    op: RecursiveOp,
    var_names: tuple[str, ...],
    *,
    max_term_size: int = 4,
    include_base_ctors: bool = True,
) -> list[SymTerm]:
    """Bottom-up enumerate small ``T``-typed terms up to ``max_term_size`` from ``var_names`` + ``op``."""
    by_size: dict[int, list[SymTerm]] = {s: [] for s in range(1, max_term_size + 1)}
    seen: set[SymTerm] = set()

    def _add(sz: int, t: SymTerm) -> None:
        if sz <= max_term_size and t not in seen:
            seen.add(t)
            by_size[sz].append(t)

    for v in var_names:
        _add(1, ("var", v))
    if include_base_ctors:
        for c_idx, ar in enumerate(schema.arity_sig):
            if ar == 0:
                _add(1, ("ctor", c_idx, ()))

    for sz in range(2, max_term_size + 1):
        if op.arity == 1:
            for a in by_size[sz - 1]:
                _add(sz, ("op", op.name, (a,)))
        elif op.arity == 2:
            for s1 in range(1, sz - 1):
                s2 = sz - 1 - s1
                if s2 < 1:
                    continue
                for a in by_size[s1]:
                    for b in by_size[s2]:
                        _add(sz, ("op", op.name, (a, b)))

    out: list[SymTerm] = []
    for sz in range(1, max_term_size + 1):
        out.extend(by_size[sz])
    return out


def enumerate_general_prop_relations(
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    *,
    max_term_size: int = 4,
    include_base_ctors: bool = True,
    include_not: bool = True,
    include_and: bool = True,
    max_bool_base: int = 12,
    grammar_depth: int = 1,
    max_depth2_base: int = 6,
    samples: list[SymTerm] | None = None,
    witness_pool: list[SymTerm] | None = None,
) -> tuple[list[tuple[PropFormula, dict[str, Any]]], dict[str, Any]]:
    """True template-free bottom-up enumerator of ``Prop``-valued binary relations ``P(x, y)``.

    ZERO hardcoded ``R_ex``, ``R_exL``, ``R_cong``, or ``R_ker`` templates.
    Enumerates:
      - Unquantified ``Eq T t1 t2`` over ``{x, y}`` (+ 0-ary ctors) up to ``max_term_size``
      - Existential ``Exists T (fun z => Eq T t1 t2)`` over ``{x, y, z}`` up to ``max_term_size``
      - Universal ``forall z : T, Eq T t1 t2`` over ``{x, y, z}`` up to ``max_term_size``
      - Depth-1 boolean ``Not P`` and ``And P Q`` over surviving base relations
      - When ``grammar_depth >= 2``: depth-2 relational combinators:
        * Relational composition ``Exists w, P(x, w) /\\ Q(w, y)`` (including transitive square ``P ∘ P``)
        * Existential-conjunction joinability/meetability ``Exists w, P(x, w) /\\ P(y, w)`` and ``Exists w, P(w, x) /\\ P(w, y)``
        * Universal-implication specialization ``forall w, P(x, w) -> P(y, w)`` and ``forall w, P(w, x) -> P(w, y)``
    Deduplicates observationally identical relations on ``S x S`` and discards trivial
    relations (always True, always False, or identical to ``Eq T x y``).
    """
    ops_map = {o.name: o for o in ops}
    if samples is None:
        samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
    if witness_pool is None:
        witness_pool = enumerate_closed_samples(schema, max_depth=4, max_samples=20)

    eq_bits = tuple(x == y for x in samples for y in samples)

    raw_base_candidates: list[PropFormula] = []
    seen_formula_keys: set[PropFormula] = set()

    def _push_base(f: PropFormula) -> None:
        if f not in seen_formula_keys:
            seen_formula_keys.add(f)
            raw_base_candidates.append(f)

    for op in ops:
        # 1. Unquantified atomic equations over {x, y}
        terms_xy = _enumerate_terms_for_op(
            schema, op, ("x", "y"), max_term_size=max_term_size, include_base_ctors=include_base_ctors
        )
        n_xy = len(terms_xy)
        for i in range(n_xy):
            t1 = terms_xy[i]
            v1 = _sym_vars(t1)
            o1 = _sym_ops(t1)
            for j in range(i + 1, n_xy):
                t2 = terms_xy[j]
                if not (o1 or _sym_ops(t2)):
                    continue
                if not ({"x", "y"} <= (v1 | _sym_vars(t2))):
                    continue
                _push_base(("eq", t1, t2))

        # 2. Quantified (Exists / forall) atomic equations over {x, y, z}
        #    (for binary ops, or unary ops if needed; cap size for ternary vars at min(max_term_size, 3) for binary)
        q_size = min(max_term_size, 3)
        terms_xyz = _enumerate_terms_for_op(
            schema, op, ("x", "y", "z"), max_term_size=q_size, include_base_ctors=False
        )
        n_xyz = len(terms_xyz)
        for i in range(n_xyz):
            t1 = terms_xyz[i]
            v1 = _sym_vars(t1)
            o1 = _sym_ops(t1)
            for j in range(i + 1, n_xyz):
                t2 = terms_xyz[j]
                if not (o1 or _sym_ops(t2)):
                    continue
                if not ({"x", "y", "z"} <= (v1 | _sym_vars(t2))):
                    continue
                _push_base(("exists", "z", t1, t2))
                _push_base(("forall", "z", t1, t2))

    # Sort base candidates by formula size, preferring stronger universal (forall) over existential (exists) on ties
    head_rank = {"eq": 0, "forall": 1, "exists": 2, "not": 3, "and": 4}
    raw_base_candidates.sort(key=lambda f: (prop_formula_size(f), head_rank.get(f[0], 9), repr(f)))

    total_enumerated = 0
    trivial_discarded = 0
    obs_dups_discarded = 0
    seen_bits: dict[tuple[bool, ...], PropFormula] = {}
    survivors: list[tuple[PropFormula, dict[str, Any]]] = []
    base_survivors: list[PropFormula] = []

    def _compute_stats(f: PropFormula, bits: tuple[bool, ...]) -> dict[str, Any]:
        n_s = len(samples)
        rel_pairs: set[tuple[SymTerm, SymTerm]] = set()
        idx = 0
        for sx in samples:
            for sy in samples:
                if bits[idx]:
                    rel_pairs.add((sx, sy))
                idx += 1
        emp_refl = all((x, x) in rel_pairs for x in samples)
        asym_pairs: list[tuple[SymTerm, SymTerm]] = [
            (x, y) for (x, y) in rel_pairs if (y, x) not in rel_pairs
        ]
        asym_pairs.sort(key=lambda p: (_sym_size(p[0]) + _sym_size(p[1]), repr(p)))
        emp_symm = len(asym_pairs) == 0
        emp_antisymm = all(x == y for (x, y) in rel_pairs if (y, x) in rel_pairs)
        emp_trans = True
        for x, y in rel_pairs:
            for z in samples:
                if (y, z) in rel_pairs and (x, z) not in rel_pairs:
                    emp_trans = False
                    break
            if not emp_trans:
                break
        return {
            "num_samples": n_s,
            "pairs_holding": len(rel_pairs),
            "total_pairs": n_s * n_s,
            "empirical_refl": emp_refl,
            "empirical_symm": emp_symm,
            "empirical_trans": emp_trans,
            "empirical_antisymm": emp_antisymm,
            "asym_counterexamples": asym_pairs[:8],
            "formula_size": prop_formula_size(f),
            "formula_head": f[0],
        }

    def _eval_and_register(f: PropFormula, *, is_base: bool) -> bool:
        nonlocal total_enumerated, trivial_discarded, obs_dups_discarded
        total_enumerated += 1
        bits = tuple(
            eval_prop_formula(f, x, y, ops_map, samples, witness_pool)
            for x in samples
            for y in samples
        )
        if all(bits) or not any(bits) or bits == eq_bits:
            trivial_discarded += 1
            return False
        if bits in seen_bits:
            obs_dups_discarded += 1
            return False
        seen_bits[bits] = f
        stats = _compute_stats(f, bits)
        survivors.append((f, stats))
        if is_base:
            base_survivors.append(f)
        return True

    for f in raw_base_candidates:
        _eval_and_register(f, is_base=True)

    # 3. Depth-1 boolean connectives (Not, And) over surviving base formulas
    bool_pool = base_survivors[:max_bool_base]
    if include_not:
        for p in bool_pool:
            _eval_and_register(("not", p), is_base=False)
    if include_and:
        for i in range(len(bool_pool)):
            for j in range(i + 1, len(bool_pool)):
                _eval_and_register(("and", bool_pool[i], bool_pool[j]), is_base=False)

    # 4. Controlled Depth-2 relational combinators (when grammar_depth >= 2)
    d2_enumerated = 0
    d2_survivors = 0
    if grammar_depth >= 2:
        d2_pool = base_survivors[:max_depth2_base]
        d2_comp_pool = d2_pool[: min(len(d2_pool), 5)]
        vw: SymTerm = ("var", "w")
        vx: SymTerm = ("var", "x")
        vy: SymTerm = ("var", "y")

        def _push_d2(f: PropFormula) -> None:
            nonlocal d2_enumerated, d2_survivors
            if f in seen_formula_keys:
                return
            seen_formula_keys.add(f)
            d2_enumerated += 1
            if _eval_and_register(f, is_base=False):
                d2_survivors += 1

        # 4a. Transitive squares P ∘ P: Exists w, P(x, w) /\ P(w, y)
        for p in d2_pool:
            p_xw = prop_formula_subst_xy(p, vx, vw)
            p_wy = prop_formula_subst_xy(p, vw, vy)
            _push_d2(("exists_and", "w", p_xw, p_wy))

        # 4b. Relational composition P ∘ Q (P != Q): Exists w, P(x, w) /\ Q(w, y)
        for i, p in enumerate(d2_comp_pool):
            p_xw = prop_formula_subst_xy(p, vx, vw)
            for j, q in enumerate(d2_comp_pool):
                if i == j:
                    continue
                q_wy = prop_formula_subst_xy(q, vw, vy)
                _push_d2(("exists_and", "w", p_xw, q_wy))

        # 4c. Existential-conjunction joinability / meetability:
        #     Exists w, P(x, w) /\ P(y, w)  and  Exists w, P(w, x) /\ P(w, y)
        for p in d2_pool:
            _push_d2(("exists_and", "w", prop_formula_subst_xy(p, vx, vw), prop_formula_subst_xy(p, vy, vw)))
            _push_d2(("exists_and", "w", prop_formula_subst_xy(p, vw, vx), prop_formula_subst_xy(p, vw, vy)))

        # 4d. Universal-implication specialization preorders:
        #     forall w, P(x, w) -> P(y, w)  and  forall w, P(w, x) -> P(w, y)
        for p in d2_pool:
            _push_d2(("forall_imp", "w", prop_formula_subst_xy(p, vx, vw), prop_formula_subst_xy(p, vy, vw)))
            _push_d2(("forall_imp", "w", prop_formula_subst_xy(p, vw, vx), prop_formula_subst_xy(p, vw, vy)))

    head_counts: dict[str, int] = {"eq": 0, "exists": 0, "forall": 0, "not": 0, "and": 0}
    if grammar_depth >= 2:
        head_counts["exists_and"] = 0
        head_counts["forall_imp"] = 0
    for f, _ in survivors:
        head_counts[f[0]] = head_counts.get(f[0], 0) + 1

    enum_stats = {
        "grammar_depth": grammar_depth,
        "total_candidates_enumerated": total_enumerated,
        "trivial_discarded": trivial_discarded,
        "observational_duplicates_discarded": obs_dups_discarded,
        "non_trivial_survivors": len(survivors),
        "survivors_by_head": head_counts,
        "depth2_candidates_enumerated": d2_enumerated,
        "depth2_survivors": d2_survivors,
    }
    return survivors, enum_stats


# ---------------------------------------------------------------------------
# Explicit Lean F1 Constructor Discriminator & NotSymm Refuter (§8 Fix)
# ---------------------------------------------------------------------------


def _find_structural_clash(t1: SymTerm, t2: SymTerm) -> tuple[list[tuple[int, int, int]], int] | None:
    """Find a constructor path where ``t1`` and ``t2`` have distinct head constructors.

    Returns ``(path, t1_leaf_ctor_idx)`` where ``path`` is a list of
    ``(ctor_idx, arity, child_idx)`` steps from the root down to the mismatch.
    Works for BOTH closed ground terms and open terms with free variables.
    """
    if t1[0] == "ctor" and t2[0] == "ctor":
        if t1[1] != t2[1]:
            return ([], t1[1])
        ar = len(t1[2])
        for r in range(ar):
            sub = _find_structural_clash(t1[2][r], t2[2][r])
            if sub is not None:
                sub_path, leaf_ctor = sub
                return ([(t1[1], ar, r)] + sub_path, leaf_ctor)
    return None


def _build_path_discriminator(
    schema: InfiniteSchema,
    path: list[tuple[int, int, int]],
    target_ctor_idx: int,
) -> Term:
    """Build a closed ``D : T -> Prop`` via ``T.rec.{1}`` that reduces definitionally
    to ``MG.F1.True`` on ``t1`` and ``MG.F1.False`` on ``t2`` along ``path``."""
    T = const(schema.name)
    motive = lam(T, PROP, name="_")

    if not path:
        branches: list[Term] = []
        for c_idx, ar in enumerate(schema.arity_sig):
            body: Term = const(TRUE_NAME) if c_idx == target_ctor_idx else const(FALSE_NAME)
            for _ in range(ar):
                body = lam(PROP, body, name="ih")
            for _ in range(ar):
                body = lam(T, body, name="x")
            branches.append(body)
        return lam(T, apps(const(schema.rec_name, [1]), motive, *branches, bvar(0)), name="u")

    step_ctor, _step_ar, child_r = path[0]
    d_rest = _build_path_discriminator(schema, path[1:], target_ctor_idx)
    branches = []
    for c_idx, ar in enumerate(schema.arity_sig):
        if c_idx == step_ctor:
            # Inside ar T-lams followed by ar PROP-lams: x_r is at bvar(2*ar - 1 - r)
            body = app(d_rest, bvar(2 * ar - 1 - child_r))
        else:
            body = const(FALSE_NAME)
        for _ in range(ar):
            body = lam(PROP, body, name="ih")
        for _ in range(ar):
            body = lam(T, body, name="x")
        branches.append(body)
    return lam(T, apps(const(schema.rec_name, [1]), motive, *branches, bvar(0)), name="u")


def _build_neq_proof(
    schema: InfiniteSchema,
    t1_nf: SymTerm,
    t2_nf: SymTerm,
    t1_ast: Term,
    t2_ast: Term,
) -> Term | None:
    """Build ``Eq T t1_ast t2_ast -> MG.F1.False`` in pure zero-axiom F1."""
    clash = _find_structural_clash(t1_nf, t2_nf)
    if clash is None:
        return None
    path, leaf_ctor = clash
    disc = _build_path_discriminator(schema, path, leaf_ctor)
    T = const(schema.name)
    t1_s = shift_bvars(t1_ast, 1, 0)
    t2_s = shift_bvars(t2_ast, 1, 0)
    # Inside lam (h : Eq T t1 t2):
    # motive : (u : T) -> Eq T t1_s u -> Prop := fun u _ => disc u
    motive = lam(
        T,
        lam(_eq(T, shift_bvars(t1_s, 1, 0), bvar(0)), app(disc, bvar(1)), name="_"),
        name="u",
    )
    body = apps(const(EQ_REC_NAME, [0, 1]), T, t1_s, motive, const(TRUE_INTRO_NAME), t2_s, bvar(0))
    return lam(_eq(T, t1_ast, t2_ast), body, name="h")


def _prove_ground_formula(
    schema: InfiniteSchema,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    formula: PropFormula,
    a_sym: SymTerm,
    b_sym: SymTerm,
    samples: list[SymTerm],
    witness_pool: list[SymTerm],
) -> Term | None:
    """Construct a closed F1 proof term of ``[[formula]](a, b)``."""
    T = const(schema.name)
    head = formula[0]
    sub_f = prop_formula_subst_xy(formula, a_sym, b_sym)

    if head == "eq":
        lhs_s, rhs_s = sub_f[1], sub_f[2]
        if _sym_reduce(lhs_s, ops_map) != _sym_reduce(rhs_s, ops_map):
            return None
        return _refl(T, _sym_to_ast(lhs_s, schema, {}))

    if head == "exists":
        var, lhs_s, rhs_s = sub_f[1], sub_f[2], sub_f[3]
        for w in witness_pool:
            l_w = _sym_subst(lhs_s, {var: w})
            r_w = _sym_subst(rhs_s, {var: w})
            if _sym_reduce(l_w, ops_map) == _sym_reduce(r_w, ops_map):
                pred = lam(
                    T,
                    _eq(T, _sym_to_ast(lhs_s, schema, {var: 0}), _sym_to_ast(rhs_s, schema, {var: 0})),
                    name=var,
                )
                w_ast = _sym_to_ast(w, schema, {})
                eq_pf = _refl(T, _sym_to_ast(l_w, schema, {}))
                return apps(const(EXISTS_INTRO_NAME, [1]), T, pred, w_ast, eq_pf)
        return None

    if head == "forall":
        var, lhs_s, rhs_s = sub_f[1], sub_f[2], sub_f[3]
        lhs_v0 = _sym_subst(lhs_s, {var: ("var", "v0")})
        rhs_v0 = _sym_subst(rhs_s, {var: ("var", "v0")})
        pf, _ = prove_equation_by_induction(schema, ops_map, 1, lhs_v0, rhs_v0, proved_eqs, allow_induction=True)
        return pf

    if head == "not":
        return _prove_not_ground_formula(schema, ops_map, proved_eqs, formula[1], a_sym, b_sym, samples, witness_pool)

    if head == "and":
        pf_l = _prove_ground_formula(schema, ops_map, proved_eqs, formula[1], a_sym, b_sym, samples, witness_pool)
        pf_r = _prove_ground_formula(schema, ops_map, proved_eqs, formula[2], a_sym, b_sym, samples, witness_pool)
        if pf_l is None or pf_r is None:
            return None
        l_ty = prop_formula_to_ast(prop_formula_subst_xy(formula[1], a_sym, b_sym), schema, {})
        r_ty = prop_formula_to_ast(prop_formula_subst_xy(formula[2], a_sym, b_sym), schema, {})
        return apps(const(AND_INTRO_NAME), l_ty, r_ty, pf_l, pf_r)

    if head == "exists_and":
        var, f1, f2 = sub_f[1], sub_f[2], sub_f[3]
        for w in witness_pool:
            f1_w = _prop_formula_subst(f1, {var: w})
            f2_w = _prop_formula_subst(f2, {var: w})
            pf1 = _prove_ground_formula(schema, ops_map, proved_eqs, f1_w, a_sym, b_sym, samples, witness_pool)
            if pf1 is None:
                continue
            pf2 = _prove_ground_formula(schema, ops_map, proved_eqs, f2_w, a_sym, b_sym, samples, witness_pool)
            if pf2 is None:
                continue
            pred = lam(
                T,
                apps(
                    const(AND_NAME),
                    prop_formula_to_ast(f1, schema, {var: 0}),
                    prop_formula_to_ast(f2, schema, {var: 0}),
                ),
                name=var,
            )
            f1_w_ty = prop_formula_to_ast(f1_w, schema, {})
            f2_w_ty = prop_formula_to_ast(f2_w, schema, {})
            and_pf = apps(const(AND_INTRO_NAME), f1_w_ty, f2_w_ty, pf1, pf2)
            return apps(const(EXISTS_INTRO_NAME, [1]), T, pred, _sym_to_ast(w, schema, {}), and_pf)
        return None

    if head == "forall_imp":
        var, f1, f2 = sub_f[1], sub_f[2], sub_f[3]
        f1_ty = prop_formula_to_ast(f1, schema, {var: 0})
        if f1 == f2:
            return lam(T, lam(f1_ty, bvar(0), name="h"), name=var)
        # Check if f2 holds universally for all var (e.g., eq provable by induction, or exists with witness var/c_k)
        if f2[0] == "eq":
            lhs_v0 = _sym_subst(f2[1], {var: ("var", "v0")})
            rhs_v0 = _sym_subst(f2[2], {var: ("var", "v0")})
            if all(
                _sym_reduce(_sym_subst(lhs_v0, {"v0": s}), ops_map)
                == _sym_reduce(_sym_subst(rhs_v0, {"v0": s}), ops_map)
                for s in samples
            ):
                pf_f2, _ = prove_equation_by_induction(schema, ops_map, 1, lhs_v0, rhs_v0, proved_eqs, allow_induction=True)
                if pf_f2 is not None:
                    return lam(T, lam(f1_ty, app(pf_f2, bvar(1)), name="_"), name=var)
        if f2[0] == "exists":
            v2, l2, r2 = f2[1], f2[2], f2[3]
            cand_w: list[SymTerm] = [("var", var)] + [
                ("ctor", ci, ()) for ci, ar in enumerate(schema.arity_sig) if ar == 0
            ]
            for w in cand_w:
                lw = _sym_subst(l2, {v2: w})
                rw = _sym_subst(r2, {v2: w})
                lw_v0 = _sym_subst(lw, {var: ("var", "v0")})
                rw_v0 = _sym_subst(rw, {var: ("var", "v0")})
                if not all(
                    _sym_reduce(_sym_subst(lw_v0, {"v0": s}), ops_map)
                    == _sym_reduce(_sym_subst(rw_v0, {"v0": s}), ops_map)
                    for s in samples
                ):
                    continue
                pf_eq, _ = prove_equation_by_induction(schema, ops_map, 1, lw_v0, rw_v0, proved_eqs, allow_induction=True)
                if pf_eq is not None:
                    # Inside lam(T, lam(f1_ty, ..., "_"), var): var is bvar(1)
                    pred2 = lam(
                        T,
                        _eq(
                            T,
                            _sym_to_ast(l2, schema, {var: 2, v2: 0}),
                            _sym_to_ast(r2, schema, {var: 2, v2: 0}),
                        ),
                        name=v2,
                    )
                    w_ast = _sym_to_ast(w, schema, {var: 1})
                    ex_pf = apps(const(EXISTS_INTRO_NAME, [1]), T, pred2, w_ast, app(pf_eq, bvar(1)))
                    return lam(T, lam(f1_ty, ex_pf, name="_"), name=var)
        return None

    return None


def _prove_not_ground_formula(
    schema: InfiniteSchema,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    formula: PropFormula,
    b_sym: SymTerm,
    a_sym: SymTerm,
    samples: list[SymTerm],
    witness_pool: list[SymTerm],
) -> Term | None:
    """Construct a closed F1 proof term of ``MG.F1.Not ([[formula]](b, a))``."""
    T = const(schema.name)
    head = formula[0]
    sub_f = prop_formula_subst_xy(formula, b_sym, a_sym)

    if head == "eq":
        lhs_s, rhs_s = sub_f[1], sub_f[2]
        return _build_neq_proof(
            schema,
            _sym_reduce(lhs_s, ops_map),
            _sym_reduce(rhs_s, ops_map),
            _sym_to_ast(lhs_s, schema, {}),
            _sym_to_ast(rhs_s, schema, {}),
        )

    if head == "forall":
        var, lhs_s, rhs_s = sub_f[1], sub_f[2], sub_f[3]
        forall_ty = prop_formula_to_ast(sub_f, schema, {})
        for z0 in samples:
            l_z = _sym_subst(lhs_s, {var: z0})
            r_z = _sym_subst(rhs_s, {var: z0})
            neq_pf = _build_neq_proof(
                schema,
                _sym_reduce(l_z, ops_map),
                _sym_reduce(r_z, ops_map),
                _sym_to_ast(l_z, schema, {}),
                _sym_to_ast(r_z, schema, {}),
            )
            if neq_pf is not None:
                z0_ast = _sym_to_ast(z0, schema, {})
                return lam(forall_ty, app(neq_pf, app(bvar(0), z0_ast)), name="h")
        return None

    if head == "exists":
        var, lhs_s, rhs_s = sub_f[1], sub_f[2], sub_f[3]
        pred = lam(
            T,
            _eq(T, _sym_to_ast(lhs_s, schema, {var: 0}), _sym_to_ast(rhs_s, schema, {var: 0})),
            name=var,
        )
        ex_ty = apps(const(EXISTS_NAME, [1]), T, pred)
        motive_ex = lam(ex_ty, const(FALSE_NAME), name="_")

        # Method 1: Direct open-term structural clash without case-splitting on z
        l_open_nf = _sym_reduce(lhs_s, ops_map)
        r_open_nf = _sym_reduce(rhs_s, ops_map)
        l_open_ast = _sym_to_ast(lhs_s, schema, {var: 0})
        r_open_ast = _sym_to_ast(rhs_s, schema, {var: 0})
        open_neq = _build_neq_proof(schema, l_open_nf, r_open_nf, l_open_ast, r_open_ast)
        if open_neq is not None:
            branch = lam(T, open_neq, name=var)
            return lam(ex_ty, apps(const(EXISTS_REC_NAME, [1]), T, pred, motive_ex, branch, bvar(0)), name="h")

        # Method 2: 1-level T.rec.{0} case split on z
        motive_rec = lam(
            T,
            arrow(_eq(T, l_open_ast, r_open_ast), const(FALSE_NAME)),
            name=var,
        )
        rec_branches: list[Term] = []
        all_ok = True
        for c_idx, ar in enumerate(schema.arity_sig):
            c_vars = tuple(("var", f"x{i}") for i in range(ar))
            c_sym: SymTerm = ("ctor", c_idx, c_vars)
            l_br = _sym_subst(lhs_s, {var: c_sym})
            r_br = _sym_subst(rhs_s, {var: c_sym})
            l_br_nf = _sym_reduce(l_br, ops_map)
            r_br_nf = _sym_reduce(r_br, ops_map)
            # Inside ar T-lams (x0..x_{ar-1}) + ar IH-lams (ih0..ih_{ar-1}):
            # x_i is at bvar(2*ar - 1 - i)
            vmap = {f"x{i}": 2 * ar - 1 - i for i in range(ar)}
            l_br_ast = _sym_to_ast(l_br, schema, vmap)
            r_br_ast = _sym_to_ast(r_br, schema, vmap)
            br_neq = _build_neq_proof(schema, l_br_nf, r_br_nf, l_br_ast, r_br_ast)
            if br_neq is None:
                # Check if branch reduces directly to an inductive hypothesis ih_i (e.g. f (c1 x0) b -> f x0 b)
                ih_match: int | None = None
                for i in range(ar):
                    l_xi = _sym_reduce(_sym_subst(lhs_s, {var: ("var", f"x{i}")}), ops_map)
                    r_xi = _sym_reduce(_sym_subst(rhs_s, {var: ("var", f"x{i}")}), ops_map)
                    if l_br_nf == l_xi and r_br_nf == r_xi:
                        ih_match = i
                        break
                if ih_match is not None:
                    br_neq = bvar(ar - 1 - ih_match)
                else:
                    all_ok = False
                    break
            br_term = br_neq
            for i in range(ar - 1, -1, -1):
                # IH_i has type: Eq T L(x_i) R(x_i) -> False; at this depth (i IH-lams below),
                # x_i is at bvar(ar - 1 - i + i) = bvar(ar - 1) ... wait:
                # We wrap inner-to-outer: when wrapping IH_i, outer binders are x0..x_{ar-1}, ih0..ih_{i-1}.
                # So x_i is at index (i) + (ar - 1 - i) = ar - 1!
                xi_idx = ar - 1
                ih_ty = arrow(
                    _eq(
                        T,
                        _sym_to_ast(lhs_s, schema, {var: xi_idx}),
                        _sym_to_ast(rhs_s, schema, {var: xi_idx}),
                    ),
                    const(FALSE_NAME),
                )
                br_term = lam(ih_ty, br_term, name=f"ih{i}")
            for i in range(ar - 1, -1, -1):
                br_term = lam(T, br_term, name=f"x{i}")
            rec_branches.append(br_term)

        if all_ok:
            # branch_ex : ∀ z, Eq T L(z) R(z) -> False
            branch_ex = lam(
                T,
                apps(const(schema.rec_name, [0]), motive_rec, *rec_branches, bvar(0)),
                name=var,
            )
            return lam(ex_ty, apps(const(EXISTS_REC_NAME, [1]), T, pred, motive_ex, branch_ex, bvar(0)), name="h")
        return None

    if head == "not":
        pf_sub = _prove_ground_formula(schema, ops_map, proved_eqs, formula[1], b_sym, a_sym, samples, witness_pool)
        if pf_sub is None:
            return None
        not_ty = prop_formula_to_ast(sub_f, schema, {})
        return lam(not_ty, app(bvar(0), pf_sub), name="h")

    if head == "and":
        l_ty = prop_formula_to_ast(prop_formula_subst_xy(formula[1], b_sym, a_sym), schema, {})
        r_ty = prop_formula_to_ast(prop_formula_subst_xy(formula[2], b_sym, a_sym), schema, {})
        and_ty = apps(const(AND_NAME), l_ty, r_ty)
        motive_and = lam(and_ty, const(FALSE_NAME), name="_")

        not_l = _prove_not_ground_formula(schema, ops_map, proved_eqs, formula[1], b_sym, a_sym, samples, witness_pool)
        if not_l is not None:
            br = lam(l_ty, lam(r_ty, app(not_l, bvar(1)), name="hr"), name="hl")
            return lam(and_ty, apps(const(AND_REC_NAME), l_ty, r_ty, motive_and, br, bvar(0)), name="h")

        not_r = _prove_not_ground_formula(schema, ops_map, proved_eqs, formula[2], b_sym, a_sym, samples, witness_pool)
        if not_r is not None:
            br = lam(l_ty, lam(r_ty, app(not_r, bvar(0)), name="hr"), name="hl")
            return lam(and_ty, apps(const(AND_REC_NAME), l_ty, r_ty, motive_and, br, bvar(0)), name="h")
        return None

    if head == "forall_imp":
        var, f1, f2 = sub_f[1], sub_f[2], sub_f[3]
        forall_ty = prop_formula_to_ast(sub_f, schema, {})
        for w0 in samples:
            f1_w = _prop_formula_subst(f1, {var: w0})
            f2_w = _prop_formula_subst(f2, {var: w0})
            pf_f1 = _prove_ground_formula(schema, ops_map, proved_eqs, f1_w, b_sym, a_sym, samples, witness_pool)
            if pf_f1 is None:
                continue
            pf_not_f2 = _prove_not_ground_formula(schema, ops_map, proved_eqs, f2_w, b_sym, a_sym, samples, witness_pool)
            if pf_not_f2 is None:
                continue
            w0_ast = _sym_to_ast(w0, schema, {})
            return lam(forall_ty, app(pf_not_f2, apps(bvar(0), w0_ast, pf_f1)), name="h")
        return None

    if head == "exists_and":
        var, f1, f2 = sub_f[1], sub_f[2], sub_f[3]
        f1_ast = prop_formula_to_ast(f1, schema, {var: 0})
        f2_ast = prop_formula_to_ast(f2, schema, {var: 0})
        pred = lam(T, apps(const(AND_NAME), f1_ast, f2_ast), name=var)
        ex_ty = apps(const(EXISTS_NAME, [1]), T, pred)
        motive_ex = lam(ex_ty, const(FALSE_NAME), name="_")

        # Try refuting Exists var, f1 (or Exists var, f2) when it is an atomic eq
        for idx_side, sub_eq in ((0, f1), (1, f2)):
            if sub_eq[0] != "eq":
                continue
            not_ex = _prove_not_ground_formula(
                schema,
                ops_map,
                proved_eqs,
                ("exists", var, sub_eq[1], sub_eq[2]),
                b_sym,
                a_sym,
                samples,
                witness_pool,
            )
            if not_ex is None:
                continue
            # Inside branch_ex (w=1, hw=0): eliminate And (f1_w, f2_w)
            f1_w = prop_formula_to_ast(f1, schema, {var: 1})
            f2_w = prop_formula_to_ast(f2, schema, {var: 1})
            motive_and = lam(apps(const(AND_NAME), f1_w, f2_w), const(FALSE_NAME), name="_")
            # Inside branch_and (h1=1, h2=0; w=3, hw=2):
            sub_pred = lam(
                T,
                _eq(
                    T,
                    _sym_to_ast(sub_eq[1], schema, {var: 0}),
                    _sym_to_ast(sub_eq[2], schema, {var: 0}),
                ),
                name=var,
            )
            picked = bvar(1) if idx_side == 0 else bvar(0)
            ex_intro = apps(const(EXISTS_INTRO_NAME, [1]), T, sub_pred, bvar(3), picked)
            br_and = lam(f1_w, lam(shift_bvars(f2_w, 1, 0), app(not_ex, ex_intro), name="h2"), name="h1")
            elim_and = apps(const(AND_REC_NAME), f1_w, f2_w, motive_and, br_and, bvar(0))
            br_ex = lam(T, lam(apps(const(AND_NAME), f1_ast, f2_ast), elim_and, name="hw"), name=var)
            return lam(ex_ty, apps(const(EXISTS_REC_NAME, [1]), T, pred, motive_ex, br_ex, bvar(0)), name="h")
        return None

    return None


def prove_not_symm_counterexample(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    rel_name: str,
    formula: PropFormula,
    counterexamples: list[tuple[SymTerm, SymTerm]],
    samples: list[SymTerm],
    witness_pool: list[SymTerm],
) -> tuple[str, tuple[str, str]] | None:
    """Construct and Lean-verify an explicit F1 non-symmetry refutation theorem:

    ``MG.Rel.NotSymm_XXXX : MG.F1.Exists T (fun a => MG.F1.Exists T (fun b => MG.F1.And (R a b) (MG.F1.Not (R b a))))``
    """
    T = const(schema.name)
    R = const(rel_name)
    # Type: Exists T (fun a => Exists T (fun b => And (R a b) (Not (R b a))))
    inner_pred_ty = lam(
        T,
        apps(const(AND_NAME), apps(R, bvar(1), bvar(0)), app(const(NOT_NAME), apps(R, bvar(0), bvar(1)))),
        name="b",
    )
    outer_pred_ty = lam(T, apps(const(EXISTS_NAME, [1]), T, inner_pred_ty), name="a")
    goal_ty = apps(const(EXISTS_NAME, [1]), T, outer_pred_ty)

    for a_sym, b_sym in counterexamples:
        pf_rab = _prove_ground_formula(schema, ops_map, proved_eqs, formula, a_sym, b_sym, samples, witness_pool)
        if pf_rab is None:
            continue
        pf_not_rba = _prove_not_ground_formula(schema, ops_map, proved_eqs, formula, b_sym, a_sym, samples, witness_pool)
        if pf_not_rba is None:
            continue

        a_ast = _sym_to_ast(a_sym, schema, {})
        b_ast = _sym_to_ast(b_sym, schema, {})
        rab_ty = apps(R, a_ast, b_ast)
        not_rba_ty = app(const(NOT_NAME), apps(R, b_ast, a_ast))
        and_pf = apps(const(AND_INTRO_NAME), rab_ty, not_rba_ty, pf_rab, pf_not_rba)

        pred_b_inst = lam(
            T,
            apps(const(AND_NAME), apps(R, a_ast, bvar(0)), app(const(NOT_NAME), apps(R, bvar(0), a_ast))),
            name="b",
        )
        inner_ex = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_b_inst, b_ast, and_pf)
        val = apps(const(EXISTS_INTRO_NAME, [1]), T, outer_pred_ty, a_ast, inner_ex)

        tid = _next_id(db, "MG.Rel.NotSymm_")
        thm_name = f"MG.Rel.NotSymm_{tid:04d}"
        res = client.check_decl(prove_decl(thm_name, goal_ty, val), commit=True)
        if res.get("ok") and not res.get("used_axioms"):
            db.record_declaration(
                "theorem",
                thm_name,
                goal_ty,
                value_ast=val,
                used_axioms=[],
                origin="search",
                dependencies=[(schema.name, "type_uses"), (rel_name, "type_uses")],
            )
            return (thm_name, (_sym_to_str(a_sym, schema), _sym_to_str(b_sym, schema)))
    return None


# ---------------------------------------------------------------------------
# Generic Proof-Search Dispatcher for Arbitrary PropFormula Relations
# ---------------------------------------------------------------------------


def _build_general_refl_proof(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    formula: PropFormula,
    samples: list[SymTerm],
) -> tuple[Term, list[tuple[str, str]]] | None:
    """Build a proof term for ``∀ x : T, [[formula]](x, x)`` generically."""
    T = const(schema.name)
    head = formula[0]
    f_xx = prop_formula_subst_xy(formula, ("var", "x"), ("var", "x"))

    if head == "eq":
        lhs_s, rhs_s = f_xx[1], f_xx[2]
        if lhs_s == rhs_s:
            return (lam(T, _refl(T, _sym_to_ast(lhs_s, schema, {"x": 0})), name="x"), [])
        lhs_v0 = _sym_subst(lhs_s, {"x": ("var", "v0")})
        rhs_v0 = _sym_subst(rhs_s, {"x": ("var", "v0")})
        pf, _ = prove_equation_by_induction(schema, ops_map, 1, lhs_v0, rhs_v0, proved_eqs, allow_induction=True)
        return (pf, []) if pf is not None else None

    if head == "forall":
        var, lhs_s, rhs_s = f_xx[1], f_xx[2], f_xx[3]
        if lhs_s == rhs_s:
            return (
                lam(T, lam(T, _refl(T, _sym_to_ast(lhs_s, schema, {"x": 1, var: 0})), name=var), name="x"),
                [],
            )
        lhs_v = _sym_subst(lhs_s, {"x": ("var", "v0"), var: ("var", "v1")})
        rhs_v = _sym_subst(rhs_s, {"x": ("var", "v0"), var: ("var", "v1")})
        pf, _ = prove_equation_by_induction(schema, ops_map, 2, lhs_v, rhs_v, proved_eqs, allow_induction=True)
        return (pf, []) if pf is not None else None

    if head == "exists":
        var, lhs_s, rhs_s = f_xx[1], f_xx[2], f_xx[3]
        # Generic witness search: try base constructors and x itself
        cand_witnesses: list[SymTerm] = [("var", "x")]
        for c_idx, ar in enumerate(schema.arity_sig):
            if ar == 0:
                cand_witnesses.append(("ctor", c_idx, ()))
        for w in cand_witnesses:
            lw = _sym_subst(lhs_s, {var: w})
            rw = _sym_subst(rhs_s, {var: w})
            if not all(
                _sym_reduce(_sym_subst(lw, {"x": s}), ops_map) == _sym_reduce(_sym_subst(rw, {"x": s}), ops_map)
                for s in samples
            ):
                continue
            pred = lam(
                T,
                _eq(T, _sym_to_ast(lhs_s, schema, {"x": 1, var: 0}), _sym_to_ast(rhs_s, schema, {"x": 1, var: 0})),
                name=var,
            )
            w_ast = _sym_to_ast(w, schema, {"x": 0})
            if lw == rw:
                eq_pf = _refl(T, _sym_to_ast(lw, schema, {"x": 0}))
                return (lam(T, apps(const(EXISTS_INTRO_NAME, [1]), T, pred, w_ast, eq_pf), name="x"), [])
            # Try proving ∀ v0, lw = rw
            lw_v0 = _sym_subst(lw, {"x": ("var", "v0")})
            rw_v0 = _sym_subst(rw, {"x": ("var", "v0")})
            pf_eq, method = prove_equation_by_induction(
                schema, ops_map, 1, lw_v0, rw_v0, proved_eqs, allow_induction=True
            )
            if pf_eq is None:
                continue
            goal_ast = _build_eq_goal_ast(schema, 1, lw_v0, rw_v0)
            tid = _next_id(db, "MG.RelAux.")
            aux_name = f"MG.RelAux.{tid:04d}"
            res = client.check_decl(prove_decl(aux_name, goal_ast, pf_eq), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration("theorem", aux_name, goal_ast, value_ast=pf_eq, used_axioms=[], origin="search")
                proved_eqs.append(ProvedEquation(aux_name, schema.name, 1, lw_v0, rw_v0, goal_ast, method))
                val = lam(T, apps(const(EXISTS_INTRO_NAME, [1]), T, pred, w_ast, app(const(aux_name), bvar(0))), name="x")
                return (val, [(aux_name, "proof_uses")])
        return None

    if head == "and":
        r_l = _build_general_refl_proof(client, db, schema, ops_map, proved_eqs, formula[1], samples)
        r_r = _build_general_refl_proof(client, db, schema, ops_map, proved_eqs, formula[2], samples)
        if r_l is None or r_r is None:
            return None
        pf_l, deps_l = r_l
        pf_r, deps_r = r_r
        l_ty = prop_formula_to_ast(prop_formula_subst_xy(formula[1], ("var", "x"), ("var", "x")), schema, {"x": 0})
        r_ty = prop_formula_to_ast(prop_formula_subst_xy(formula[2], ("var", "x"), ("var", "x")), schema, {"x": 0})
        val = lam(T, apps(const(AND_INTRO_NAME), l_ty, r_ty, app(pf_l, bvar(0)), app(pf_r, bvar(0))), name="x")
        return (val, deps_l + deps_r)

    if head == "forall_imp":
        var, f1, f2 = f_xx[1], f_xx[2], f_xx[3]
        if f1 == f2:
            f1_ast = prop_formula_to_ast(f1, schema, {"x": 1, var: 0})
            return (lam(T, lam(T, lam(f1_ast, bvar(0), name="h"), name=var), name="x"), [])
        return None

    if head == "exists_and":
        var, f1, f2 = f_xx[1], f_xx[2], f_xx[3]
        # Try witness var := x
        f1_x = _prop_formula_subst(f1, {var: ("var", "x")})
        f2_x = _prop_formula_subst(f2, {var: ("var", "x")})
        r1 = _build_general_refl_proof(client, db, schema, ops_map, proved_eqs, f1_x, samples)
        r2 = _build_general_refl_proof(client, db, schema, ops_map, proved_eqs, f2_x, samples)
        if r1 is not None and r2 is not None:
            pf1, deps1 = r1
            pf2, deps2 = r2
            pred = lam(
                T,
                apps(
                    const(AND_NAME),
                    prop_formula_to_ast(f1, schema, {"x": 1, var: 0}),
                    prop_formula_to_ast(f2, schema, {"x": 1, var: 0}),
                ),
                name=var,
            )
            f1_x_ty = prop_formula_to_ast(f1_x, schema, {"x": 0})
            f2_x_ty = prop_formula_to_ast(f2_x, schema, {"x": 0})
            and_pf = apps(const(AND_INTRO_NAME), f1_x_ty, f2_x_ty, app(pf1, bvar(0)), app(pf2, bvar(0)))
            val = lam(T, apps(const(EXISTS_INTRO_NAME, [1]), T, pred, bvar(0), and_pf), name="x")
            return (val, deps1 + deps2)
        return None

    return None


def _build_general_symm_proof(
    schema: InfiniteSchema,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    formula: PropFormula,
) -> Term | None:
    """Build a closed proof term for ``∀ x y : T, [[formula]](x, y) -> [[formula]](y, x)``."""
    T = const(schema.name)
    head = formula[0]
    f_xy_ast = prop_formula_to_ast(formula, schema, {"x": 1, "y": 0})

    if head == "eq":
        lhs, rhs = formula[1], formula[2]
        lhs_yx = _sym_subst(lhs, {"x": ("var", "y"), "y": ("var", "x")})
        rhs_yx = _sym_subst(rhs, {"x": ("var", "y"), "y": ("var", "x")})
        # Case 1: swapping x, y swaps lhs and rhs (e.g. u x = u y, f x y = f y x, f x x = f y y)
        if lhs_yx == rhs and rhs_yx == lhs:
            vmap = {"x": 2, "y": 1}
            body = apps(
                const(EQ_SYMM_NAME, [1]),
                T,
                _sym_to_ast(lhs, schema, vmap),
                _sym_to_ast(rhs, schema, vmap),
                bvar(0),
            )
            return lam(T, lam(T, lam(f_xy_ast, body, name="h"), name="y"), name="x")
        # Case 2: identical under swap
        if lhs_yx == lhs and rhs_yx == rhs:
            return lam(T, lam(T, lam(f_xy_ast, bvar(0), name="h"), name="y"), name="x")
        # Case 3: provable equational symmetry (e.g. f x y = c0 where f is commutative)
        l1, _ = prove_equation_by_induction(
            schema, ops_map, 2,
            _sym_subst(lhs_yx, {"x": ("var", "v0"), "y": ("var", "v1")}),
            _sym_subst(lhs, {"x": ("var", "v0"), "y": ("var", "v1")}),
            proved_eqs, allow_induction=True,
        )
        r1, _ = prove_equation_by_induction(
            schema, ops_map, 2,
            _sym_subst(rhs, {"x": ("var", "v0"), "y": ("var", "v1")}),
            _sym_subst(rhs_yx, {"x": ("var", "v0"), "y": ("var", "v1")}),
            proved_eqs, allow_induction=True,
        )
        if l1 is not None and r1 is not None:
            vmap = {"x": 2, "y": 1}
            a_t = _sym_to_ast(lhs_yx, schema, vmap)
            b_t = _sym_to_ast(lhs, schema, vmap)
            c_t = _sym_to_ast(rhs, schema, vmap)
            d_t = _sym_to_ast(rhs_yx, schema, vmap)
            p1 = apps(l1, bvar(2), bvar(1))
            p2 = bvar(0)
            p3 = apps(r1, bvar(2), bvar(1))
            p12 = apps(const(EQ_TRANS_NAME, [1]), T, a_t, b_t, c_t, p1, p2)
            p123 = apps(const(EQ_TRANS_NAME, [1]), T, a_t, c_t, d_t, p12, p3)
            return lam(T, lam(T, lam(f_xy_ast, p123, name="h"), name="y"), name="x")
        return None

    if head == "forall":
        var, lhs, rhs = formula[1], formula[2], formula[3]
        lhs_yx = _sym_subst(lhs, {"x": ("var", "y"), "y": ("var", "x")})
        rhs_yx = _sym_subst(rhs, {"x": ("var", "y"), "y": ("var", "x")})
        if lhs_yx == rhs and rhs_yx == lhs:
            vmap = {"x": 3, "y": 2, var: 0}
            body = lam(
                T,
                apps(
                    const(EQ_SYMM_NAME, [1]),
                    T,
                    _sym_to_ast(lhs, schema, vmap),
                    _sym_to_ast(rhs, schema, vmap),
                    app(bvar(1), bvar(0)),
                ),
                name=var,
            )
            return lam(T, lam(T, lam(f_xy_ast, body, name="h"), name="y"), name="x")
        if lhs_yx == lhs and rhs_yx == rhs:
            return lam(T, lam(T, lam(f_xy_ast, bvar(0), name="h"), name="y"), name="x")
        return None

    if head == "exists":
        var, lhs, rhs = formula[1], formula[2], formula[3]
        lhs_yx = _sym_subst(lhs, {"x": ("var", "y"), "y": ("var", "x")})
        rhs_yx = _sym_subst(rhs, {"x": ("var", "y"), "y": ("var", "x")})
        if lhs_yx == rhs and rhs_yx == lhs:
            # Inside x=2, y=1, h=0:
            pred_xy = lam(T, _eq(T, _sym_to_ast(lhs, schema, {"x": 3, "y": 2, var: 0}), _sym_to_ast(rhs, schema, {"x": 3, "y": 2, var: 0})), name=var)
            goal_yx = prop_formula_to_ast(prop_formula_swap_xy(formula), schema, {"x": 3, "y": 2})
            motive = lam(apps(const(EXISTS_NAME, [1]), T, pred_xy), goal_yx, name="_")
            # Inside branch (z=1, hz=0; x=4, y=3, h=2):
            vmap_b = {"x": 4, "y": 3, var: 1}
            pred_yx_b = lam(
                T,
                _eq(T, _sym_to_ast(lhs_yx, schema, {"x": 5, "y": 4, var: 0}), _sym_to_ast(rhs_yx, schema, {"x": 5, "y": 4, var: 0})),
                name=var,
            )
            sym_hz = apps(
                const(EQ_SYMM_NAME, [1]),
                T,
                _sym_to_ast(lhs, schema, vmap_b),
                _sym_to_ast(rhs, schema, vmap_b),
                bvar(0),
            )
            wit = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_yx_b, bvar(1), sym_hz)
            hz_ty = _eq(T, _sym_to_ast(lhs, schema, {"x": 3, "y": 2, var: 0}), _sym_to_ast(rhs, schema, {"x": 3, "y": 2, var: 0}))
            branch = lam(T, lam(hz_ty, wit, name="hz"), name=var)
            elim = apps(const(EXISTS_REC_NAME, [1]), T, pred_xy, motive, branch, bvar(0))
            return lam(T, lam(T, lam(f_xy_ast, elim, name="h"), name="y"), name="x")
        # Case 2: provable equational symmetry (e.g. Exists z, f x y = f z z when f is commutative)
        l_pf, _ = prove_equation_by_induction(
            schema, ops_map, 3,
            _sym_subst(lhs_yx, {"x": ("var", "v0"), "y": ("var", "v1"), var: ("var", "v2")}),
            _sym_subst(lhs, {"x": ("var", "v0"), "y": ("var", "v1"), var: ("var", "v2")}),
            proved_eqs, allow_induction=True,
        )
        r_pf, _ = prove_equation_by_induction(
            schema, ops_map, 3,
            _sym_subst(rhs, {"x": ("var", "v0"), "y": ("var", "v1"), var: ("var", "v2")}),
            _sym_subst(rhs_yx, {"x": ("var", "v0"), "y": ("var", "v1"), var: ("var", "v2")}),
            proved_eqs, allow_induction=True,
        )
        if l_pf is not None and r_pf is not None:
            pred_xy = lam(T, _eq(T, _sym_to_ast(lhs, schema, {"x": 3, "y": 2, var: 0}), _sym_to_ast(rhs, schema, {"x": 3, "y": 2, var: 0})), name=var)
            goal_yx = prop_formula_to_ast(prop_formula_swap_xy(formula), schema, {"x": 3, "y": 2})
            motive = lam(apps(const(EXISTS_NAME, [1]), T, pred_xy), goal_yx, name="_")
            vmap_b = {"x": 4, "y": 3, var: 1}
            pred_yx_b = lam(
                T,
                _eq(T, _sym_to_ast(lhs_yx, schema, {"x": 5, "y": 4, var: 0}), _sym_to_ast(rhs_yx, schema, {"x": 5, "y": 4, var: 0})),
                name=var,
            )
            a_t = _sym_to_ast(lhs_yx, schema, vmap_b)
            b_t = _sym_to_ast(lhs, schema, vmap_b)
            c_t = _sym_to_ast(rhs, schema, vmap_b)
            d_t = _sym_to_ast(rhs_yx, schema, vmap_b)
            p1 = apps(l_pf, bvar(4), bvar(3), bvar(1))
            p3 = apps(r_pf, bvar(4), bvar(3), bvar(1))
            p12 = apps(const(EQ_TRANS_NAME, [1]), T, a_t, b_t, c_t, p1, bvar(0))
            p123 = apps(const(EQ_TRANS_NAME, [1]), T, a_t, c_t, d_t, p12, p3)
            wit = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_yx_b, bvar(1), p123)
            hz_ty = _eq(T, _sym_to_ast(lhs, schema, {"x": 3, "y": 2, var: 0}), _sym_to_ast(rhs, schema, {"x": 3, "y": 2, var: 0}))
            branch = lam(T, lam(hz_ty, wit, name="hz"), name=var)
            elim = apps(const(EXISTS_REC_NAME, [1]), T, pred_xy, motive, branch, bvar(0))
            return lam(T, lam(T, lam(f_xy_ast, elim, name="h"), name="y"), name="x")
        return None

    if head == "not":
        sub_symm = _build_general_symm_proof(schema, ops_map, proved_eqs, formula[1])
        if sub_symm is None:
            return None
        # fun x y (h : Not (P x y)) (h2 : P y x) => h (sub_symm y x h2)
        sub_yx_ast = prop_formula_to_ast(prop_formula_swap_xy(formula[1]), schema, {"x": 2, "y": 1})
        body = lam(sub_yx_ast, app(bvar(1), apps(sub_symm, bvar(2), bvar(3), bvar(0))), name="h2")
        return lam(T, lam(T, lam(f_xy_ast, body, name="h"), name="y"), name="x")

    if head == "and":
        p, q = formula[1], formula[2]
        p_xy = prop_formula_to_ast(p, schema, {"x": 2, "y": 1})
        q_xy = prop_formula_to_ast(q, schema, {"x": 2, "y": 1})
        goal_yx = prop_formula_to_ast(prop_formula_swap_xy(formula), schema, {"x": 3, "y": 2})
        motive = lam(apps(const(AND_NAME), p_xy, q_xy), goal_yx, name="_")
        # Case A: Q(x, y) == P(y, x) (symmetrization P(x,y) ∧ P(y,x)) -> swap conjuncts!
        if q == prop_formula_swap_xy(p):
            p_yx_b = prop_formula_to_ast(prop_formula_swap_xy(p), schema, {"x": 4, "y": 3})
            q_yx_b = prop_formula_to_ast(prop_formula_swap_xy(q), schema, {"x": 4, "y": 3})
            br = lam(p_xy, lam(shift_bvars(q_xy, 1, 0), apps(const(AND_INTRO_NAME), p_yx_b, q_yx_b, bvar(0), bvar(1)), name="hq"), name="hp")
            elim = apps(const(AND_REC_NAME), p_xy, q_xy, motive, br, bvar(0))
            return lam(T, lam(T, lam(f_xy_ast, elim, name="h"), name="y"), name="x")
        # Case B: Both P and Q are symmetric
        symm_p = _build_general_symm_proof(schema, ops_map, proved_eqs, p)
        symm_q = _build_general_symm_proof(schema, ops_map, proved_eqs, q)
        if symm_p is not None and symm_q is not None:
            p_yx_b = prop_formula_to_ast(prop_formula_swap_xy(p), schema, {"x": 4, "y": 3})
            q_yx_b = prop_formula_to_ast(prop_formula_swap_xy(q), schema, {"x": 4, "y": 3})
            br = lam(
                p_xy,
                lam(
                    shift_bvars(q_xy, 1, 0),
                    apps(
                        const(AND_INTRO_NAME),
                        p_yx_b,
                        q_yx_b,
                        apps(symm_p, bvar(4), bvar(3), bvar(1)),
                        apps(symm_q, bvar(4), bvar(3), bvar(0)),
                    ),
                    name="hq",
                ),
                name="hp",
            )
            elim = apps(const(AND_REC_NAME), p_xy, q_xy, motive, br, bvar(0))
            return lam(T, lam(T, lam(f_xy_ast, elim, name="h"), name="y"), name="x")
        return None

    if head == "exists_and":
        var, f1, f2 = formula[1], formula[2], formula[3]
        f1_yx = prop_formula_swap_xy(f1)
        f2_yx = prop_formula_swap_xy(f2)
        # Inside x=2, y=1, h=0:
        f1_xy = prop_formula_to_ast(f1, schema, {"x": 3, "y": 2, var: 0})
        f2_xy = prop_formula_to_ast(f2, schema, {"x": 3, "y": 2, var: 0})
        pred_xy = lam(T, apps(const(AND_NAME), f1_xy, f2_xy), name=var)
        goal_yx = prop_formula_to_ast(prop_formula_swap_xy(formula), schema, {"x": 3, "y": 2})
        motive_ex = lam(apps(const(EXISTS_NAME, [1]), T, pred_xy), goal_yx, name="_")
        # Inside branch_ex (w=1, hw=0; x=4, y=3, h=2):
        f1_b = prop_formula_to_ast(f1, schema, {"x": 4, "y": 3, var: 1})
        f2_b = prop_formula_to_ast(f2, schema, {"x": 4, "y": 3, var: 1})
        goal_yx_and = prop_formula_to_ast(prop_formula_swap_xy(formula), schema, {"x": 5, "y": 4})
        motive_and = lam(apps(const(AND_NAME), f1_b, f2_b), goal_yx_and, name="_")

        # Case A: f1(y, x) == f2(x, y) and f2(y, x) == f1(x, y) (e.g. Exists w, P(x, w) /\ P(y, w))
        if f1_yx == f2 and f2_yx == f1:
            # Inside branch_and (h1=1, h2=0; w=3, hw=2; x=6, y=5, h=4):
            pred_yx_b = lam(
                T,
                apps(
                    const(AND_NAME),
                    prop_formula_to_ast(f1_yx, schema, {"x": 7, "y": 6, var: 0}),
                    prop_formula_to_ast(f2_yx, schema, {"x": 7, "y": 6, var: 0}),
                ),
                name=var,
            )
            f1_yx_w = prop_formula_to_ast(f1_yx, schema, {"x": 6, "y": 5, var: 3})
            f2_yx_w = prop_formula_to_ast(f2_yx, schema, {"x": 6, "y": 5, var: 3})
            and_swapped = apps(const(AND_INTRO_NAME), f1_yx_w, f2_yx_w, bvar(0), bvar(1))
            wit = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_yx_b, bvar(3), and_swapped)
            br_and = lam(f1_b, lam(shift_bvars(f2_b, 1, 0), wit, name="h2"), name="h1")
            elim_and = apps(const(AND_REC_NAME), f1_b, f2_b, motive_and, br_and, bvar(0))
            br_ex = lam(T, lam(apps(const(AND_NAME), f1_xy, f2_xy), elim_and, name="hw"), name=var)
            elim_ex = apps(const(EXISTS_REC_NAME, [1]), T, pred_xy, motive_ex, br_ex, bvar(0))
            return lam(T, lam(T, lam(f_xy_ast, elim_ex, name="h"), name="y"), name="x")

        # Case B: Transitive square P ∘ P where P is symmetric
        if "y" not in prop_formula_free_vars(f1) and "x" not in prop_formula_free_vars(f2):
            p_f = _prop_formula_subst(f1, {var: ("var", "y")})
            q_f = _prop_formula_subst(f2, {var: ("var", "x")})
            if p_f == q_f:
                symm_p = _build_general_symm_proof(schema, ops_map, proved_eqs, p_f)
                if symm_p is not None:
                    pred_yx_b = lam(
                        T,
                        apps(
                            const(AND_NAME),
                            prop_formula_to_ast(f1_yx, schema, {"x": 7, "y": 6, var: 0}),
                            prop_formula_to_ast(f2_yx, schema, {"x": 7, "y": 6, var: 0}),
                        ),
                        name=var,
                    )
                    f1_yx_w = prop_formula_to_ast(f1_yx, schema, {"x": 6, "y": 5, var: 3})
                    f2_yx_w = prop_formula_to_ast(f2_yx, schema, {"x": 6, "y": 5, var: 3})
                    pf_yw = apps(symm_p, bvar(3), bvar(5), bvar(0))
                    pf_wx = apps(symm_p, bvar(6), bvar(3), bvar(1))
                    and_swapped = apps(const(AND_INTRO_NAME), f1_yx_w, f2_yx_w, pf_yw, pf_wx)
                    wit = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_yx_b, bvar(3), and_swapped)
                    br_and = lam(f1_b, lam(shift_bvars(f2_b, 1, 0), wit, name="h2"), name="h1")
                    elim_and = apps(const(AND_REC_NAME), f1_b, f2_b, motive_and, br_and, bvar(0))
                    br_ex = lam(T, lam(apps(const(AND_NAME), f1_xy, f2_xy), elim_and, name="hw"), name=var)
                    elim_ex = apps(const(EXISTS_REC_NAME, [1]), T, pred_xy, motive_ex, br_ex, bvar(0))
                    return lam(T, lam(T, lam(f_xy_ast, elim_ex, name="h"), name="y"), name="x")
        return None

    if head == "forall_imp":
        if prop_formula_swap_xy(formula) == formula:
            return lam(T, lam(T, lam(f_xy_ast, bvar(0), name="h"), name="y"), name="x")
        return None

    return None


def _build_general_trans_proof(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    formula: PropFormula,
) -> tuple[Term, list[tuple[str, str]]] | None:
    """Build a closed proof term for ``∀ x y z : T, [[formula]](x, y) -> [[formula]](y, z) -> [[formula]](x, z)``."""
    T = const(schema.name)
    head = formula[0]
    f_xy_ty = prop_formula_to_ast(formula, schema, {"x": 2, "y": 1})
    f_yz_ty = prop_formula_to_ast(formula, schema, {"x": 2, "y": 1})  # under x, y, z, h1: y=2, z=1

    if head == "eq":
        lhs, rhs = formula[1], formula[2]
        # Pattern 1: Kernel equation (lhs uses only x, rhs == lhs[x:=y])
        if "y" not in _sym_vars(lhs) and rhs == _sym_subst(lhs, {"x": ("var", "y")}):
            # Inside x=4, y=3, z=2, h1=1, h2=0:
            body = apps(
                const(EQ_TRANS_NAME, [1]),
                T,
                _sym_to_ast(lhs, schema, {"x": 4}),
                _sym_to_ast(lhs, schema, {"x": 3}),
                _sym_to_ast(lhs, schema, {"x": 2}),
                bvar(1),
                bvar(0),
            )
            val = lam(T, lam(T, lam(T, lam(f_xy_ty, lam(f_yz_ty, body, name="h2"), name="h1"), name="z"), name="y"), name="x")
            return (val, [])

        # Pattern 2: Absorption / projection (f x y = y, f x y = x, f y x = x, f y x = y) via associativity
        vx, vy = ("var", "x"), ("var", "y")
        for lhs_cand, rhs_cand, flipped_eq in ((lhs, rhs, False), (rhs, lhs, True)):
            if lhs_cand[0] == "op" and len(lhs_cand[2]) == 2:
                op_name = lhs_cand[1]
                a_arg, b_arg = lhs_cand[2]
                op = ops_map.get(op_name)
                if op is None:
                    continue
                if {a_arg, b_arg} == {vx, vy} and rhs_cand in (vx, vy):
                    assoc_info = _find_or_prove_assoc(client, db, schema, op, ops_map, proved_eqs)
                    if assoc_info is None:
                        continue
                    assoc_thm, assoc_flipped = assoc_info
                    op_c = const(op_name)
                    # Inside x=4, y=3, z=2, h1=1, h2=0:
                    if (a_arg, b_arg, rhs_cand) == (vx, vy, vy):
                        # h1 : f x y = y (or y = f x y), h2 : f y z = z (or z = f y z)
                        h1_n = apps(const(EQ_SYMM_NAME, [1]), T, bvar(3), apps(op_c, bvar(4), bvar(3)), bvar(1)) if flipped_eq else bvar(1)
                        h2_n = apps(const(EQ_SYMM_NAME, [1]), T, bvar(2), apps(op_c, bvar(3), bvar(2)), bvar(0)) if flipped_eq else bvar(0)
                        t0 = apps(op_c, bvar(4), bvar(2))
                        t1 = apps(op_c, bvar(4), apps(op_c, bvar(3), bvar(2)))
                        t2 = apps(op_c, apps(op_c, bvar(4), bvar(3)), bvar(2))
                        t3 = apps(op_c, bvar(3), bvar(2))
                        s1 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(5), bvar(0)), name="t"), bvar(2), t3, apps(const(EQ_SYMM_NAME, [1]), T, t3, bvar(2), h2_n))
                        assoc_a = apps(const(assoc_thm), bvar(4), bvar(3), bvar(2))
                        s2 = assoc_a if assoc_flipped else apps(const(EQ_SYMM_NAME, [1]), T, t2, t1, assoc_a)
                        s3 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(0), bvar(3)), name="t"), apps(op_c, bvar(4), bvar(3)), bvar(3), h1_n)
                        p = apps(const(EQ_TRANS_NAME, [1]), T, t0, t1, t2, s1, s2)
                        p = apps(const(EQ_TRANS_NAME, [1]), T, t0, t2, t3, p, s3)
                        p = apps(const(EQ_TRANS_NAME, [1]), T, t0, t3, bvar(2), p, h2_n)
                        if flipped_eq:
                            p = apps(const(EQ_SYMM_NAME, [1]), T, t0, bvar(2), p)
                        val = lam(T, lam(T, lam(T, lam(f_xy_ty, lam(f_yz_ty, p, name="h2"), name="h1"), name="z"), name="y"), name="x")
                        return (val, [(assoc_thm, "proof_uses")])
                    if (a_arg, b_arg, rhs_cand) == (vx, vy, vx):
                        # h1 : f x y = x, h2 : f y z = y -> f x z = f (f x y) z = f x (f y z) = f x y = x
                        h1_n = apps(const(EQ_SYMM_NAME, [1]), T, bvar(4), apps(op_c, bvar(4), bvar(3)), bvar(1)) if flipped_eq else bvar(1)
                        h2_n = apps(const(EQ_SYMM_NAME, [1]), T, bvar(3), apps(op_c, bvar(3), bvar(2)), bvar(0)) if flipped_eq else bvar(0)
                        t0 = apps(op_c, bvar(4), bvar(2))
                        t1 = apps(op_c, apps(op_c, bvar(4), bvar(3)), bvar(2))
                        t2 = apps(op_c, bvar(4), apps(op_c, bvar(3), bvar(2)))
                        t3 = apps(op_c, bvar(4), bvar(3))
                        s1 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(0), bvar(3)), name="t"), bvar(4), t3, apps(const(EQ_SYMM_NAME, [1]), T, t3, bvar(4), h1_n))
                        assoc_a = apps(const(assoc_thm), bvar(4), bvar(3), bvar(2))
                        s2 = apps(const(EQ_SYMM_NAME, [1]), T, t2, t1, assoc_a) if assoc_flipped else assoc_a
                        s3 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(5), bvar(0)), name="t"), apps(op_c, bvar(3), bvar(2)), bvar(3), h2_n)
                        p = apps(const(EQ_TRANS_NAME, [1]), T, t0, t1, t2, s1, s2)
                        p = apps(const(EQ_TRANS_NAME, [1]), T, t0, t2, t3, p, s3)
                        p = apps(const(EQ_TRANS_NAME, [1]), T, t0, t3, bvar(4), p, h1_n)
                        if flipped_eq:
                            p = apps(const(EQ_SYMM_NAME, [1]), T, t0, bvar(4), p)
                        val = lam(T, lam(T, lam(T, lam(f_xy_ty, lam(f_yz_ty, p, name="h2"), name="h1"), name="z"), name="y"), name="x")
                        return (val, [(assoc_thm, "proof_uses")])
        return None

    if head == "forall":
        var, lhs, rhs = formula[1], formula[2], formula[3]
        if "y" not in _sym_vars(lhs) and rhs == _sym_subst(lhs, {"x": ("var", "y")}):
            # Inside x=5, y=4, z=3, h1=2, h2=1, w=0:
            body = lam(
                T,
                apps(
                    const(EQ_TRANS_NAME, [1]),
                    T,
                    _sym_to_ast(lhs, schema, {"x": 5, var: 0}),
                    _sym_to_ast(lhs, schema, {"x": 4, var: 0}),
                    _sym_to_ast(lhs, schema, {"x": 3, var: 0}),
                    app(bvar(2), bvar(0)),
                    app(bvar(1), bvar(0)),
                ),
                name=var,
            )
            val = lam(T, lam(T, lam(T, lam(f_xy_ty, lam(f_yz_ty, body, name="h2"), name="h1"), name="z"), name="y"), name="x")
            return (val, [])
        return None

    if head == "exists":
        var, lhs, rhs = formula[1], formula[2], formula[3]
        vx, vy, vz = ("var", "x"), ("var", "y"), ("var", var)
        # Match any factor/reachability orientation: f x z = y, f z x = y, f y z = x, f z y = x (or flipped eq)
        for lhs_cand, rhs_cand, eq_flipped in ((lhs, rhs, False), (rhs, lhs, True)):
            if lhs_cand[0] != "op" or len(lhs_cand[2]) != 2:
                continue
            op_name = lhs_cand[1]
            op = ops_map.get(op_name)
            if op is None:
                continue
            a_arg, b_arg = lhs_cand[2]
            mode: str | None = None
            if (a_arg, b_arg, rhs_cand) == (vx, vz, vy):
                mode = "fxz_y"
            elif (a_arg, b_arg, rhs_cand) == (vz, vx, vy):
                mode = "fzx_y"
            elif (a_arg, b_arg, rhs_cand) == (vy, vz, vx):
                mode = "fyz_x"
            elif (a_arg, b_arg, rhs_cand) == (vz, vy, vx):
                mode = "fzy_x"
            if mode is None:
                continue
            assoc_info = _find_or_prove_assoc(client, db, schema, op, ops_map, proved_eqs)
            if assoc_info is None:
                continue
            assoc_thm, assoc_flipped = assoc_info
            op_c = const(op_name)
            # Outer 5 lams: x=4, y=3, z=2, h1=1, h2=0
            pred1 = lam(T, _eq(T, _sym_to_ast(lhs, schema, {"x": 5, "y": 4, var: 0}), _sym_to_ast(rhs, schema, {"x": 5, "y": 4, var: 0})), name="k1")
            goal_xz_1 = prop_formula_to_ast(formula, schema, {"x": 5, "y": 3})
            motive1 = lam(apps(const(EXISTS_NAME, [1]), T, pred1), goal_xz_1, name="_")
            # Inside branch1: x=6, y=5, z=4, h1=3, h2=2, k1=1, hk1=0
            pred2 = lam(T, _eq(T, _sym_to_ast(lhs, schema, {"x": 6, "y": 5, var: 0}), _sym_to_ast(rhs, schema, {"x": 6, "y": 5, var: 0})), name="k2")
            goal_xz_2 = prop_formula_to_ast(formula, schema, {"x": 7, "y": 5})
            motive2 = lam(apps(const(EXISTS_NAME, [1]), T, pred2), goal_xz_2, name="_")
            # Inside branch2: x=8, y=7, z=6, h1=5, h2=4, k1=3, hk1=2, k2=1, hk2=0
            if mode == "fxz_y":
                hk1 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(7), apps(op_c, bvar(8), bvar(3)), bvar(2)) if eq_flipped else bvar(2)
                hk2 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(6), apps(op_c, bvar(7), bvar(1)), bvar(0)) if eq_flipped else bvar(0)
                w_term = apps(op_c, bvar(3), bvar(1))
                t_a = apps(op_c, bvar(8), w_term)
                t_b = apps(op_c, apps(op_c, bvar(8), bvar(3)), bvar(1))
                t_c = apps(op_c, bvar(7), bvar(1))
                assoc_a = apps(const(assoc_thm), bvar(8), bvar(3), bvar(1))
                s1 = assoc_a if assoc_flipped else apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, assoc_a)
                s2 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(0), bvar(2)), name="t"), apps(op_c, bvar(8), bvar(3)), bvar(7), hk1)
                s12 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, s1, s2)
                pf_final = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(6), s12, hk2)
                if eq_flipped:
                    pf_final = apps(const(EQ_SYMM_NAME, [1]), T, t_a, bvar(6), pf_final)
            elif mode == "fzx_y":
                hk1 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(7), apps(op_c, bvar(3), bvar(8)), bvar(2)) if eq_flipped else bvar(2)
                hk2 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(6), apps(op_c, bvar(1), bvar(7)), bvar(0)) if eq_flipped else bvar(0)
                w_term = apps(op_c, bvar(1), bvar(3))
                t_a = apps(op_c, w_term, bvar(8))
                t_b = apps(op_c, bvar(1), apps(op_c, bvar(3), bvar(8)))
                t_c = apps(op_c, bvar(1), bvar(7))
                assoc_a = apps(const(assoc_thm), bvar(1), bvar(3), bvar(8))
                s1 = apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, assoc_a) if assoc_flipped else assoc_a
                s2 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(2), bvar(0)), name="t"), apps(op_c, bvar(3), bvar(8)), bvar(7), hk1)
                s12 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, s1, s2)
                pf_final = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(6), s12, hk2)
                if eq_flipped:
                    pf_final = apps(const(EQ_SYMM_NAME, [1]), T, t_a, bvar(6), pf_final)
            elif mode == "fyz_x":
                # h1: f y k1 = x, h2: f z k2 = y -> f z (f k2 k1) = f (f z k2) k1 = f y k1 = x
                hk1 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(8), apps(op_c, bvar(7), bvar(3)), bvar(2)) if eq_flipped else bvar(2)
                hk2 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(7), apps(op_c, bvar(6), bvar(1)), bvar(0)) if eq_flipped else bvar(0)
                w_term = apps(op_c, bvar(1), bvar(3))
                t_a = apps(op_c, bvar(6), w_term)
                t_b = apps(op_c, apps(op_c, bvar(6), bvar(1)), bvar(3))
                t_c = apps(op_c, bvar(7), bvar(3))
                assoc_a = apps(const(assoc_thm), bvar(6), bvar(1), bvar(3))
                s1 = assoc_a if assoc_flipped else apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, assoc_a)
                s2 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(0), bvar(4)), name="t"), apps(op_c, bvar(6), bvar(1)), bvar(7), hk2)
                s12 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, s1, s2)
                pf_final = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(8), s12, hk1)
                if eq_flipped:
                    pf_final = apps(const(EQ_SYMM_NAME, [1]), T, t_a, bvar(8), pf_final)
            else:  # fzy_x: h1: f k1 y = x, h2: f k2 z = y -> f (f k1 k2) z = f k1 (f k2 z) = f k1 y = x
                hk1 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(8), apps(op_c, bvar(3), bvar(7)), bvar(2)) if eq_flipped else bvar(2)
                hk2 = apps(const(EQ_SYMM_NAME, [1]), T, bvar(7), apps(op_c, bvar(1), bvar(6)), bvar(0)) if eq_flipped else bvar(0)
                w_term = apps(op_c, bvar(3), bvar(1))
                t_a = apps(op_c, w_term, bvar(6))
                t_b = apps(op_c, bvar(3), apps(op_c, bvar(1), bvar(6)))
                t_c = apps(op_c, bvar(3), bvar(7))
                assoc_a = apps(const(assoc_thm), bvar(3), bvar(1), bvar(6))
                s1 = apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, assoc_a) if assoc_flipped else assoc_a
                s2 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, lam(T, apps(op_c, bvar(4), bvar(0)), name="t"), apps(op_c, bvar(1), bvar(6)), bvar(7), hk2)
                s12 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, s1, s2)
                pf_final = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(8), s12, hk1)
                if eq_flipped:
                    pf_final = apps(const(EQ_SYMM_NAME, [1]), T, t_a, bvar(8), pf_final)

            pred_goal = lam(T, _eq(T, _sym_to_ast(lhs, schema, {"x": 9, "y": 7, var: 0}), _sym_to_ast(rhs, schema, {"x": 9, "y": 7, var: 0})), name="k")
            wit_pf = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_goal, w_term, pf_final)
            hk2_ty = _eq(T, _sym_to_ast(lhs, schema, {"x": 6, "y": 5, var: 0}), _sym_to_ast(rhs, schema, {"x": 6, "y": 5, var: 0}))
            branch2 = lam(T, lam(hk2_ty, wit_pf, name="hk2"), name="k2")
            inner_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred2, motive2, branch2, bvar(2))
            hk1_ty = _eq(T, _sym_to_ast(lhs, schema, {"x": 5, "y": 4, var: 0}), _sym_to_ast(rhs, schema, {"x": 5, "y": 4, var: 0}))
            branch1 = lam(T, lam(hk1_ty, inner_elim, name="hk1"), name="k1")
            outer_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred1, motive1, branch1, bvar(1))
            val = lam(T, lam(T, lam(T, lam(f_xy_ty, lam(f_yz_ty, outer_elim, name="h2"), name="h1"), name="z"), name="y"), name="x")
            return (val, [(assoc_thm, "proof_uses")])
        return None

    if head == "and":
        t_l = _build_general_trans_proof(client, db, schema, ops_map, proved_eqs, formula[1])
        t_r = _build_general_trans_proof(client, db, schema, ops_map, proved_eqs, formula[2])
        if t_l is None or t_r is None:
            return None
        pf_l, deps_l = t_l
        pf_r, deps_r = t_r
        p, q = formula[1], formula[2]
        # Inside x=4, y=3, z=2, h1=1, h2=0:
        p_xy = prop_formula_to_ast(p, schema, {"x": 4, "y": 3})
        q_xy = prop_formula_to_ast(q, schema, {"x": 4, "y": 3})
        goal_xz_1 = prop_formula_to_ast(formula, schema, {"x": 5, "y": 3})
        motive1 = lam(apps(const(AND_NAME), p_xy, q_xy), goal_xz_1, name="_")
        # Inside branch1 (hp1=1, hq1=0; x=6, y=5, z=4, h1=3, h2=2):
        p_yz = prop_formula_to_ast(p, schema, {"x": 5, "y": 4})
        q_yz = prop_formula_to_ast(q, schema, {"x": 5, "y": 4})
        goal_xz_2 = prop_formula_to_ast(formula, schema, {"x": 7, "y": 5})
        motive2 = lam(apps(const(AND_NAME), p_yz, q_yz), goal_xz_2, name="_")
        # Inside branch2 (hp2=1, hq2=0; hp1=3, hq1=2; x=8, y=7, z=6):
        p_xz_b = prop_formula_to_ast(p, schema, {"x": 8, "y": 6})
        q_xz_b = prop_formula_to_ast(q, schema, {"x": 8, "y": 6})
        body = apps(
            const(AND_INTRO_NAME),
            p_xz_b,
            q_xz_b,
            apps(pf_l, bvar(8), bvar(7), bvar(6), bvar(3), bvar(1)),
            apps(pf_r, bvar(8), bvar(7), bvar(6), bvar(2), bvar(0)),
        )
        br2 = lam(p_yz, lam(shift_bvars(q_yz, 1, 0), body, name="hq2"), name="hp2")
        elim2 = apps(const(AND_REC_NAME), p_yz, q_yz, motive2, br2, bvar(2))
        br1 = lam(p_xy, lam(shift_bvars(q_xy, 1, 0), elim2, name="hq1"), name="hp1")
        elim1 = apps(const(AND_REC_NAME), p_xy, q_xy, motive1, br1, bvar(1))
        val = lam(T, lam(T, lam(T, lam(f_xy_ty, lam(f_yz_ty, elim1, name="h2"), name="h1"), name="z"), name="y"), name="x")
        return (val, deps_l + deps_r)

    if head == "forall_imp":
        var, f1, f2 = formula[1], formula[2], formula[3]
        # Specialization preorder: ∀ w, P(x, w) -> P(y, w)  (or ∀ w, P(w, x) -> P(w, y))
        if "y" not in prop_formula_free_vars(f1) and f2 == _prop_formula_subst(f1, {"x": ("var", "y")}):
            # Inside x=4, y=3, z=2, h1=1, h2=0; under w=0 -> x=5; under hx=0 -> w=1, h2=2, h1=3
            f1_x_ty = prop_formula_to_ast(f1, schema, {"x": 5, var: 0})
            body = apps(bvar(2), bvar(1), apps(bvar(3), bvar(1), bvar(0)))
            inner = lam(T, lam(f1_x_ty, body, name="hx"), name=var)
            val = lam(T, lam(T, lam(T, lam(f_xy_ty, lam(f_yz_ty, inner, name="h2"), name="h1"), name="z"), name="y"), name="x")
            return (val, [])
        return None

    return None


def _find_subterm_path(term: SymTerm, target: SymTerm) -> list[tuple[int, int, int]] | None:
    """Find a constructor-only path ``[(ctor_idx, arity, child_idx), ...]`` from ``term`` to ``target``."""
    if term == target:
        return []
    if term[0] == "ctor":
        c_idx = term[1]
        args = term[2]
        ar = len(args)
        for r, child in enumerate(args):
            sub = _find_subterm_path(child, target)
            if sub is not None:
                return [(c_idx, ar, r)] + sub
    return None


def _build_path_projector(
    schema: InfiniteSchema,
    path: list[tuple[int, int, int]],
    fallback_ctor_idx: int,
) -> Term:
    """Build ``proj : T -> T`` via ``T.rec.{1}`` extracting the subterm along ``path``.

    Works generically for ANY constructor of ANY arity ``ar >= 1`` and ANY nesting depth.
    """
    T = const(schema.name)
    if not path:
        return lam(T, bvar(0), name="u")

    step_ctor, _step_ar, child_r = path[0]
    rest_proj = _build_path_projector(schema, path[1:], fallback_ctor_idx)
    motive = lam(T, T, name="_")
    fallback = const(schema.ctor_names[fallback_ctor_idx])
    branches: list[Term] = []
    for c_idx, ar in enumerate(schema.arity_sig):
        if c_idx == step_ctor and 0 <= child_r < ar:
            # Inside ar T-lams (x0..x_{ar-1}) followed by ar T-lams (ih0..ih_{ar-1}):
            # x_{child_r} is at bvar(2*ar - 1 - child_r)
            child_var = bvar(2 * ar - 1 - child_r)
            body: Term = child_var if not path[1:] else app(rest_proj, child_var)
        else:
            body = fallback
        for _ in range(ar):
            body = lam(T, body, name="ih")
        for _ in range(ar):
            body = lam(T, body, name="x")
        branches.append(body)
    return lam(T, apps(const(schema.rec_name, [1]), motive, *branches, bvar(0)), name="u")


def _find_or_prove_comm(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
) -> str | None:
    """Find or prove commutativity ``∀ a b : T, f a b = f b a``."""
    v0, v1 = ("var", "v0"), ("var", "v1")
    lhs_sym: SymTerm = ("op", op.name, (v0, v1))
    rhs_sym: SymTerm = ("op", op.name, (v1, v0))
    for eq in proved_eqs:
        if eq.num_vars == 2 and (
            (eq.lhs_sym == lhs_sym and eq.rhs_sym == rhs_sym)
            or (eq.lhs_sym == rhs_sym and eq.rhs_sym == lhs_sym)
        ):
            return eq.name

    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=4)
    for a in samples:
        for b in samples:
            if _sym_reduce(("op", op.name, (a, b)), ops_map) != _sym_reduce(("op", op.name, (b, a)), ops_map):
                return None

    pf, method = prove_equation_by_induction(schema, ops_map, 2, lhs_sym, rhs_sym, proved_eqs, allow_induction=True)
    if pf is None:
        return None
    goal_ast = _build_eq_goal_ast(schema, 2, lhs_sym, rhs_sym)
    tid = _next_id(db, "MG.RelAux.")
    thm_name = f"MG.RelAux.{tid:04d}"
    res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
    if res.get("ok") and not res.get("used_axioms"):
        db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="search")
        proved_eqs.append(ProvedEquation(thm_name, schema.name, 2, lhs_sym, rhs_sym, goal_ast, method))
        return thm_name
    return None


def _build_left_cancellation_proof(
    schema: InfiniteSchema,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    fallback_ctor_idx: int,
) -> Term | None:
    """Generically prove left cancellation ``∀ x a b : T, f x a = f x b -> a = b``
    by structural induction (``T.rec.{0}``) + constructor-path projection (``T.rec.{1}``).

    Completely schema-agnostic: works for ANY inductive schema and ANY left-cancellative ``op``.
    """
    T = const(schema.name)
    op_c = const(op.name)
    cancel_motive = lam(
        T,
        forall_(
            T,
            forall_(
                T,
                arrow(
                    _eq(T, apps(op_c, bvar(2), bvar(1)), apps(op_c, bvar(2), bvar(0))),
                    _eq(T, bvar(1), bvar(0)),
                ),
                name="b",
            ),
            name="a",
        ),
        name="x",
    )

    branches: list[Term] = []
    for c_idx, ar in enumerate(schema.arity_sig):
        c_vars = tuple(("var", f"x{i}") for i in range(ar))
        c_sym: SymTerm = ("ctor", c_idx, c_vars)
        lhs_nf = _sym_reduce(("op", op.name, (c_sym, ("var", "a"))), ops_map)
        rhs_nf = _sym_reduce(("op", op.name, (c_sym, ("var", "b"))), ops_map)

        ctor_c = const(schema.ctor_names[c_idx])
        c_app_h_ty = apps(ctor_c, *(bvar(2 * ar + 1 - i) for i in range(ar))) if ar > 0 else ctor_c
        c_app_body = apps(ctor_c, *(bvar(2 * ar + 2 - i) for i in range(ar))) if ar > 0 else ctor_c
        h_ty = _eq(T, apps(op_c, c_app_h_ty, bvar(1)), apps(op_c, c_app_h_ty, bvar(0)))
        fa_ast = apps(op_c, c_app_body, bvar(2))
        fb_ast = apps(op_c, c_app_body, bvar(1))

        body: Term | None = None
        # Case A: Base reduction directly exposes a and b along an identical constructor path
        path_a = _find_subterm_path(lhs_nf, ("var", "a"))
        path_b = _find_subterm_path(rhs_nf, ("var", "b"))
        if path_a is not None and path_a == path_b:
            if not path_a:
                body = bvar(0)
            else:
                proj = _build_path_projector(schema, path_a, fallback_ctor_idx)
                body = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, proj, fa_ast, fb_ast, bvar(0))
        else:
            # Case B: Inductive step exposes (f x_i a) and (f x_i b) along an identical constructor path
            for i in range(ar):
                target_l: SymTerm = ("op", op.name, (("var", f"x{i}"), ("var", "a")))
                target_r: SymTerm = ("op", op.name, (("var", f"x{i}"), ("var", "b")))
                path_l = _find_subterm_path(lhs_nf, target_l)
                path_r = _find_subterm_path(rhs_nf, target_r)
                if path_l is not None and path_l == path_r:
                    if not path_l:
                        eq_sub: Term = bvar(0)
                    else:
                        proj = _build_path_projector(schema, path_l, fallback_ctor_idx)
                        eq_sub = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, proj, fa_ast, fb_ast, bvar(0))
                    # ih_i is at bvar(ar + 2 - i), a is bvar(2), b is bvar(1)
                    body = apps(bvar(ar + 2 - i), bvar(2), bvar(1), eq_sub)
                    break

        if body is None:
            return None

        br = lam(T, lam(T, lam(h_ty, body, name="h"), name="b"), name="a")
        for i in range(ar - 1, -1, -1):
            ih_ty = forall_(
                T,
                forall_(
                    T,
                    arrow(
                        _eq(T, apps(op_c, bvar(ar + 1), bvar(1)), apps(op_c, bvar(ar + 1), bvar(0))),
                        _eq(T, bvar(1), bvar(0)),
                    ),
                    name="b",
                ),
                name="a",
            )
            br = lam(ih_ty, br, name=f"ih{i}")
        for i in range(ar - 1, -1, -1):
            br = lam(T, br, name=f"x{i}")
        branches.append(br)

    return lam(T, apps(const(schema.rec_name, [0]), cancel_motive, *branches, bvar(0)), name="x")


def _build_zero_sum_free_left_proof(
    schema: InfiniteSchema,
    op: RecursiveOp,
    ops_map: dict[str, RecursiveOp],
    e_idx: int,
) -> Term | None:
    """Generically prove the zero-sum-free property ``∀ a b : T, f a b = e -> a = e``
    by structural case analysis (``T.rec.{0}``) + constructor disjointness (``T.rec.{1}``).

    Completely schema-agnostic: works for ANY inductive schema and ANY nullary identity ``c_{e_idx}``.
    """
    T = const(schema.name)
    op_c = const(op.name)
    e_ast = const(schema.ctor_names[e_idx])
    e_sym: SymTerm = ("ctor", e_idx, ())

    zleft_motive = lam(
        T,
        forall_(
            T,
            arrow(_eq(T, apps(op_c, bvar(1), bvar(0)), e_ast), _eq(T, bvar(1), e_ast)),
            name="b",
        ),
        name="a",
    )

    branches: list[Term] = []
    for c_idx, ar in enumerate(schema.arity_sig):
        if c_idx == e_idx:
            # Nullary identity constructor: goal is Eq T e e
            br = lam(T, lam(_eq(T, apps(op_c, e_ast, bvar(0)), e_ast), _refl(T, e_ast), name="h"), name="b")
            branches.append(br)
            continue

        c_vars = tuple(("var", f"x{i}") for i in range(ar))
        c_sym: SymTerm = ("ctor", c_idx, c_vars)
        lhs_nf = _sym_reduce(("op", op.name, (c_sym, ("var", "b"))), ops_map)

        ctor_c = const(schema.ctor_names[c_idx])
        c_app_h_ty = apps(ctor_c, *(bvar(2 * ar - i) for i in range(ar))) if ar > 0 else ctor_c
        lhs_h_ty = apps(op_c, c_app_h_ty, bvar(0))
        neq_pf = _build_neq_proof(schema, lhs_nf, e_sym, lhs_h_ty, e_ast)
        if neq_pf is None:
            return None

        c_app_motive = apps(ctor_c, *(bvar(2 * ar + 2 - i) for i in range(ar))) if ar > 0 else ctor_c
        body = apps(
            const(FALSE_REC_NAME, [0]),
            lam(const(FALSE_NAME), _eq(T, c_app_motive, e_ast), name="_"),
            app(shift_bvars(neq_pf, 1, 0), bvar(0)),
        )
        br = lam(T, lam(_eq(T, lhs_h_ty, e_ast), body, name="h"), name="b")
        for i in range(ar - 1, -1, -1):
            ih_ty = forall_(
                T,
                arrow(_eq(T, apps(op_c, bvar(ar), bvar(0)), e_ast), _eq(T, bvar(ar), e_ast)),
                name="b",
            )
            br = lam(ih_ty, br, name=f"ih{i}")
        for i in range(ar - 1, -1, -1):
            br = lam(T, br, name=f"x{i}")
        branches.append(br)

    return lam(T, apps(const(schema.rec_name, [0]), zleft_motive, *branches, bvar(0)), name="a")


def _build_general_antisymm_proof(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops_map: dict[str, RecursiveOp],
    proved_eqs: list[ProvedEquation],
    formula: PropFormula,
) -> tuple[Term, list[tuple[str, str]]] | None:
    """Build a closed F1 proof term for ``∀ x y : T, [[formula]](x, y) -> [[formula]](y, x) -> Eq T x y``.

    Uses a completely schema-agnostic algebraic proof for factor orders ``Exists z, f x z = y``
    (or duals / commutative left-factor orders ``Exists z, f z x = y``) from 4 generic lemmas:
      1. Associativity: ``f (f a b) c = f a (f b c)``
      2. Right identity ``e``: ``f x e = x``
      3. Left cancellation: ``∀ x a b, f x a = f x b -> a = b``
      4. Zero-sum-free at ``e``: ``∀ a b, f a b = e -> a = e``
    """
    T = const(schema.name)
    head = formula[0]
    f_xy_ty = prop_formula_to_ast(formula, schema, {"x": 1, "y": 0})
    f_yx_ty = prop_formula_to_ast(prop_formula_swap_xy(formula), schema, {"x": 2, "y": 1})

    if head == "exists":
        var, lhs, rhs = formula[1], formula[2], formula[3]
        vx, vy, vz = ("var", "x"), ("var", "y"), ("var", var)
        for lhs_cand, rhs_cand, eq_flipped in ((lhs, rhs, False), (rhs, lhs, True)):
            if lhs_cand[0] != "op" or len(lhs_cand[2]) != 2:
                continue
            op_name = lhs_cand[1]
            op = ops_map.get(op_name)
            if op is None:
                continue
            a_arg, b_arg = lhs_cand[2]
            mode: str | None = None
            if (a_arg, b_arg, rhs_cand) == (vx, vz, vy):
                mode = "fxz_y"
            elif (a_arg, b_arg, rhs_cand) == (vy, vz, vx):
                mode = "fyz_x"
            elif (a_arg, b_arg, rhs_cand) == (vz, vx, vy):
                mode = "fzx_y"
            elif (a_arg, b_arg, rhs_cand) == (vz, vy, vx):
                mode = "fzy_x"
            if mode is None:
                continue

            # For left-factor orders f z x = y / f z y = x, reduce to right-factor via commutativity if available
            comm_thm: str | None = None
            if mode in ("fzx_y", "fzy_x"):
                comm_thm = _find_or_prove_comm(client, db, schema, op, ops_map, proved_eqs)
                if comm_thm is None:
                    continue

            id_info = _find_or_prove_identity(client, db, schema, op, ops_map, proved_eqs, "right")
            assoc_info = _find_or_prove_assoc(client, db, schema, op, ops_map, proved_eqs)
            if id_info is None or assoc_info is None:
                continue
            id_thm, e_ctor_name, id_flipped = id_info
            assoc_thm, assoc_flipped = assoc_info
            e_idx = schema.ctor_names.index(e_ctor_name)

            cancel_pf = _build_left_cancellation_proof(schema, op, ops_map, e_idx)
            if cancel_pf is None:
                continue
            zleft_pf = _build_zero_sum_free_left_proof(schema, op, ops_map, e_idx)
            if zleft_pf is None:
                continue

            op_c = const(op_name)
            e_ast = const(e_ctor_name)

            # Prove ∀ x y, R x y -> R y x -> Eq T x y
            # Outer 4 lams: x=3, y=2, h1=1, h2=0
            pred1 = lam(
                T,
                _eq(
                    T,
                    _sym_to_ast(lhs, schema, {"x": 4, "y": 3, var: 0}),
                    _sym_to_ast(rhs, schema, {"x": 4, "y": 3, var: 0}),
                ),
                name="k1",
            )
            motive1 = lam(apps(const(EXISTS_NAME, [1]), T, pred1), _eq(T, bvar(4), bvar(3)), name="_")
            # Inside branch1 (k1=1, hk1=0; x=5, y=4, h1=3, h2=2):
            pred2 = lam(
                T,
                _eq(
                    T,
                    _sym_to_ast(lhs, schema, {"x": 5, "y": 6, var: 0}),
                    _sym_to_ast(rhs, schema, {"x": 5, "y": 6, var: 0}),
                ),
                name="k2",
            )
            motive2 = lam(apps(const(EXISTS_NAME, [1]), T, pred2), _eq(T, bvar(6), bvar(5)), name="_")
            # Inside branch2 (k2=1, hk2=0; k1=3, hk1=2; x=7, y=6, h1=5, h2=4):
            is_dual = mode in ("fyz_x", "fzy_x")
            if not is_dual:
                k_xy, hk_xy_raw = bvar(3), bvar(2)
                k_yx, hk_yx_raw = bvar(1), bvar(0)
            else:
                k_xy, hk_xy_raw = bvar(1), bvar(0)
                k_yx, hk_yx_raw = bvar(3), bvar(2)

            if comm_thm is None:
                hk_xy = (
                    apps(const(EQ_SYMM_NAME, [1]), T, bvar(6), apps(op_c, bvar(7), k_xy), hk_xy_raw)
                    if eq_flipped
                    else hk_xy_raw
                )
                hk_yx = (
                    apps(const(EQ_SYMM_NAME, [1]), T, bvar(7), apps(op_c, bvar(6), k_yx), hk_yx_raw)
                    if eq_flipped
                    else hk_yx_raw
                )
            else:
                hk_xy_l = (
                    apps(const(EQ_SYMM_NAME, [1]), T, bvar(6), apps(op_c, k_xy, bvar(7)), hk_xy_raw)
                    if eq_flipped
                    else hk_xy_raw
                )
                hk_yx_l = (
                    apps(const(EQ_SYMM_NAME, [1]), T, bvar(7), apps(op_c, k_yx, bvar(6)), hk_yx_raw)
                    if eq_flipped
                    else hk_yx_raw
                )
                hk_xy = apps(
                    const(EQ_TRANS_NAME, [1]),
                    T,
                    apps(op_c, bvar(7), k_xy),
                    apps(op_c, k_xy, bvar(7)),
                    bvar(6),
                    apps(const(comm_thm), bvar(7), k_xy),
                    hk_xy_l,
                )
                hk_yx = apps(
                    const(EQ_TRANS_NAME, [1]),
                    T,
                    apps(op_c, bvar(6), k_yx),
                    apps(op_c, k_yx, bvar(6)),
                    bvar(7),
                    apps(const(comm_thm), bvar(6), k_yx),
                    hk_yx_l,
                )

            # Step 1: f x (f k_xy k_yx) = f (f x k_xy) k_yx = f y k_yx = x = f x e
            t_a = apps(op_c, bvar(7), apps(op_c, k_xy, k_yx))
            t_b = apps(op_c, apps(op_c, bvar(7), k_xy), k_yx)
            t_c = apps(op_c, bvar(6), k_yx)
            t_d = apps(op_c, bvar(7), e_ast)
            assoc_a = apps(const(assoc_thm), bvar(7), k_xy, k_yx)
            s1 = assoc_a if assoc_flipped else apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, assoc_a)
            s2 = apps(
                const(CONGR_ARG_NAME, [1, 1]),
                T,
                T,
                lam(T, apps(op_c, bvar(0), shift_bvars(k_yx, 1, 0)), name="t"),
                apps(op_c, bvar(7), k_xy),
                bvar(6),
                hk_xy,
            )
            id_x = app(const(id_thm), bvar(7))
            s4 = id_x if id_flipped else apps(const(EQ_SYMM_NAME, [1]), T, t_d, bvar(7), id_x)
            eq_sum = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, s1, s2)
            eq_sum = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(7), eq_sum, hk_yx)
            eq_sum = apps(const(EQ_TRANS_NAME, [1]), T, t_a, bvar(7), t_d, eq_sum, s4)

            # Step 2: left cancellation -> f k_xy k_yx = e
            eq_k_sum = apps(cancel_pf, bvar(7), apps(op_c, k_xy, k_yx), e_ast, eq_sum)
            # Step 3: zero-sum-free -> k_xy = e
            eq_k0 = apps(zleft_pf, k_xy, k_yx, eq_k_sum)
            # Step 4: x = f x e = f x k_xy = y
            step_x1 = s4  # x = f x e
            step_x2 = apps(
                const(CONGR_ARG_NAME, [1, 1]),
                T,
                T,
                lam(T, apps(op_c, bvar(8), bvar(0)), name="t"),
                e_ast,
                k_xy,
                apps(const(EQ_SYMM_NAME, [1]), T, k_xy, e_ast, eq_k0),
            )
            pf_xy = apps(const(EQ_TRANS_NAME, [1]), T, bvar(7), t_d, apps(op_c, bvar(7), k_xy), step_x1, step_x2)
            pf_xy = apps(const(EQ_TRANS_NAME, [1]), T, bvar(7), apps(op_c, bvar(7), k_xy), bvar(6), pf_xy, hk_xy)

            hk2_ty = _eq(
                T,
                _sym_to_ast(lhs, schema, {"x": 5, "y": 6, var: 0}),
                _sym_to_ast(rhs, schema, {"x": 5, "y": 6, var: 0}),
            )
            br2 = lam(T, lam(hk2_ty, pf_xy, name="hk2"), name="k2")
            elim2 = apps(const(EXISTS_REC_NAME, [1]), T, pred2, motive2, br2, bvar(2))
            hk1_ty = _eq(
                T,
                _sym_to_ast(lhs, schema, {"x": 4, "y": 3, var: 0}),
                _sym_to_ast(rhs, schema, {"x": 4, "y": 3, var: 0}),
            )
            br1 = lam(T, lam(hk1_ty, elim2, name="hk1"), name="k1")
            elim1 = apps(const(EXISTS_REC_NAME, [1]), T, pred1, motive1, br1, bvar(1))
            val = lam(T, lam(T, lam(f_xy_ty, lam(f_yx_ty, elim1, name="h2"), name="h1"), name="y"), name="x")
            extra_deps = [(id_thm, "proof_uses"), (assoc_thm, "proof_uses")]
            if comm_thm is not None:
                extra_deps.append((comm_thm, "proof_uses"))
            return (val, extra_deps)

    return None


def _define_general_prop_relation(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    formula: PropFormula,
) -> tuple[str, str] | None:
    """Declare a general ``PropFormula`` as ``MG.PropRel.XXXX : T -> T -> Prop`` in Lean F1."""
    T = const(schema.name)
    rel_ty = arrow(T, arrow(T, PROP))
    body_ast = prop_formula_to_ast(formula, schema, {"x": 1, "y": 0})
    rel_val = lam(T, lam(T, body_ast, name="y"), name="x")
    formula_str = prop_formula_to_str(formula, schema)

    rid = _next_id(db, "MG.PropRel.")
    rel_name = f"MG.PropRel.{rid:04d}"
    res = client.check_decl(define_decl(rel_name, rel_ty, rel_val), commit=True)
    if not res.get("ok") or res.get("used_axioms"):
        return None
    deps = [(schema.name, "type_uses")] + [(op_n, "proof_uses") for op_n in sorted(prop_formula_ops(formula))]
    db.record_declaration(
        "def",
        rel_name,
        rel_ty,
        value_ast=rel_val,
        used_axioms=[],
        origin="search",
        dependencies=deps,
    )
    return (rel_name, formula_str)


def discover_general_prop_relations(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    proved_eqs: list[ProvedEquation],
    *,
    max_term_size: int = 4,
    include_base_ctors: bool = True,
    include_not: bool = True,
    include_and: bool = True,
    grammar_depth: int = 1,
    max_depth2_base: int = 6,
    max_relations: int = 24,
) -> tuple[list[DiscoveredRelation], dict[str, Any]]:
    """True template-free general ``Prop`` relation discovery, proof, and explicit refutation.

    1. Bottom-up enumerates general ``PropFormula`` relations from ``{x, y, z}`` + ``ops``
       using ``Eq``, ``Exists``, ``forall``, ``Not``, ``And`` (and when ``grammar_depth >= 2``,
       depth-2 relational composition ``Exists w, P(x, w) /\\ Q(w, y)``, joinability/meetability,
       and universal-implication specialization ``forall w, P(x, w) -> P(y, w)``).
    2. Deduplicates observationally and discards trivial relations (always True, always False, ``Eq x y``).
    3. Proves reflexivity, symmetry, transitivity, antisymmetry via generic proof dispatch.
    4. When empirically non-symmetric, constructs and Lean-verifies an explicit F1 ``NotSymm``
       counterexample proof (never inferring non-symmetry from proof failure!).
    5. Classifies strictly as:
       ``equivalence`` | ``partial_order`` | ``non_symmetric_preorder`` |
       ``preorder_symm_undetermined`` | ``symmetric_non_transitive`` |
       ``reflexive`` | ``transitive`` | ``other``.
    """
    ensure_f1_eq_helpers(client, db)
    ops_map = {o.name: o for o in ops}
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
    witness_pool = enumerate_closed_samples(schema, max_depth=4, max_samples=20)
    mutable_eqs = list(proved_eqs)

    survivors, enum_stats = enumerate_general_prop_relations(
        schema,
        ops,
        max_term_size=max_term_size,
        include_base_ctors=include_base_ctors,
        include_not=include_not,
        include_and=include_and,
        grammar_depth=grammar_depth,
        max_depth2_base=max_depth2_base,
        samples=samples,
        witness_pool=witness_pool,
    )

    T = const(schema.name)
    discovered: list[DiscoveredRelation] = []

    if grammar_depth >= 2 and len(survivors) > max_relations:
        d1_items = [item for item in survivors if item[0][0] not in ("exists_and", "forall_imp")]
        d2_items = [item for item in survivors if item[0][0] in ("exists_and", "forall_imp")]
        d2_quota = min(len(d2_items), max(1, max_relations // 3))
        d1_quota = max_relations - d2_quota
        selected_survivors = d1_items[:d1_quota] + d2_items[:d2_quota]
    else:
        selected_survivors = survivors[:max_relations]

    for formula, stats in selected_survivors:
        defined = _define_general_prop_relation(client, db, schema, formula)
        if defined is None:
            continue
        rel_name, formula_str = defined
        R = const(rel_name)
        op_names_sorted = sorted(prop_formula_ops(formula))
        primary_op = op_names_sorted[0] if op_names_sorted else ""

        # 1. Reflexivity
        refl_thm: str | None = None
        if stats["empirical_refl"]:
            r_res = _build_general_refl_proof(client, db, schema, ops_map, mutable_eqs, formula, samples)
            if r_res is not None:
                pf_refl, extra_deps = r_res
                refl_ty = forall_(T, apps(R, bvar(0), bvar(0)), name="x")
                refl_thm = _commit_rel_thm(
                    client, db, refl_ty, pf_refl, [(schema.name, "type_uses"), (rel_name, "type_uses")] + extra_deps
                )

        # 2. Symmetry OR Explicit Lean F1 NotSymm Refutation
        symm_thm: str | None = None
        not_symm_thm: str | None = None
        not_symm_witness: tuple[str, str] | None = None
        if stats["empirical_symm"]:
            pf_symm = _build_general_symm_proof(schema, ops_map, mutable_eqs, formula)
            if pf_symm is not None:
                symm_ty = forall_(
                    T,
                    forall_(T, arrow(apps(R, bvar(1), bvar(0)), apps(R, bvar(0), bvar(1))), name="y"),
                    name="x",
                )
                symm_thm = _commit_rel_thm(
                    client, db, symm_ty, pf_symm, [(schema.name, "type_uses"), (rel_name, "type_uses")]
                )
        else:
            ns_res = prove_not_symm_counterexample(
                client,
                db,
                schema,
                ops_map,
                mutable_eqs,
                rel_name,
                formula,
                stats.get("asym_counterexamples", []),
                samples,
                witness_pool,
            )
            if ns_res is not None:
                not_symm_thm, not_symm_witness = ns_res

        # 3. Transitivity
        trans_thm: str | None = None
        if stats["empirical_trans"]:
            t_res = _build_general_trans_proof(client, db, schema, ops_map, mutable_eqs, formula)
            if t_res is not None:
                pf_trans, extra_deps = t_res
                trans_ty = forall_(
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
                trans_thm = _commit_rel_thm(
                    client, db, trans_ty, pf_trans, [(schema.name, "type_uses"), (rel_name, "type_uses")] + extra_deps
                )

        # 4. Antisymmetry
        antisymm_thm: str | None = None
        if stats["empirical_antisymm"]:
            a_res = _build_general_antisymm_proof(client, db, schema, ops_map, mutable_eqs, formula)
            if a_res is not None:
                pf_anti, extra_deps = a_res
                anti_ty = forall_(
                    T,
                    forall_(
                        T,
                        arrow(
                            apps(R, bvar(1), bvar(0)),
                            arrow(apps(R, bvar(0), bvar(1)), _eq(T, bvar(1), bvar(0))),
                        ),
                        name="y",
                    ),
                    name="x",
                )
                antisymm_thm = _commit_rel_thm(
                    client, db, anti_ty, pf_anti, [(schema.name, "type_uses"), (rel_name, "type_uses")] + extra_deps
                )

        # 5. Strict classification (§8: NEVER "strict preorder", NEVER infer non-symmetry from proof failure!)
        if refl_thm and symm_thm and trans_thm:
            classification = "equivalence"
        elif refl_thm and trans_thm and antisymm_thm:
            classification = "partial_order"
        elif refl_thm and trans_thm and not_symm_thm:
            classification = "non_symmetric_preorder"
        elif refl_thm and trans_thm:
            classification = "preorder_symm_undetermined"
        elif symm_thm and not trans_thm:
            classification = "symmetric_non_transitive"
        elif refl_thm:
            classification = "reflexive"
        elif trans_thm:
            classification = "transitive"
        else:
            classification = "other"

        # Strip raw SymTerm counterexamples from JSON-serializable sample_stats
        clean_stats = {k: v for k, v in stats.items() if k != "asym_counterexamples"}
        clean_stats["asym_counterexample_count"] = len(stats.get("asym_counterexamples", []))

        discovered.append(
            DiscoveredRelation(
                name=rel_name,
                kind=formula[0],
                schema_name=schema.name,
                op_name=primary_op,
                formula=formula_str,
                sample_stats=clean_stats,
                refl_thm=refl_thm,
                symm_thm=symm_thm,
                trans_thm=trans_thm,
                antisymm_thm=antisymm_thm,
                not_symm_thm=not_symm_thm,
                not_symm_witness=not_symm_witness,
                compat_thm=None,
                classification=classification,
                used_axioms=[],
                is_template_free=True,
            )
        )

    return discovered, enum_stats
