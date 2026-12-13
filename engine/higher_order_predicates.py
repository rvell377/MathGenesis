"""Higher-Order Predicate Abstraction (`MG.Pred.IsHom`), Polymorphic Composition
Theorem (`MG.Pred.IsHom_comp`), and Template-Free Canonical Deduplicated
Cross-Type Homomorphism Discovery on Foundation-1.

Key guarantees:
  1. `MG.Pred.IsHom` is declared ONCE as a higher-order predicate over `Sort 1`
     types and binary operations.
  2. `MG.Pred.IsHom_comp` is proved ONCE in zero-axiom `F1` (`used_axioms == []`).
  3. Cross-type equations are discovered from a generic typed term grammar with
     NO hardcoded homomorphism template, deduplicating `(x, y) <-> (y, x)`
     variable swaps and symmetric `(lhs, rhs)` pairs so each distinct
     `(map, op_src, op_dst)` homomorphism is counted exactly once.
  4. Composable concrete homomorphism pairs `(h, k)` instantiate `MG.Pred.IsHom_comp`
     in a single application step (`1` step).
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import Any

from engine.ast_types import (
    PROP,
    TYPE0,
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
    CrossTypeMap,
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    SymTerm,
    _enumerate_branch_terms,
    _eval_cross_map,
    _prove_branch_eq_custom,
    _sym_reduce,
    _sym_subst,
    _sym_to_ast_with_custom,
    enumerate_closed_samples,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import CONGR_ARG_NAME, EQ_NAME, EQ_SYMM_NAME, EQ_TRANS_NAME

ISHOM_NAME = "MG.Pred.IsHom"
ISHOM_COMP_NAME = "MG.Pred.IsHom_comp"

GTerm = tuple[Any, ...]


@dataclass(frozen=True)
class DiscoveredHomomorphism:
    """A canonically deduplicated, Lean-verified binary homomorphism."""

    theorem_name: str
    map_name: str
    src_schema: str
    dst_schema: str
    op_src: str
    op_dst: str
    lhs: str
    rhs: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "theorem_name": self.theorem_name,
            "map": self.map_name,
            "src_schema": self.src_schema,
            "dst_schema": self.dst_schema,
            "op_src": self.op_src,
            "op_dst": self.op_dst,
            "lhs": self.lhs,
            "rhs": self.rhs,
        }


# ---------------------------------------------------------------------------
# 1. Higher-Order Predicate `MG.Pred.IsHom` & Polymorphic `MG.Pred.IsHom_comp`
# ---------------------------------------------------------------------------


def ensure_ishom_predicate_and_comp(
    client: KernelClient,
    db: KnowledgeDB,
) -> dict[str, Any]:
    """Declare `MG.Pred.IsHom` and prove `MG.Pred.IsHom_comp` ONCE in F1 (`used_axioms == []`)."""
    ensure_f1_eq_helpers(client, db)
    info: dict[str, Any] = {
        "ishom_name": ISHOM_NAME,
        "ishom_comp_name": ISHOM_COMP_NAME,
        "ishom_ok": False,
        "ishom_comp_ok": False,
        "used_axioms": [],
    }

    # --- MG.Pred.IsHom ---
    if db.get_declaration(ISHOM_NAME) is None:
        # Type: ∀ (A B : Type 0) (f : A->A->A) (g : B->B->B) (h : A->B), Prop
        f_ty = arrow(bvar(1), arrow(bvar(1), bvar(1)))
        g_ty = arrow(bvar(1), arrow(bvar(1), bvar(1)))
        h_ty = arrow(bvar(3), bvar(2))
        ishom_ty = forall_(
            TYPE0,
            forall_(
                TYPE0,
                forall_(f_ty, forall_(g_ty, forall_(h_ty, PROP, name="h"), name="g"), name="f"),
                name="B",
            ),
            name="A",
        )
        # Body inside 5 lams (A=4, B=3, f=2, g=1, h=0) + 2 foralls (x=1, y=0):
        # A=6, B=5, f=4, g=3, h=2, x=1, y=0
        eq_body = apps(
            const(EQ_NAME, [1]),
            bvar(5),
            app(bvar(2), apps(bvar(4), bvar(1), bvar(0))),
            apps(bvar(3), app(bvar(2), bvar(1)), app(bvar(2), bvar(0))),
        )
        ishom_val = lam(
            TYPE0,
            lam(
                TYPE0,
                lam(
                    f_ty,
                    lam(
                        g_ty,
                        lam(
                            h_ty,
                            forall_(bvar(4), forall_(bvar(5), eq_body, name="y"), name="x"),
                            name="h",
                        ),
                        name="g",
                    ),
                    name="f",
                ),
                name="B",
            ),
            name="A",
        )
        res = client.check_decl(define_decl(ISHOM_NAME, ishom_ty, ishom_val), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            raise RuntimeError(f"Failed to declare {ISHOM_NAME}: {res}")
        db.record_declaration("def", ISHOM_NAME, ishom_ty, value_ast=ishom_val, used_axioms=[], origin="abstraction")
    info["ishom_ok"] = True

    # --- MG.Pred.IsHom_comp ---
    if db.get_declaration(ISHOM_COMP_NAME) is None:
        # Binders: A(0), B(1), C(2), f(3), g(4), p(5), h(6), k(7), hh(8), hk(9)
        f_ty = arrow(bvar(2), arrow(bvar(2), bvar(2)))  # depth 3: A=2
        g_ty = arrow(bvar(2), arrow(bvar(2), bvar(2)))  # depth 4: B=2
        p_ty = arrow(bvar(2), arrow(bvar(2), bvar(2)))  # depth 5: C=2
        h_ty = arrow(bvar(5), bvar(4))                  # depth 6: A=5, B=4
        k_ty = arrow(bvar(5), bvar(4))                  # depth 7: B=5, C=4
        hh_ty = apps(const(ISHOM_NAME), bvar(7), bvar(6), bvar(4), bvar(3), bvar(1))  # depth 8
        hk_ty = apps(const(ISHOM_NAME), bvar(7), bvar(6), bvar(4), bvar(3), bvar(1))  # depth 9

        # Depth 10: A=9, B=8, C=7, f=6, g=5, p=4, h=3, k=2, hh=1, hk=0
        kh_lam = lam(bvar(9), app(bvar(3), app(bvar(4), bvar(0))), name="x")
        concl = apps(const(ISHOM_NAME), bvar(9), bvar(7), bvar(6), bvar(4), kh_lam)

        comp_ty = forall_(
            TYPE0,
            forall_(
                TYPE0,
                forall_(
                    TYPE0,
                    forall_(
                        f_ty,
                        forall_(
                            g_ty,
                            forall_(
                                p_ty,
                                forall_(
                                    h_ty,
                                    forall_(
                                        k_ty,
                                        forall_(hh_ty, forall_(hk_ty, concl, name="hk"), name="hh"),
                                        name="k",
                                    ),
                                    name="h",
                                ),
                                name="p",
                            ),
                            name="g",
                        ),
                        name="f",
                    ),
                    name="C",
                ),
                name="B",
            ),
            name="A",
        )

        # Proof body at depth 12 (A=11, B=10, C=9, f=8, g=7, p=6, h=5, k=4, hh=3, hk=2, x=1, y=0)
        hx = app(bvar(5), bvar(1))
        hy = app(bvar(5), bvar(0))
        fxy = apps(bvar(8), bvar(1), bvar(0))
        hfxy = app(bvar(5), fxy)
        ghxhy = apps(bvar(7), hx, hy)
        lhs = app(bvar(4), hfxy)
        mid = app(bvar(4), ghxhy)
        rhs = apps(bvar(6), app(bvar(4), hx), app(bvar(4), hy))
        step1 = apps(
            const(CONGR_ARG_NAME, [1, 1]),
            bvar(10),
            bvar(9),
            bvar(4),
            hfxy,
            ghxhy,
            apps(bvar(3), bvar(1), bvar(0)),
        )
        step2 = apps(bvar(2), hx, hy)
        inner_pf = apps(const(EQ_TRANS_NAME, [1]), bvar(9), lhs, mid, rhs, step1, step2)

        comp_val = lam(
            TYPE0,
            lam(
                TYPE0,
                lam(
                    TYPE0,
                    lam(
                        f_ty,
                        lam(
                            g_ty,
                            lam(
                                p_ty,
                                lam(
                                    h_ty,
                                    lam(
                                        k_ty,
                                        lam(
                                            hh_ty,
                                            lam(
                                                hk_ty,
                                                lam(bvar(9), lam(bvar(10), inner_pf, name="y"), name="x"),
                                                name="hk",
                                            ),
                                            name="hh",
                                        ),
                                        name="k",
                                    ),
                                    name="h",
                                ),
                                name="p",
                            ),
                            name="g",
                        ),
                        name="f",
                    ),
                    name="C",
                ),
                name="B",
            ),
            name="A",
        )
        res_c = client.check_decl(prove_decl(ISHOM_COMP_NAME, comp_ty, comp_val), commit=True)
        if not res_c.get("ok") or res_c.get("used_axioms"):
            raise RuntimeError(f"Failed to prove {ISHOM_COMP_NAME}: {res_c}")
        db.record_declaration(
            "theorem",
            ISHOM_COMP_NAME,
            comp_ty,
            value_ast=comp_val,
            used_axioms=[],
            origin="abstraction",
            dependencies=[(ISHOM_NAME, "type_uses")],
        )
    info["ishom_comp_ok"] = True
    return info


# ---------------------------------------------------------------------------
# 2. Template-Free Canonical Deduplicated Cross-Type Homomorphism Discovery
# ---------------------------------------------------------------------------


def synthesize_cross_maps(
    client: KernelClient,
    db: KnowledgeDB,
    schema_src: InfiniteSchema,
    schema_dst: InfiniteSchema,
    ops_dst: list[RecursiveOp],
    *,
    max_maps: int = 4,
    start_map_id: int = 1,
) -> list[CrossTypeMap]:
    """Synthesize non-constant recursive maps `h : T_src -> T_dst` via `T_src.rec.{1}`."""
    T1 = const(schema_src.name)
    T2 = const(schema_dst.name)
    ops_dst_map = {o.name: o for o in ops_dst}
    samples_src = enumerate_closed_samples(schema_src, max_depth=2, max_samples=6)
    dst_b2 = [o for o in ops_dst if o.arity == 2]

    branch_opts: list[list[SymTerm]] = []
    for c_ar in schema_src.arity_sig:
        if c_ar == 0:
            opts = _enumerate_branch_terms(schema_dst, [], max_size=2)[:4]
        else:
            ih_vars = [f"ih{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema_dst, ih_vars, max_size=c_ar + 1)
            if c_ar == 2:
                for b_op in dst_b2[:2]:
                    opts.append(("op", b_op.name, (("var", "ih0"), ("var", "ih1"))))
                    for d_idx, d_ar in enumerate(schema_dst.arity_sig):
                        if d_ar == 1:
                            opts.append(("ctor", d_idx, (("op", b_op.name, (("var", "ih0"), ("var", "ih1"))),)))
            opts = [t for t in opts if all(f"ih{i}" in str(t) for i in range(c_ar))][:6]
        branch_opts.append(opts)

    maps: list[CrossTypeMap] = []
    seen_sigs: set[tuple[SymTerm, ...]] = set()
    mid = start_map_id
    for combo in product(*branch_opts):
        if len(maps) >= max_maps:
            break
        while db.get_declaration(f"MG.GMap.{mid:04d}") is not None:
            mid += 1
        m_name = f"MG.GMap.{mid:04d}"
        tmp_map = CrossTypeMap(m_name, schema_src.name, schema_dst.name, combo)
        sig = tuple(_eval_cross_map(s, tmp_map, ops_dst_map) for s in samples_src)
        if len(set(sig)) <= 1 or sig in seen_sigs:
            continue
        motive = lam(T1, T2, name="_")
        minors: list[Term] = []
        for c_idx, c_ar in enumerate(schema_src.arity_sig):
            var_to_ast = {f"ih{i}": bvar(c_ar - 1 - i) for i in range(c_ar)}
            body = _sym_to_ast_with_custom(combo[c_idx], schema_dst, var_to_ast)
            for i in range(c_ar - 1, -1, -1):
                body = lam(T2, body, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                body = lam(T1, body, name=f"x{i}")
            minors.append(body)
        val_ast = lam(T1, apps(const(schema_src.rec_name, [1]), motive, *minors, bvar(0)), name="x")
        ty = arrow(T1, T2)
        res = client.check_decl(define_decl(m_name, ty, val_ast), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            continue
        db.record_declaration("def", m_name, ty, value_ast=val_ast, used_axioms=[], origin="search")
        seen_sigs.add(sig)
        maps.append(tmp_map)
        mid += 1
    return maps


def _enumerate_t2_terms(max_size: int = 5) -> list[GTerm]:
    """Generic typed term grammar for expressions of type T2 (NO homomorphism template)."""
    t1_by_sz: dict[int, list[GTerm]] = {1: [("v", "x"), ("v", "y")]}
    t2_by_sz: dict[int, list[GTerm]] = {}
    for sz in range(2, max_size + 1):
        cur_t1: list[GTerm] = []
        for sa in range(1, sz - 1):
            sb = sz - 1 - sa
            for a in t1_by_sz.get(sa, []):
                for b in t1_by_sz.get(sb, []):
                    cur_t1.append(("f", a, b))
        if cur_t1:
            t1_by_sz[sz] = cur_t1

        cur_t2: list[GTerm] = []
        for a in t1_by_sz.get(sz - 1, []):
            cur_t2.append(("h", a))
        for su in range(1, sz - 1):
            sv = sz - 1 - su
            for u in t2_by_sz.get(su, []):
                for v in t2_by_sz.get(sv, []):
                    cur_t2.append(("g", u, v))
        if cur_t2:
            t2_by_sz[sz] = cur_t2

    out: list[GTerm] = []
    for sz in sorted(t2_by_sz):
        out.extend(t2_by_sz[sz])
    return out


def _gterm_vars(t: GTerm) -> set[str]:
    tag = t[0]
    if tag == "v":
        return {t[1]}
    if tag == "h":
        return _gterm_vars(t[1])
    return _gterm_vars(t[1]) | _gterm_vars(t[2])


def _swap_xy_gterm(t: GTerm) -> GTerm:
    tag = t[0]
    if tag == "v":
        return ("v", "y" if t[1] == "x" else "x")
    if tag == "h":
        return ("h", _swap_xy_gterm(t[1]))
    return (tag, _swap_xy_gterm(t[1]), _swap_xy_gterm(t[2]))


def canonical_gterm_pair_key(lhs: GTerm, rhs: GTerm) -> tuple[GTerm, GTerm]:
    """Canonical key for an equation `(lhs, rhs)` modulo `(x <-> y)` variable swap
    and `(lhs <-> rhs)` equality symmetry."""
    sl, sr = _swap_xy_gterm(lhs), _swap_xy_gterm(rhs)
    candidates = [(lhs, rhs), (rhs, lhs), (sl, sr), (sr, sl)]
    return min(candidates, key=repr)


def build_deduplicated_candidate_pairs(max_size: int = 5) -> tuple[list[GTerm], list[tuple[GTerm, GTerm]]]:
    """Return `(t2_terms, dedup_cand_pairs)` deduplicated modulo `(x <-> y)` and `(lhs <-> rhs)`."""
    t2_terms = _enumerate_t2_terms(max_size=max_size)
    cand_pairs: list[tuple[GTerm, GTerm]] = []
    seen: set[tuple[GTerm, GTerm]] = set()
    for i in range(len(t2_terms)):
        for j in range(i + 1, len(t2_terms)):
            a, b = t2_terms[i], t2_terms[j]
            if not (_gterm_vars(a) | _gterm_vars(b)):
                continue
            key = canonical_gterm_pair_key(a, b)
            if key in seen:
                continue
            seen.add(key)
            cand_pairs.append((a, b))
    return t2_terms, cand_pairs


def _sym_reduce_cross(
    val_src: SymTerm, cmap: CrossTypeMap, ops_dst_map: dict[str, RecursiveOp]
) -> SymTerm:
    if val_src[0] == "ctor":
        c_idx, args = val_src[1], val_src[2]
        env = {f"ih{i}": _sym_reduce_cross(ca, cmap, ops_dst_map) for i, ca in enumerate(args)}
        return _sym_reduce(_sym_subst(cmap.branch_templates[c_idx], env), ops_dst_map)
    return ("op", cmap.name, (val_src,))


def _eval_gterm_sym(
    t: GTerm,
    env: dict[str, SymTerm],
    op1: RecursiveOp,
    op2: RecursiveOp,
    cmap: CrossTypeMap,
    ops_src_map: dict[str, RecursiveOp],
    ops_dst_map: dict[str, RecursiveOp],
) -> SymTerm:
    tag = t[0]
    if tag == "v":
        return env[t[1]]
    if tag == "f":
        a = _eval_gterm_sym(t[1], env, op1, op2, cmap, ops_src_map, ops_dst_map)
        b = _eval_gterm_sym(t[2], env, op1, op2, cmap, ops_src_map, ops_dst_map)
        return _sym_reduce(("op", op1.name, (a, b)), ops_src_map)
    if tag == "h":
        a = _eval_gterm_sym(t[1], env, op1, op2, cmap, ops_src_map, ops_dst_map)
        return _sym_reduce_cross(a, cmap, ops_dst_map)
    if tag == "g":
        u = _eval_gterm_sym(t[1], env, op1, op2, cmap, ops_src_map, ops_dst_map)
        v = _eval_gterm_sym(t[2], env, op1, op2, cmap, ops_src_map, ops_dst_map)
        return _sym_reduce(("op", op2.name, (u, v)), ops_dst_map)
    raise ValueError(tag)


def _gterm_to_lean(t: GTerm, op1_name: str, op2_name: str, map_name: str, var_env: dict[str, Term]) -> Term:
    tag = t[0]
    if tag == "v":
        return var_env[t[1]]
    if tag == "f":
        return apps(
            const(op1_name),
            _gterm_to_lean(t[1], op1_name, op2_name, map_name, var_env),
            _gterm_to_lean(t[2], op1_name, op2_name, map_name, var_env),
        )
    if tag == "h":
        return app(const(map_name), _gterm_to_lean(t[1], op1_name, op2_name, map_name, var_env))
    if tag == "g":
        return apps(
            const(op2_name),
            _gterm_to_lean(t[1], op1_name, op2_name, map_name, var_env),
            _gterm_to_lean(t[2], op1_name, op2_name, map_name, var_env),
        )
    raise ValueError(tag)


def _homomorphism_orientation(lhs: GTerm, rhs: GTerm) -> str | None:
    """Offline detector (NOT used in search!) returning orientation if `(lhs, rhs)` is
    `h(f(x,y)) = g(h(x), h(y))` (up to symmetry/renaming), else None."""
    hom_xy = (("h", ("f", ("v", "x"), ("v", "y"))), ("g", ("h", ("v", "x")), ("h", ("v", "y"))))
    hom_yx = (("h", ("f", ("v", "y"), ("v", "x"))), ("g", ("h", ("v", "y")), ("h", ("v", "x"))))
    if (lhs, rhs) == hom_xy:
        return "xy_direct"
    if (lhs, rhs) == (hom_xy[1], hom_xy[0]):
        return "xy_flipped"
    if (lhs, rhs) == hom_yx:
        return "yx_direct"
    if (lhs, rhs) == (hom_yx[1], hom_yx[0]):
        return "yx_flipped"
    return None


def _prove_general_cross_eq_by_induction(
    schema_src: InfiniteSchema,
    schema_dst: InfiniteSchema,
    op1: RecursiveOp,
    op2: RecursiveOp,
    cmap: CrossTypeMap,
    ops_src_map: dict[str, RecursiveOp],
    ops_dst_map: dict[str, RecursiveOp],
    lemmas_dst: list[ProvedEquation],
    lhs: GTerm,
    rhs: GTerm,
) -> tuple[Term, Term] | None:
    """Attempt to prove `∀ x y : T1, lhs = rhs` via generic structural induction `T1.rec.{0}`."""
    T1 = const(schema_src.name)
    T2 = const(schema_dst.name)
    goal = forall_(
        T1,
        forall_(
            T1,
            apps(
                const(EQ_NAME, [1]),
                T2,
                _gterm_to_lean(lhs, op1.name, op2.name, cmap.name, {"x": bvar(1), "y": bvar(0)}),
                _gterm_to_lean(rhs, op1.name, op2.name, cmap.name, {"x": bvar(1), "y": bvar(0)}),
            ),
        ),
    )

    for ind_var, other_var in (("x", "y"), ("y", "x")):
        other_bvar_in_motive = bvar(1) if other_var == "y" else bvar(2)
        motive_env = {ind_var: bvar(0), other_var: other_bvar_in_motive}
        motive = lam(
            T1,
            apps(
                const(EQ_NAME, [1]),
                T2,
                _gterm_to_lean(lhs, op1.name, op2.name, cmap.name, motive_env),
                _gterm_to_lean(rhs, op1.name, op2.name, cmap.name, motive_env),
            ),
            name=f"{ind_var}_m",
        )

        minors: list[Term] = []
        ok_all = True
        for c_idx, c_ar in enumerate(schema_src.arity_sig):
            xs_sym = tuple(("var", f"a{i}") for i in range(c_ar))
            c_term: SymTerm = ("ctor", c_idx, xs_sym)
            sub_env = {ind_var: c_term, other_var: ("var", other_var)}

            lhs_step = _eval_gterm_sym(lhs, sub_env, op1, op2, cmap, ops_src_map, ops_dst_map)
            rhs_step = _eval_gterm_sym(rhs, sub_env, op1, op2, cmap, ops_src_map, ops_dst_map)

            ih_list: list[tuple[SymTerm, SymTerm, Term]] = []
            for i in range(c_ar):
                ih_sub = {ind_var: ("var", f"a{i}"), other_var: ("var", other_var)}
                il = _eval_gterm_sym(lhs, ih_sub, op1, op2, cmap, ops_src_map, ops_dst_map)
                ir = _eval_gterm_sym(rhs, ih_sub, op1, op2, cmap, ops_src_map, ops_dst_map)
                ih_list.append((il, ir, bvar(c_ar - 1 - i)))

            other_idx = (2 * c_ar) if other_var == "y" else (2 * c_ar + 1)
            var_to_ast: dict[str, Term] = {other_var: bvar(other_idx)}
            for i in range(c_ar):
                var_to_ast[f"a{i}"] = bvar(2 * c_ar - 1 - i)

            pf_step = _prove_branch_eq_custom(
                lhs_step,
                rhs_step,
                schema_dst=schema_dst,
                ops_dst=ops_dst_map,
                var_to_ast=var_to_ast,
                ihs=ih_list,
                proved_lemmas_dst=lemmas_dst,
            )
            if pf_step is None:
                ok_all = False
                break

            body = pf_step
            for i in range(c_ar - 1, -1, -1):
                a_i_bv = bvar(c_ar - 1)
                oth_bv = bvar(c_ar + i) if other_var == "y" else bvar(c_ar + i + 1)
                ih_env = {ind_var: a_i_bv, other_var: oth_bv}
                ih_ty = apps(
                    const(EQ_NAME, [1]),
                    T2,
                    _gterm_to_lean(lhs, op1.name, op2.name, cmap.name, ih_env),
                    _gterm_to_lean(rhs, op1.name, op2.name, cmap.name, ih_env),
                )
                body = lam(ih_ty, body, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                body = lam(T1, body, name=f"a{i}")
            minors.append(body)

        if ok_all:
            target_bv = bvar(1) if ind_var == "x" else bvar(0)
            pf = lam(T1, lam(T1, apps(const(schema_src.rec_name, [0]), motive, *minors, target_bv), name="y"), name="x")
            return (goal, pf)

    return None


def _normalize_hom_theorem(
    client: KernelClient,
    db: KnowledgeDB,
    schema_src: InfiniteSchema,
    schema_dst: InfiniteSchema,
    op_src: RecursiveOp,
    op_dst: RecursiveOp,
    cmap: CrossTypeMap,
    raw_thm_name: str,
    orientation: str,
) -> str:
    """Ensure the proved homomorphism has canonical type `MG.Pred.IsHom T1 T2 f g h`
    (i.e. `∀ x y : T1, Eq T2 (h (f x y)) (g (h x) (h y))`)."""
    if orientation == "xy_direct":
        return raw_thm_name
    T1, T2 = const(schema_src.name), const(schema_dst.name)
    f, g, h = const(op_src.name), const(op_dst.name), const(cmap.name)
    x_bv, y_bv = bvar(1), bvar(0)
    lhs = app(h, apps(f, x_bv, y_bv))
    rhs = apps(g, app(h, x_bv), app(h, y_bv))
    goal = forall_(T1, forall_(T1, apps(const(EQ_NAME, [1]), T2, lhs, rhs), name="y"), name="x")
    if orientation == "yx_direct":
        inner = apps(const(raw_thm_name), y_bv, x_bv)
    elif orientation == "xy_flipped":
        inner = apps(const(EQ_SYMM_NAME, [1]), T2, rhs, lhs, apps(const(raw_thm_name), x_bv, y_bv))
    else:  # yx_flipped
        inner = apps(const(EQ_SYMM_NAME, [1]), T2, rhs, lhs, apps(const(raw_thm_name), y_bv, x_bv))
    pf = lam(T1, lam(T1, inner, name="y"), name="x")
    canon_name = f"{raw_thm_name}_canon"
    chk = client.check_decl(prove_decl(canon_name, goal, pf), commit=True)
    if chk.get("ok") and not chk.get("used_axioms"):
        db.record_declaration("theorem", canon_name, goal, value_ast=pf, used_axioms=[], origin="search")
        return canon_name
    return raw_thm_name


def discover_general_cross_homomorphisms(
    client: KernelClient,
    db: KnowledgeDB,
    schema_src: InfiniteSchema,
    schema_dst: InfiniteSchema,
    src_ops: list[RecursiveOp],
    dst_ops: list[RecursiveOp],
    dst_thms: list[ProvedEquation],
    cmaps: list[CrossTypeMap],
    *,
    tag: str = "12",
    max_size: int = 5,
    start_tid: int = 1,
) -> dict[str, Any]:
    """Run template-free general-grammar cross-type equation discovery with canonical
    `(x <-> y)` deduplication so each distinct `(map, op_src, op_dst)` homomorphism
    is counted exactly once."""
    t2_terms, cand_pairs = build_deduplicated_candidate_pairs(max_size=max_size)
    src_b2 = [o for o in src_ops if o.arity == 2]
    dst_b2 = [o for o in dst_ops if o.arity == 2]
    src_map = {o.name: o for o in src_ops}
    dst_map = {o.name: o for o in dst_ops}
    samples = enumerate_closed_samples(schema_src, max_depth=2, max_samples=4)

    total_tested = 0
    obs_survivors = 0
    proved_all: list[dict[str, Any]] = []
    proved_homs: list[DiscoveredHomomorphism] = []
    seen_hom_triples: set[tuple[str, str, str]] = set()
    tid = start_tid

    for cm in cmaps:
        for f_op in src_b2:
            for g_op in dst_b2:
                eval_cache: dict[GTerm, tuple[SymTerm, ...]] = {}
                for term in t2_terms:
                    vals = tuple(
                        _eval_gterm_sym(term, {"x": sx, "y": sy}, f_op, g_op, cm, src_map, dst_map)
                        for sx in samples
                        for sy in samples
                    )
                    eval_cache[term] = vals

                proved_for_triple = 0
                for lhs, rhs in cand_pairs:
                    total_tested += 1
                    vl = eval_cache[lhs]
                    vr = eval_cache[rhs]
                    if vl != vr or len(set(vl)) <= 1:
                        continue
                    obs_survivors += 1
                    res_pf = _prove_general_cross_eq_by_induction(
                        schema_src, schema_dst, f_op, g_op, cm, src_map, dst_map, dst_thms, lhs, rhs
                    )
                    if res_pf is None:
                        continue
                    goal_ast, pf_ast = res_pf
                    while db.get_declaration(f"MG.GCross.{tag}_{tid:04d}") is not None:
                        tid += 1
                    tname = f"MG.GCross.{tag}_{tid:04d}"
                    chk = client.check_decl(prove_decl(tname, goal_ast, pf_ast), commit=True)
                    if not chk.get("ok") or chk.get("used_axioms"):
                        continue
                    db.record_declaration("theorem", tname, goal_ast, value_ast=pf_ast, used_axioms=[], origin="search")
                    orient = _homomorphism_orientation(lhs, rhs)
                    is_hom = orient is not None
                    proved_all.append(
                        {
                            "name": tname,
                            "map": cm.name,
                            "op_src": f_op.name,
                            "op_dst": g_op.name,
                            "lhs": repr(lhs),
                            "rhs": repr(rhs),
                            "is_homomorphism_shape": is_hom,
                        }
                    )
                    if orient is not None:
                        triple_key = (cm.name, f_op.name, g_op.name)
                        if triple_key not in seen_hom_triples:
                            seen_hom_triples.add(triple_key)
                            canon_name = _normalize_hom_theorem(
                                client, db, schema_src, schema_dst, f_op, g_op, cm, tname, orient
                            )
                            proved_homs.append(
                                DiscoveredHomomorphism(
                                    theorem_name=canon_name,
                                    map_name=cm.name,
                                    src_schema=schema_src.name,
                                    dst_schema=schema_dst.name,
                                    op_src=f_op.name,
                                    op_dst=g_op.name,
                                    lhs=repr(lhs),
                                    rhs=repr(rhs),
                                )
                            )
                    tid += 1
                    proved_for_triple += 1
                    if proved_for_triple >= 8:
                        break

    return {
        "pair": f"{schema_src.name}->{schema_dst.name}",
        "num_maps": len(cmaps),
        "num_src_b2": len(src_b2),
        "num_dst_b2": len(dst_b2),
        "grammar_t2_terms": len(t2_terms),
        "dedup_candidate_pairs": len(cand_pairs),
        "total_candidate_equations_tested": total_tested,
        "observational_survivors": obs_survivors,
        "proved_general_cross_equations": len(proved_all),
        "proved_homomorphism_equations": len(proved_homs),
        "homomorphisms": [h.to_dict() for h in proved_homs],
        "homomorphism_objs": proved_homs,
    }


# ---------------------------------------------------------------------------
# 3. 1-Step Polymorphic Instantiation of `MG.Pred.IsHom_comp`
# ---------------------------------------------------------------------------


def instantiate_ishom_comp_all(
    client: KernelClient,
    db: KnowledgeDB,
    homs_12: list[DiscoveredHomomorphism],
    homs_23: list[DiscoveredHomomorphism],
    *,
    start_cid: int = 1,
) -> list[dict[str, Any]]:
    """Instantiate `MG.Pred.IsHom_comp` in 1 application step on all composable
    discovered homomorphism pairs `(h : T1 -> T2, k : T2 -> T3)`."""
    ensure_ishom_predicate_and_comp(client, db)
    instantiations: list[dict[str, Any]] = []
    seen_pairs: set[tuple[str, str, str, str, str]] = set()
    cid = start_cid

    for h_rec in homs_12:
        for k_rec in homs_23:
            if h_rec.dst_schema != k_rec.src_schema or h_rec.op_dst != k_rec.op_src:
                continue
            key = (h_rec.map_name, k_rec.map_name, h_rec.op_src, h_rec.op_dst, k_rec.op_dst)
            if key in seen_pairs:
                continue
            seen_pairs.add(key)

            T1 = const(h_rec.src_schema)
            T2 = const(h_rec.dst_schema)
            T3 = const(k_rec.dst_schema)
            f_c, g_c, p_c = const(h_rec.op_src), const(h_rec.op_dst), const(k_rec.op_dst)
            h_c, k_c = const(h_rec.map_name), const(k_rec.map_name)

            while db.get_declaration(f"MG.CompMap.{cid:04d}") is not None:
                cid += 1
            kh_name = f"MG.CompMap.{cid:04d}"
            kh_ty = arrow(T1, T3)
            kh_val = lam(T1, app(k_c, app(h_c, bvar(0))), name="x")
            c_res = client.check_decl(define_decl(kh_name, kh_ty, kh_val), commit=True)
            if not c_res.get("ok") or c_res.get("used_axioms"):
                continue
            db.record_declaration("def", kh_name, kh_ty, value_ast=kh_val, used_axioms=[], origin="abstraction")

            # 1-step polymorphic instantiation of MG.Pred.IsHom_comp!
            goal = apps(const(ISHOM_NAME), T1, T3, f_c, p_c, const(kh_name))
            pf = apps(
                const(ISHOM_COMP_NAME),
                T1,
                T2,
                T3,
                f_c,
                g_c,
                p_c,
                h_c,
                k_c,
                const(h_rec.theorem_name),
                const(k_rec.theorem_name),
            )
            thm_name = f"MG.IsHomCompInst.{cid:04d}"
            chk = client.check_decl(prove_decl(thm_name, goal, pf), commit=True)
            if not chk.get("ok") or chk.get("used_axioms"):
                continue
            db.record_declaration(
                "theorem",
                thm_name,
                goal,
                value_ast=pf,
                used_axioms=[],
                origin="abstraction",
                dependencies=[
                    (ISHOM_NAME, "type_uses"),
                    (ISHOM_COMP_NAME, "proof_uses"),
                    (h_rec.theorem_name, "proof_uses"),
                    (k_rec.theorem_name, "proof_uses"),
                ],
            )
            instantiations.append(
                {
                    "theorem": thm_name,
                    "composite_map": kh_name,
                    "h": h_rec.map_name,
                    "k": k_rec.map_name,
                    "h_theorem": h_rec.theorem_name,
                    "k_theorem": k_rec.theorem_name,
                    "f": h_rec.op_src,
                    "g": h_rec.op_dst,
                    "p": k_rec.op_dst,
                    "proof_steps": 1,
                    "instantiates": ISHOM_COMP_NAME,
                }
            )
            cid += 1

    return instantiations
