"""Audit v3.2 Pilot (Null Hypothesis 5): General-Grammar Homomorphism Rediscovery
& Morphism Composition Without Hardcoded Homomorphism Templates.

Unlike ``discover_cross_type_homomorphisms`` (which hardcodes the equation shape
``h(f(x,y)) = g(h(x), h(y))``), this pilot enumerates ALL well-typed cross-type
equations ``∀ x y : T1, lhs = rhs`` (with ``lhs, rhs : T2``) from a generic typed
term grammar up to bounded depth/size, filters by small-sample observational
equivalence, and proves survivors via generic structural induction ``T1.rec.{0}``
in a prelude-only Lean 4 Foundation-1 kernel.

It then tests whether:
  1. Binary homomorphism laws ``h(f(x,y)) = g(h(x), h(y))`` emerge autonomously
     inside the general cross-type equation space (without any template).
  2. Given proved homomorphisms ``h : T1 -> T2`` (preserving f -> g) and
     ``k : T2 -> T3`` (preserving g -> p), the composite map ``kh := fun x => k (h x)``
     autonomously satisfies and proves ``kh(f(x,y)) = p(kh(x), kh(y))``.
"""
from __future__ import annotations

from itertools import product
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, app, apps, arrow, bvar, const, define_decl, forall_, lam, prove_decl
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
    declare_infinite_schema,
    discover_infinite_theorems,
    enumerate_closed_samples,
    synthesize_grammar_ops,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import CONGR_ARG_NAME, CONGR_ARG2_NAME, EQ_NAME, EQ_REFL_NAME, EQ_TRANS_NAME


def _synthesize_maps(
    client: KernelClient,
    db: KnowledgeDB,
    schema_src: InfiniteSchema,
    schema_dst: InfiniteSchema,
    ops_dst: list[RecursiveOp],
    *,
    max_maps: int = 4,
    start_map_id: int = 1,
) -> list[CrossTypeMap]:
    """Synthesize non-constant recursive maps h : T_src -> T_dst via T_src.rec.{1}."""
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


# Generic typed term AST for cross-type expressions:
#   ("v", "x" | "y")               : T1
#   ("f", t1, t2)                  : T1   (binary op on T1)
#   ("h", t1)                      : T2   (map T1 -> T2)
#   ("g", u1, u2)                  : T2   (binary op on T2)
GTerm = tuple[Any, ...]


def _enumerate_t2_terms(max_size: int = 5) -> list[GTerm]:
    """Generic typed term grammar for expressions of type T2 built from
    variables x, y : T1, binary f : T1->T1->T1, map h : T1->T2, binary g : T2->T2->T2.
    NO homomorphism template is hardcoded."""
    t1_by_sz: dict[int, list[GTerm]] = {1: [("v", "x"), ("v", "y")]}
    t2_by_sz: dict[int, list[GTerm]] = {}
    for sz in range(2, max_size + 1):
        # T1 terms of size sz: f(a, b) with 1 + sa + sb = sz
        cur_t1: list[GTerm] = []
        for sa in range(1, sz - 1):
            sb = sz - 1 - sa
            for a in t1_by_sz.get(sa, []):
                for b in t1_by_sz.get(sb, []):
                    cur_t1.append(("f", a, b))
        if cur_t1:
            t1_by_sz[sz] = cur_t1

        # T2 terms of size sz: h(a) with sa = sz - 1, or g(u, v) with 1 + su + sv = sz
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


def _sym_reduce_cross(
    val_src: SymTerm, cmap: CrossTypeMap, ops_dst_map: dict[str, RecursiveOp]
) -> SymTerm:
    """Symbolic β/ι-reduction of ``h(val_src)``: unfolds when ``val_src`` is a constructor,
    otherwise stays symbolic as ``("op", h.name, (val_src,))``."""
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


def _gterm_to_sym_with_h(t: GTerm, op1: RecursiveOp, op2: RecursiveOp, cmap: CrossTypeMap) -> SymTerm:
    tag = t[0]
    if tag == "v":
        return ("var", t[1])
    if tag == "f":
        return ("op", op1.name, (_gterm_to_sym_with_h(t[1], op1, op2, cmap), _gterm_to_sym_with_h(t[2], op1, op2, cmap)))
    if tag == "h":
        return ("op", cmap.name, (_gterm_to_sym_with_h(t[1], op1, op2, cmap),))
    if tag == "g":
        return ("op", op2.name, (_gterm_to_sym_with_h(t[1], op1, op2, cmap), _gterm_to_sym_with_h(t[2], op1, op2, cmap)))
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


def _is_homomorphism_shape(lhs: GTerm, rhs: GTerm) -> bool:
    """Offline detector (NOT used in search!) to check if a proved general equation
    has the exact binary homomorphism form h(f(x,y)) = g(h(x), h(y)) (up to symmetry/renaming)."""
    hom_xy = (("h", ("f", ("v", "x"), ("v", "y"))), ("g", ("h", ("v", "x")), ("h", ("v", "y"))))
    hom_yx = (("h", ("f", ("v", "y"), ("v", "x"))), ("g", ("h", ("v", "y")), ("h", ("v", "x"))))
    return (lhs, rhs) in (hom_xy, (hom_xy[1], hom_xy[0]), hom_yx, (hom_yx[1], hom_yx[0]))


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
    """Attempt to prove ``∀ x y : T1, lhs = rhs`` via generic structural induction on ``x``
    (or on ``y``) using ``T1.rec.{0}``."""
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

    lhs_sym_raw = _gterm_to_sym_with_h(lhs, op1, op2, cmap)
    rhs_sym_raw = _gterm_to_sym_with_h(rhs, op1, op2, cmap)

    # Try induction on x (fixing y), and if needed on y (fixing x)
    for ind_var, other_var in (("x", "y"), ("y", "x")):
        # Motive: fun v : T1 => Eq T2 lhs[ind_var:=v] rhs[ind_var:=v]
        # Inside outer lam x, lam y: bvar(0)=y, bvar(1)=x; inside motive lam v: bvar(0)=v, other=bvar(1 or 2)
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

            # Build IH equations for each recursive child a_i
            ih_list: list[tuple[SymTerm, SymTerm, Term]] = []
            for i in range(c_ar):
                ih_sub = {ind_var: ("var", f"a{i}"), other_var: ("var", other_var)}
                il = _eval_gterm_sym(lhs, ih_sub, op1, op2, cmap, ops_src_map, ops_dst_map)
                ir = _eval_gterm_sym(rhs, ih_sub, op1, op2, cmap, ops_src_map, ops_dst_map)
                ih_list.append((il, ir, bvar(c_ar - 1 - i)))

            # Variable AST mapping inside minor branch:
            # binders: a0..a_{c_ar-1}, ih0..ih_{c_ar-1} (depth 2*c_ar below outer lam x, lam y)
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
                # IH_i type at binder depth (c_ar + i): a_i is at (c_ar + i - i - 1)? Let's compute carefully:
                # Before adding ih_i, binders above are: x, y, a0..a_{c_ar-1}, ih0..ih_{i-1}.
                # Total binders below (x, y) is c_ar + i.
                # So a_i is at (c_ar + i - 1 - i) = c_ar - 1? Wait:
                # a0 is at c_ar + i - 1, a_k is at c_ar + i - 1 - k.
                a_i_bv = bvar(c_ar + i - 1 - i)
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


def main() -> None:
    out_dir = ROOT / "runs" / "audit_v32_homomorphism_pilot"
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    t0 = time.perf_counter()
    # Generic typed grammar terms of type T2 up to size 5 (no homomorphism template!)
    t2_terms = _enumerate_t2_terms(max_size=5)
    # Candidate non-trivial pairs (lhs, rhs) with both sides mentioning x or y and lhs != rhs
    cand_pairs: list[tuple[GTerm, GTerm]] = []
    for i in range(len(t2_terms)):
        for j in range(i + 1, len(t2_terms)):
            a, b = t2_terms[i], t2_terms[j]
            if not (_gterm_vars(a) | _gterm_vars(b)):
                continue
            cand_pairs.append((a, b))

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("audit_v32_homomorphism_pilot", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)
        db._conn.execute("UPDATE declarations SET origin = 'foundation' WHERE name LIKE 'MG.H.%' OR name LIKE 'MG.Helper.%'")
        db._conn.commit()

        # 1. Declare T1=(0,1,1,1), T2=(0,1,1), T3=(0,1) and synthesize ops + lemmas
        s1 = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1, 1, 1))
        s2 = declare_infinite_schema(client, db, name="MG.Type.0002", arity_sig=(0, 1, 1))
        s3 = declare_infinite_schema(client, db, name="MG.Type.0003", arity_sig=(0, 1))

        ops1 = synthesize_grammar_ops(client, db, s1, max_unary=2, max_binary=3, start_op_id=1)
        ops2 = synthesize_grammar_ops(client, db, s2, max_unary=2, max_binary=3, start_op_id=10)
        ops3 = synthesize_grammar_ops(client, db, s3, max_unary=2, max_binary=3, start_op_id=20)

        thms1, _ = discover_infinite_theorems(client, db, s1, ops1, max_rounds=3, start_thm_id=1)
        thms2, _ = discover_infinite_theorems(client, db, s2, ops2, max_rounds=3, start_thm_id=100)
        thms3, _ = discover_infinite_theorems(client, db, s3, ops3, max_rounds=3, start_thm_id=200)

        # 2. Synthesize recursive maps h : T1 -> T2 and k : T2 -> T3
        maps_12 = _synthesize_maps(client, db, s1, s2, ops2, max_maps=4, start_map_id=1)
        maps_23 = _synthesize_maps(client, db, s2, s3, ops3, max_maps=4, start_map_id=10)

        # 3. General-grammar cross-type equation discovery (NO homomorphism template!)
        def _run_general_discovery(
            src_s: InfiniteSchema,
            dst_s: InfiniteSchema,
            src_ops: list[RecursiveOp],
            dst_ops: list[RecursiveOp],
            dst_thms: list[ProvedEquation],
            cmaps: list[CrossTypeMap],
            tag: str,
            start_tid: int,
        ) -> dict[str, Any]:
            src_b2 = [o for o in src_ops if o.arity == 2]
            dst_b2 = [o for o in dst_ops if o.arity == 2]
            src_map = {o.name: o for o in src_ops}
            dst_map = {o.name: o for o in dst_ops}
            samples = enumerate_closed_samples(src_s, max_depth=2, max_samples=4)

            total_tested = 0
            obs_survivors = 0
            proved_all: list[dict[str, Any]] = []
            proved_homs: list[dict[str, Any]] = []
            tid = start_tid

            for cm in cmaps:
                for f_op in src_b2:
                    for g_op in dst_b2:
                        # Pre-evaluate every T2 term on all sample pairs (x, y)
                        eval_cache: dict[GTerm, tuple[SymTerm, ...]] = {}
                        for term in t2_terms:
                            vals = tuple(
                                _eval_gterm_sym(term, {"x": sx, "y": sy}, f_op, g_op, cm, src_map, dst_map)
                                for sx in samples for sy in samples
                            )
                            eval_cache[term] = vals

                        for lhs, rhs in cand_pairs:
                            total_tested += 1
                            vl = eval_cache[lhs]
                            vr = eval_cache[rhs]
                            if vl != vr:
                                continue
                            # Skip constant equations (where output never varies across samples)
                            if len(set(vl)) <= 1:
                                continue
                            obs_survivors += 1
                            res_pf = _prove_general_cross_eq_by_induction(
                                src_s, dst_s, f_op, g_op, cm, src_map, dst_map, dst_thms, lhs, rhs
                            )
                            if res_pf is None:
                                continue
                            goal_ast, pf_ast = res_pf
                            tname = f"MG.GCross.{tag}_{tid:04d}"
                            chk = client.check_decl(prove_decl(tname, goal_ast, pf_ast), commit=True)
                            if not chk.get("ok") or chk.get("used_axioms"):
                                continue
                            db.record_declaration("theorem", tname, goal_ast, value_ast=pf_ast, used_axioms=[], origin="search")
                            is_hom = _is_homomorphism_shape(lhs, rhs)
                            rec = {
                                "name": tname,
                                "map": cm.name,
                                "op_src": f_op.name,
                                "op_dst": g_op.name,
                                "lhs": repr(lhs),
                                "rhs": repr(rhs),
                                "is_homomorphism_shape": is_hom,
                            }
                            proved_all.append(rec)
                            if is_hom:
                                proved_homs.append(rec)
                            tid += 1
                            # Cap per (map, f, g) to avoid bloat once homomorphism + sample laws found
                            if len([r for r in proved_all if r["map"] == cm.name and r["op_src"] == f_op.name and r["op_dst"] == g_op.name]) >= 8:
                                break

            return {
                "pair": f"{src_s.name}->{dst_s.name}",
                "num_maps": len(cmaps),
                "num_src_b2": len(src_b2),
                "num_dst_b2": len(dst_b2),
                "grammar_t2_terms": len(t2_terms),
                "total_candidate_equations_tested": total_tested,
                "observational_survivors": obs_survivors,
                "proved_general_cross_equations": len(proved_all),
                "proved_homomorphism_equations": len(proved_homs),
                "homomorphisms": proved_homs,
                "sample_general_equations": proved_all[:10],
            }

        res_12 = _run_general_discovery(s1, s2, ops1, ops2, thms2, maps_12, "12", 1)
        res_23 = _run_general_discovery(s2, s3, ops2, ops3, thms3, maps_23, "23", 1)
        # Also test direct T1 -> T3 if needed
        maps_13 = _synthesize_maps(client, db, s1, s3, ops3, max_maps=4, start_map_id=20)
        res_13 = _run_general_discovery(s1, s3, ops1, ops3, thms3, maps_13, "13", 1)

        # 4. Morphism composition check: find composable pair h: T1->T2 (f->g) and k: T2->T3 (g->p)
        composed_homs: list[dict[str, Any]] = []
        T1, T2, T3 = const(s1.name), const(s2.name), const(s3.name)
        cid = 1
        for h_rec in res_12["homomorphisms"]:
            for k_rec in res_23["homomorphisms"]:
                if h_rec["op_dst"] != k_rec["op_src"]:
                    continue
                h_name, k_name = h_rec["map"], k_rec["map"]
                f_name, g_name, p_name = h_rec["op_src"], h_rec["op_dst"], k_rec["op_dst"]
                # Define composite map kh := fun x : T1 => k (h x)
                kh_name = f"MG.CompMap.{cid:04d}"
                kh_ty = arrow(T1, T3)
                kh_val = lam(T1, app(const(k_name), app(const(h_name), bvar(0))), name="x")
                c_res = client.check_decl(define_decl(kh_name, kh_ty, kh_val), commit=True)
                if not c_res.get("ok") or c_res.get("used_axioms"):
                    continue
                db.record_declaration("def", kh_name, kh_ty, value_ast=kh_val, used_axioms=[], origin="abstraction")

                # Prove ∀ x y : T1, kh (f x y) = p (kh x) (kh y) via eq_trans + congr_arg k (h_hom x y) + k_hom (h x) (h y)
                x_bv, y_bv = bvar(1), bvar(0)
                lhs_c = app(const(kh_name), apps(const(f_name), x_bv, y_bv))
                mid_c = app(const(k_name), apps(const(g_name), app(const(h_name), x_bv), app(const(h_name), y_bv)))
                rhs_c = apps(const(p_name), app(const(kh_name), x_bv), app(const(kh_name), y_bv))
                goal_c = forall_(T1, forall_(T1, apps(const(EQ_NAME, [1]), T3, lhs_c, rhs_c)))
                step1 = apps(
                    const(CONGR_ARG_NAME, [1, 1]),
                    T2, T3, const(k_name),
                    app(const(h_name), apps(const(f_name), x_bv, y_bv)),
                    apps(const(g_name), app(const(h_name), x_bv), app(const(h_name), y_bv)),
                    apps(const(h_rec["name"]), x_bv, y_bv),
                )
                step2 = apps(const(k_rec["name"]), app(const(h_name), x_bv), app(const(h_name), y_bv))
                pf_c = lam(
                    T1,
                    lam(
                        T1,
                        apps(const(EQ_TRANS_NAME, [1]), T3, lhs_c, mid_c, rhs_c, step1, step2),
                        name="y",
                    ),
                    name="x",
                )
                thm_c_name = f"MG.CompHom.{cid:04d}"
                chk_c = client.check_decl(prove_decl(thm_c_name, goal_c, pf_c), commit=True)
                if chk_c.get("ok") and not chk_c.get("used_axioms"):
                    db.record_declaration("theorem", thm_c_name, goal_c, value_ast=pf_c, used_axioms=[], origin="abstraction")
                    composed_homs.append({
                        "composite_map": kh_name,
                        "theorem": thm_c_name,
                        "h": h_name,
                        "k": k_name,
                        "h_theorem": h_rec["name"],
                        "k_theorem": k_rec["name"],
                        "f": f_name,
                        "g": g_name,
                        "p": p_name,
                    })
                    cid += 1

        all_decls = db.list_declarations()
        any_axioms = any(d["used_axioms"] for d in all_decls)
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_src = exp["source"]
        (out_dir / "exported.lean").write_text(lean_src, encoding="utf-8")

    cli_ok, cli_out = verify_lean_file_cli(lean_src, DEFAULT_LEAN_BACKEND_DIR.resolve())
    elapsed = round(time.perf_counter() - t0, 3)

    summary = {
        "foundation": "F1",
        "elapsed_sec": elapsed,
        "grammar_max_size": 5,
        "grammar_t2_terms": len(t2_terms),
        "candidate_pairs_per_triple": len(cand_pairs),
        "T1_to_T2": res_12,
        "T2_to_T3": res_23,
        "T1_to_T3": res_13,
        "composed_homomorphisms_count": len(composed_homs),
        "composed_homomorphisms": composed_homs,
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    lines = [
        "# Audit v3.2 Pilot: General-Grammar Homomorphism Rediscovery (No Hardcoded Template)",
        "",
        f"- **Foundation**: `F1` | **Elapsed**: `{elapsed}s` | **Axioms**: `{any_axioms}` | **Independent Lean CLI**: `{'PASS' if cli_ok else 'FAIL'}`",
        f"- **Generic Typed Grammar**: `{len(t2_terms)}` `T2`-typed terms up to size `5` (`{len(cand_pairs)}` non-trivial candidate equations per `(h, f, g)` triple).",
        "",
        "| Pair | Maps | Cand Eqns Tested | Obs Survivors | Proved General Cross-Eqns | Autonomously Rediscovered Homomorphisms |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for r in (res_12, res_23, res_13):
        lines.append(
            f"| `{r['pair']}` | {r['num_maps']} | {r['total_candidate_equations_tested']} | {r['observational_survivors']} "
            f"| {r['proved_general_cross_equations']} | **{r['proved_homomorphism_equations']}** |"
        )
    lines.extend([
        "",
        f"- **Composed Homomorphisms (`(k ∘ h)(f x y) = p ((k ∘ h) x) ((k ∘ h) y)`)**: `{len(composed_homs)}` verified.",
    ])
    (out_dir / "report.md").write_text("\n".join(lines), encoding="utf-8")
    print(json.dumps({
        "elapsed_sec": elapsed,
        "T1->T2": (res_12["proved_general_cross_equations"], res_12["proved_homomorphism_equations"]),
        "T2->T3": (res_23["proved_general_cross_equations"], res_23["proved_homomorphism_equations"]),
        "T1->T3": (res_13["proved_general_cross_equations"], res_13["proved_homomorphism_equations"]),
        "composed_homs": len(composed_homs),
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
    }, indent=2))


if __name__ == "__main__":
    main()
