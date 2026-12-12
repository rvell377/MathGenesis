"""Step 2B: Theory-Internal Reasoning Engine (Bounded Equational Rewriting,
Structural Horn deduction, and 1-Step Universal Transfer).

Works purely inside the abstract context ``(A : Type 0, f_0 : ..., h_0 : Law_0, ...)``
of any ``BundledTheory`` (``MG.Theory.XXXX : Type 1``) without using any concrete ``T.rec``.
Every proved abstract theorem ``MG.TThm.XXXX`` is transferred in 1 step to all concrete
instances via ``MG.TThm.XXXX MG.TInst.YYYY_k`` (verified by Lean definitional reduction).
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any

from engine.ast_types import (
    PROP,
    TYPE0,
    Term,
    app,
    apps,
    arrow,
    bvar,
    canonical_json,
    const,
    forall_,
    lam,
    prove_decl,
    shift_bvars,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import (
    EXISTS_INTRO_NAME,
    EXISTS_NAME,
    EXISTS_REC_NAME,
    _next_numbered_name,
    ensure_f1_eq_helpers,
)
from engine.search import (
    CONGR_ARG2_NAME,
    CONGR_ARG_NAME,
    EQ_NAME,
    EQ_REFL_NAME,
    EQ_SYMM_NAME,
    EQ_TRANS_NAME,
)
from engine.theory_bundler import BundledTheory, alpha_canonical_json

AND_NAME = "MG.F1.And"
AND_INTRO_NAME = "MG.F1.And.intro"
AND_REC_NAME = "MG.F1.And.rec"


# ---------------------------------------------------------------------------
# Polymorphic AST proof helpers over an abstract carrier A : Type 0
# ---------------------------------------------------------------------------


def _eq_a(A: Term, lhs: Term, rhs: Term) -> Term:
    return apps(const(EQ_NAME, [1]), A, lhs, rhs)


def _refl_a(A: Term, x: Term) -> Term:
    return apps(const(EQ_REFL_NAME, [1]), A, x)


def _symm_a(A: Term, a: Term, b: Term, h: Term) -> Term:
    return apps(const(EQ_SYMM_NAME, [1]), A, a, b, h)


def _trans_a(A: Term, a: Term, b: Term, c: Term, h1: Term, h2: Term) -> Term:
    return apps(const(EQ_TRANS_NAME, [1]), A, a, b, c, h1, h2)


def _congr1_a(A: Term, f: Term, a: Term, b: Term, h: Term) -> Term:
    return apps(const(CONGR_ARG_NAME, [1, 1]), A, A, f, a, b, h)


def _congr2_a(A: Term, f: Term, a1: Term, a2: Term, b1: Term, b2: Term, ha: Term, hb: Term) -> Term:
    return apps(const(CONGR_ARG2_NAME, [1, 1, 1]), A, A, A, f, a1, a2, b1, b2, ha, hb)


def _binder_type_for_field(kind: str, carrier_bvar_idx: int) -> Term:
    c = bvar(carrier_bvar_idx)
    if kind == "c0":
        return c
    if kind == "u1":
        return arrow(c, c)
    if kind == "b2":
        return arrow(c, arrow(c, c))
    if kind == "rel2":
        return arrow(c, arrow(c, PROP))
    raise ValueError(f"Unsupported field kind: {kind}")


def _wrap_abs_binders(theory: BundledTheory, body: Term) -> Term:
    """Wrap ``body`` in ``fun (A : Type 0) (f0 : ...) ... (h0 : law0) ... => body``."""
    k = len(theory.field_kinds)
    m = len(theory.law_asts)
    cur = body
    for i in range(m - 1, -1, -1):
        law_ty = shift_bvars(theory.law_asts[i], i)
        cur = lam(law_ty, cur, name=f"h{i}")
    for slot in range(k - 1, -1, -1):
        bty = _binder_type_for_field(theory.field_kinds[slot], carrier_bvar_idx=slot)
        cur = lam(bty, cur, name=f"f{slot}")
    return lam(TYPE0, cur, name="A")


def _build_theory_theorem_decl(
    thm_name: str,
    theory: BundledTheory,
    target_prop: Term,
    proof_body: Term,
) -> dict[str, Any]:
    """Build ``MG.TThm.XXXX : ∀ (M : MG.Theory.YYYY), rec.{1} (fun _ => Prop) (fun A f.. h.. => target_prop) M``."""
    T_const = const(theory.name)
    pred_minor = _wrap_abs_binders(theory, target_prop)
    pred_fn = lam(
        T_const,
        apps(const(theory.rec_name, [1]), lam(T_const, PROP, name="_m"), pred_minor, bvar(0)),
        name="M",
    )
    thm_ty = forall_(T_const, app(pred_fn, bvar(0)), name="M")
    proof_minor = _wrap_abs_binders(theory, proof_body)
    thm_val = lam(T_const, apps(const(theory.rec_name, [0]), pred_fn, proof_minor, bvar(0)), name="M")
    return prove_decl(thm_name, thm_ty, thm_val)


def _instantiate_target_prop(
    target_prop: Term,
    theory: BundledTheory,
    carrier_name: str,
    field_names: list[str],
) -> Term:
    """Substitute abstract (A, f0..f_{k-1}, h0..h_{m-1}) in ``target_prop`` with concrete constants."""
    k = len(theory.field_kinds)
    m = len(theory.law_asts)

    def _walk(node: Term, depth: int) -> Term:
        tag = node["tag"]
        if tag == "bvar":
            idx = node["idx"]
            if idx < depth:
                return dict(node)
            rel = idx - depth
            if rel == m + k:
                return const(carrier_name)
            if m <= rel < m + k:
                slot = (k - 1) - (rel - m)
                return const(field_names[slot])
            return dict(node)
        if tag in ("sort", "const"):
            return dict(node)
        if tag == "app":
            return {"tag": "app", "fn": _walk(node["fn"], depth), "arg": _walk(node["arg"], depth)}
        if tag in ("lam", "forall"):
            out = dict(node)
            out["binderType"] = _walk(node["binderType"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        return dict(node)

    return _walk(target_prop, 0)


# ---------------------------------------------------------------------------
# Engine A: Bounded Equational Rewriting + Proof Reconstruction
# ---------------------------------------------------------------------------


@dataclass
class _EqRule:
    law_idx: int
    num_vars: int
    lhs: Term  # variables are bvar(num_vars - 1 .. 0); abstract ctx shifted by num_vars
    rhs: Term


def _parse_eq_law(law_ast: Term, k: int) -> tuple[int, Term, Term] | None:
    """Parse ``∀ (x0 : A) ... (x_{n-1} : A), Eq.{1} A lhs rhs`` where A = bvar(k + depth)."""
    n = 0
    cur = law_ast
    while cur.get("tag") == "forall":
        bt = cur["binderType"]
        if bt.get("tag") != "bvar" or bt["idx"] != k + n:
            return None
        n += 1
        cur = cur["body"]
    if n == 0 or cur.get("tag") != "app":
        return None
    rhs = cur["arg"]
    cur = cur["fn"]
    if cur.get("tag") != "app":
        return None
    lhs = cur["arg"]
    cur = cur["fn"]
    if cur.get("tag") != "app":
        return None
    ty_arg = cur["arg"]
    head = cur["fn"]
    if (
        head.get("tag") == "const"
        and head["name"] == EQ_NAME
        and ty_arg.get("tag") == "bvar"
        and ty_arg["idx"] == k + n
    ):
        return n, lhs, rhs
    return None


def _term_size(t: Term) -> int:
    tag = t["tag"]
    if tag == "app":
        return 1 + _term_size(t["fn"]) + _term_size(t["arg"])
    return 1


def _subst_rule_term(pat: Term, num_vars: int, k: int, m: int, env_depth: int, var_map: list[Term]) -> Term:
    """Instantiate a rule's lhs/rhs inside a binder context with ``env_depth`` local vars."""
    tag = pat["tag"]
    if tag == "bvar":
        idx = pat["idx"]
        if idx < num_vars:
            return var_map[num_vars - 1 - idx]
        # Abstract field or carrier: originally at (idx - num_vars) in [0..k], now at +m + env_depth
        return bvar((idx - num_vars) + m + env_depth)
    if tag == "app":
        return app(
            _subst_rule_term(pat["fn"], num_vars, k, m, env_depth, var_map),
            _subst_rule_term(pat["arg"], num_vars, k, m, env_depth, var_map),
        )
    return dict(pat)


def _match_rule_term(pat: Term, tgt: Term, num_vars: int, k: int, m: int, env_depth: int, binds: list[Term | None]) -> bool:
    ptag = pat["tag"]
    if ptag == "bvar":
        idx = pat["idx"]
        if idx < num_vars:
            slot = num_vars - 1 - idx
            if binds[slot] is None:
                binds[slot] = tgt
                return True
            return binds[slot] == tgt
        expected = (idx - num_vars) + m + env_depth
        return tgt.get("tag") == "bvar" and tgt["idx"] == expected
    if ptag == "app":
        if tgt.get("tag") != "app":
            return False
        return _match_rule_term(pat["fn"], tgt["fn"], num_vars, k, m, env_depth, binds) and _match_rule_term(
            pat["arg"], tgt["arg"], num_vars, k, m, env_depth, binds
        )
    return pat == tgt


class BoundedRewriteEngine:
    """Bounded BFS congruence rewriting with proof reconstruction; not an e-graph."""

    def discover_theorems(
        self,
        theory: BundledTheory,
        *,
        max_terms: int = 90,
        max_depth: int = 3,
        max_results: int = 5,
    ) -> list[tuple[str, Term, Term]]:
        """Return list of ``(tag, target_prop, proof_body)`` inside ``theory``'s abstract context."""
        k = len(theory.field_kinds)
        m = len(theory.law_asts)
        rules: list[_EqRule] = []
        for idx, law in enumerate(theory.law_asts):
            parsed = _parse_eq_law(law, k)
            if parsed is not None:
                n_v, lhs, rhs = parsed
                rules.append(_EqRule(law_idx=idx, num_vars=n_v, lhs=lhs, rhs=rhs))
        if not rules:
            return []

        axiom_sigs = {alpha_canonical_json(law) for law in theory.law_asts}
        # Pick variable counts to explore (1..4 depending on fields)
        has_b2 = "b2" in theory.field_kinds
        var_counts = [1, 2, 3, 4] if has_b2 else [1]
        discovered: list[tuple[str, Term, Term]] = []
        seen_props: set[str] = set()

        for n_vars in var_counts:
            if len(discovered) >= max_results:
                break
            A = bvar(m + k + n_vars)
            var_terms = [bvar(n_vars - 1 - r) for r in range(n_vars)]
            c0_terms = [bvar(m + k - 1 - s + n_vars) for s, kd in enumerate(theory.field_kinds) if kd == "c0"]
            u1_terms = [bvar(m + k - 1 - s + n_vars) for s, kd in enumerate(theory.field_kinds) if kd == "u1"]
            b2_terms = [bvar(m + k - 1 - s + n_vars) for s, kd in enumerate(theory.field_kinds) if kd == "b2"]

            # Uniform application grammar, with no named-law seed recipes.
            # Binary operators need at least 3 applications (size 7) for multi-step rewrites.
            from engine.structural_search import terms
            seed_max_size = 7 if has_b2 else 5
            seeds = terms(var_terms + c0_terms,
                          [(u, 1) for u in u1_terms] + [(f, 2) for f in b2_terms],
                          max_size=seed_max_size, max_terms=max(max_terms, 140) if has_b2 else max_terms)
            if has_b2:
                # Prioritize deeper binary terms (size >= 5) first so 3-application seeds are explored
                seeds.sort(key=_term_size, reverse=True)

            def _one_step_rewrites(t: Term) -> list[tuple[Term, Term]]:
                out: list[tuple[Term, Term]] = []
                # 1) Root rewrites (both directions)
                for r in rules:
                    h_ref = bvar(m - 1 - r.law_idx + n_vars)
                    for forward in (True, False):
                        pat = r.lhs if forward else r.rhs
                        rep = r.rhs if forward else r.lhs
                        binds: list[Term | None] = [None] * r.num_vars
                        if _match_rule_term(pat, t, r.num_vars, k, m, n_vars, binds) and all(b is not None for b in binds):
                            resolved = [b for b in binds if b is not None]
                            t_new = _subst_rule_term(rep, r.num_vars, k, m, n_vars, resolved)
                            if _term_size(t_new) <= 19:
                                pf = apps(h_ref, *resolved)
                                if not forward:
                                    pf = _symm_a(A, t_new, t, pf)
                                out.append((t_new, pf))
                # 2) Congruence under unary u1 or binary b2
                if t["tag"] == "app":
                    fn, arg = t["fn"], t["arg"]
                    if fn in u1_terms:
                        for arg2, p_arg in _one_step_rewrites(arg):
                            out.append((app(fn, arg2), _congr1_a(A, fn, arg, arg2, p_arg)))
                    elif fn["tag"] == "app" and fn["fn"] in b2_terms:
                        f_op, a1, a2 = fn["fn"], fn["arg"], arg
                        for a1_new, p1 in _one_step_rewrites(a1):
                            out.append((apps(f_op, a1_new, a2), _congr2_a(A, f_op, a1, a1_new, a2, a2, p1, _refl_a(A, a2))))
                        for a2_new, p2 in _one_step_rewrites(a2):
                            out.append((apps(f_op, a1, a2_new), _congr2_a(A, f_op, a1, a1, a2, a2_new, _refl_a(A, a1), p2)))
                return out

            for seed in seeds:
                if len(discovered) >= max_results:
                    break
                s_key = canonical_json(seed)
                # BFS from seed: key -> (term, dist, proof_from_seed)
                visited: dict[str, tuple[Term, int, Term]] = {s_key: (seed, 0, _refl_a(A, seed))}
                q: deque[str] = deque([s_key])
                while q and len(visited) < max_terms:
                    cur_k = q.popleft()
                    cur_t, dist, cur_pf = visited[cur_k]
                    if dist >= max_depth:
                        continue
                    for nxt_t, step_pf in _one_step_rewrites(cur_t):
                        nxt_k = canonical_json(nxt_t)
                        if nxt_k in visited:
                            continue
                        full_pf = step_pf if dist == 0 else _trans_a(A, seed, cur_t, nxt_t, cur_pf, step_pf)
                        visited[nxt_k] = (nxt_t, dist + 1, full_pf)
                        q.append(nxt_k)

                # Extract best multi-step (dist >= 2) derived equation from this rewrite graph
                candidates: list[tuple[int, int, Term, Term]] = []
                for tgt_t, dist, pf in visited.values():
                    if dist < 2 or tgt_t == seed:
                        continue
                    # Prefer simpler rhs (reduction) or deep structural rearrangement (e.g. 4-assoc)
                    candidates.append((dist, -_term_size(tgt_t), tgt_t, pf))
                candidates.sort(key=lambda item: (item[0], item[1]), reverse=True)

                for dist, _neg_sz, tgt_t, pf in candidates:
                    # Wrap in ∀ (x0 : A) ... (x_{n-1} : A)
                    prop_body: Term = _eq_a(A, seed, tgt_t)
                    proof_body: Term = pf
                    vnames = ["x", "y", "z", "w"]
                    for r in range(n_vars - 1, -1, -1):
                        A_at_r = bvar(m + k + r)
                        prop_body = forall_(A_at_r, prop_body, name=vnames[r])
                        proof_body = lam(A_at_r, proof_body, name=vnames[r])
                    # Check not already an axiom or duplicate
                    # Shift prop_body down by m to compare against raw law_asts? Just compare directly!
                    p_sig = alpha_canonical_json(prop_body)
                    if p_sig in seen_props:
                        continue
                    # Also skip if it equals any shifted input axiom
                    if any(alpha_canonical_json(shift_bvars(law, m)) == p_sig for law in theory.law_asts):
                        continue
                    seen_props.add(p_sig)
                    discovered.append((f"bounded_rewrite_d{dist}_v{n_vars}", prop_body, proof_body))
                    break

        return discovered


# ---------------------------------------------------------------------------
# Engine B: Abstract Horn-Clause / Preorder Equivalence & ∀∃ Group-like Deduction
# ---------------------------------------------------------------------------


class LegacyTemplateLogicEngine:
    """Historical domain-specific baseline. Never use for prior-free claims."""

    def discover_theorems(self, theory: BundledTheory) -> list[tuple[str, Term, Term]]:
        out: list[tuple[str, Term, Term]] = []
        k = len(theory.field_kinds)
        m = len(theory.law_asts)
        tags = theory.law_tags

        # 1) Preorder bundle (rel_refl + rel_trans on rel2 field)
        if "rel2" in theory.field_kinds and "rel_refl" in tags and "rel_trans" in tags:
            r_slot = theory.field_kinds.index("rel2")
            refl_i = tags.index("rel_refl")
            trans_i = tags.index("rel_trans")
            out.extend(self._preorder_internal_theorems(k, m, r_slot, refl_i, trans_i))

        # 2) Group-like bundle (assoc + rid + exists_inv on (b2, c0))
        if (
            "b2" in theory.field_kinds
            and "c0" in theory.field_kinds
            and "assoc" in tags
            and "rid" in tags
            and "exists_inv" in tags
        ):
            f_slot = theory.field_kinds.index("b2")
            e_slot = theory.field_kinds.index("c0")
            assoc_i = tags.index("assoc")
            rid_i = tags.index("rid")
            inv_i = tags.index("exists_inv")
            out.append(self._product_inverse_theorem(k, m, f_slot, e_slot, assoc_i, rid_i, inv_i))

        return out

    @staticmethod
    def _preorder_internal_theorems(
        k: int, m: int, r_slot: int, refl_i: int, trans_i: int
    ) -> list[tuple[str, Term, Term]]:
        res: list[tuple[str, Term, Term]] = []
        # Helper offsets at binder depth d
        A = lambda d: bvar(m + k + d)
        R = lambda d: bvar(m + k - 1 - r_slot + d)
        h_refl = lambda d: bvar(m - 1 - refl_i + d)
        h_trans = lambda d: bvar(m - 1 - trans_i + d)

        # (a) 3-step transitivity: ∀ w x y z, R w x → R x y → R y z → R w z
        # Binders: w(6), x(5), y(4), z(3), h1(2), h2(1), h3(0) -> depth 7
        prop_t3 = forall_(
            A(0),
            forall_(
                A(1),
                forall_(
                    A(2),
                    forall_(
                        A(3),
                        arrow(
                            apps(R(4), bvar(3), bvar(2)),
                            arrow(
                                apps(R(5), bvar(3), bvar(2)),
                                arrow(apps(R(6), bvar(3), bvar(2)), apps(R(7), bvar(6), bvar(3))),
                            ),
                        ),
                        name="z",
                    ),
                    name="y",
                ),
                name="x",
            ),
            name="w",
        )
        # Proof at depth 7: h_trans w y z (h_trans w x y h1 h2) h3
        step12 = apps(h_trans(7), bvar(6), bvar(5), bvar(4), bvar(2), bvar(1))
        pf_body_t3 = apps(h_trans(7), bvar(6), bvar(4), bvar(3), step12, bvar(0))
        pf_t3 = lam(
            A(0),
            lam(
                A(1),
                lam(
                    A(2),
                    lam(
                        A(3),
                        lam(
                            apps(R(4), bvar(3), bvar(2)),
                            lam(
                                apps(R(5), bvar(3), bvar(2)),
                                lam(apps(R(6), bvar(3), bvar(2)), pf_body_t3, name="h3"),
                                name="h2",
                            ),
                            name="h1",
                        ),
                        name="z",
                    ),
                    name="y",
                ),
                name="x",
            ),
            name="w",
        )
        res.append(("preorder_trans3", prop_t3, pf_t3))

        # (b) Induced equivalence Equiv_R(x, y) := And (R x y) (R y x) is reflexive: ∀ x, And (R x x) (R x x)
        prop_eq_refl = forall_(
            A(0),
            apps(const(AND_NAME), apps(R(1), bvar(0), bvar(0)), apps(R(1), bvar(0), bvar(0))),
            name="x",
        )
        rxx = app(h_refl(1), bvar(0))
        pf_eq_refl = lam(
            A(0),
            apps(const(AND_INTRO_NAME), apps(R(1), bvar(0), bvar(0)), apps(R(1), bvar(0), bvar(0)), rxx, rxx),
            name="x",
        )
        res.append(("preorder_equiv_refl", prop_eq_refl, pf_eq_refl))

        # (c) Induced equivalence Equiv_R(x, y) is symmetric: ∀ x y, And (R x y) (R y x) → And (R y x) (R x y)
        # Binders: x(2), y(1), h(0) -> depth 3
        and_xy_2 = apps(const(AND_NAME), apps(R(2), bvar(1), bvar(0)), apps(R(2), bvar(0), bvar(1)))
        and_yx_3 = apps(const(AND_NAME), apps(R(3), bvar(1), bvar(2)), apps(R(3), bvar(2), bvar(1)))
        prop_eq_symm = forall_(A(0), forall_(A(1), arrow(and_xy_2, and_yx_3), name="y"), name="x")
        # Inside h (depth 3): And.rec (R x y) (R y x) (fun _ => And (R y x) (R x y)) (fun h1 h2 => And.intro (R y x) (R x y) h2 h1) h
        r_xy_3 = apps(R(3), bvar(2), bvar(1))
        r_yx_3 = apps(R(3), bvar(1), bvar(2))
        motive_symm = lam(apps(const(AND_NAME), r_xy_3, r_yx_3), shift_bvars(and_yx_3, 1), name="_")
        minor_symm = lam(
            r_xy_3,
            lam(
                shift_bvars(r_yx_3, 1),
                apps(const(AND_INTRO_NAME), shift_bvars(r_yx_3, 2), shift_bvars(r_xy_3, 2), bvar(0), bvar(1)),
                name="h2",
            ),
            name="h1",
        )
        pf_eq_symm = lam(
            A(0),
            lam(
                A(1),
                lam(and_xy_2, apps(const(AND_REC_NAME), r_xy_3, r_yx_3, motive_symm, minor_symm, bvar(0)), name="h"),
                name="y",
            ),
            name="x",
        )
        res.append(("preorder_equiv_symm", prop_eq_symm, pf_eq_symm))
        return res

    @staticmethod
    def _product_inverse_theorem(
        k: int, m: int, f_slot: int, e_slot: int, assoc_i: int, rid_i: int, inv_i: int
    ) -> tuple[str, Term, Term]:
        """Prove ``∀ x y : A, ∃ z : A, Eq A (f (f x y) z) e`` from assoc + rid + exists_inv."""
        A = lambda d: bvar(m + k + d)
        F = lambda d: bvar(m + k - 1 - f_slot + d)
        E = lambda d: bvar(m + k - 1 - e_slot + d)
        h_assoc = lambda d: bvar(m - 1 - assoc_i + d)
        h_rid = lambda d: bvar(m - 1 - rid_i + d)
        h_inv = lambda d: bvar(m - 1 - inv_i + d)

        # Target: ∀ (x y : A), Exists.{1} A (fun z => Eq A (f (f x y) z) e)
        # Inside z (depth 3): x=2, y=1, z=0
        goal_pred = lambda d, x_v, y_v: lam(
            A(d),
            _eq_a(A(d + 1), apps(F(d + 1), apps(F(d + 1), shift_bvars(x_v, 1), shift_bvars(y_v, 1)), bvar(0)), E(d + 1)),
            name="z",
        )
        goal_ex = lambda d, x_v, y_v: apps(const(EXISTS_NAME, [1]), A(d), goal_pred(d, x_v, y_v))
        prop = forall_(A(0), forall_(A(1), goal_ex(2, bvar(1), bvar(0)), name="y"), name="x")

        # Proof:
        # fun x y =>
        #   Exists.rec A (fun y' => Eq (f y y') e) (fun _ => goal)
        #     (fun y' hy =>
        #       Exists.rec A (fun x' => Eq (f x x') e) (fun _ => goal)
        #         (fun x' hx =>
        #           Exists.intro A (fun z => Eq (f (f x y) z) e) (f y' x') <pf_eq>)
        #         (h_inv x))
        #     (h_inv y)
        # At innermost depth 6: x=5, y=4, y'=3, hy=2, x'=1, hx=0
        d = 6
        x6, y6, yp6, hy6, xp6, hx6 = bvar(5), bvar(4), bvar(3), bvar(2), bvar(1), bvar(0)
        f6, e6, a6 = F(d), E(d), A(d)
        # Chain for f (f x y) (f y' x') = e:
        # t0 = f (f x y) (f y' x')
        # t1 = f x (f y (f y' x'))         via assoc x y (f y' x')
        # t2 = f x (f (f y y') x')         via congr_arg (f x) (symm (assoc y y' x'))
        # t3 = f x (f e x')                Wait: we have rid (f z e = z), NOT lid!
        # So instead reverse the order: f (f x y) (f y' x')
        #   t0 = f (f x y) (f y' x')
        #   t1 = f (f (f x y) y') x'       via symm (assoc (f x y) y' x')
        #   t2 = f (f x (f y y')) x'       via congr2 f (assoc x y y') refl
        #   t3 = f (f x e) x'              via congr2 f (congr2 f refl hy) refl
        #   t4 = f x x'                    via congr2 f (rid x) refl
        #   t5 = e                         via hx
        z_wit = apps(f6, yp6, xp6)
        t0 = apps(f6, apps(f6, x6, y6), z_wit)
        t1 = apps(f6, apps(f6, apps(f6, x6, y6), yp6), xp6)
        t2 = apps(f6, apps(f6, x6, apps(f6, y6, yp6)), xp6)
        t3 = apps(f6, apps(f6, x6, e6), xp6)
        t4 = apps(f6, x6, xp6)
        p01 = _symm_a(a6, t1, t0, apps(h_assoc(d), apps(f6, x6, y6), yp6, xp6))
        p12 = _congr2_a(a6, f6, apps(f6, apps(f6, x6, y6), yp6), apps(f6, x6, apps(f6, y6, yp6)), xp6, xp6, apps(h_assoc(d), x6, y6, yp6), _refl_a(a6, xp6))
        p23_inner = _congr2_a(a6, f6, x6, x6, apps(f6, y6, yp6), e6, _refl_a(a6, x6), hy6)
        p23 = _congr2_a(a6, f6, apps(f6, x6, apps(f6, y6, yp6)), apps(f6, x6, e6), xp6, xp6, p23_inner, _refl_a(a6, xp6))
        p34 = _congr2_a(a6, f6, apps(f6, x6, e6), x6, xp6, xp6, app(h_rid(d), x6), _refl_a(a6, xp6))
        p02 = _trans_a(a6, t0, t1, t2, p01, p12)
        p03 = _trans_a(a6, t0, t2, t3, p02, p23)
        p04 = _trans_a(a6, t0, t3, t4, p03, p34)
        p05 = _trans_a(a6, t0, t4, e6, p04, hx6)

        inner_intro = apps(const(EXISTS_INTRO_NAME, [1]), a6, goal_pred(6, x6, y6), z_wit, p05)
        # Wrap inner Exists.rec at depth 4 (x=3, y=2, y'=1, hy=0)
        pred_x4 = lam(A(4), _eq_a(A(5), apps(F(5), bvar(4), bvar(0)), E(5)), name="x'")
        ex_x4 = apps(const(EXISTS_NAME, [1]), A(4), pred_x4)
        motive_x4 = lam(ex_x4, goal_ex(5, bvar(4), bvar(3)), name="_")
        minor_x4 = lam(
            A(4),
            lam(_eq_a(A(5), apps(F(5), bvar(4), bvar(0)), E(5)), inner_intro, name="hx"),
            name="x'",
        )
        elim_x4 = apps(const(EXISTS_REC_NAME, [1]), A(4), pred_x4, motive_x4, minor_x4, app(h_inv(4), bvar(3)))

        # Wrap outer Exists.rec at depth 2 (x=1, y=0)
        pred_y2 = lam(A(2), _eq_a(A(3), apps(F(3), bvar(1), bvar(0)), E(3)), name="y'")
        ex_y2 = apps(const(EXISTS_NAME, [1]), A(2), pred_y2)
        motive_y2 = lam(ex_y2, goal_ex(3, bvar(2), bvar(1)), name="_")
        minor_y2 = lam(
            A(2),
            lam(_eq_a(A(3), apps(F(3), bvar(1), bvar(0)), E(3)), elim_x4, name="hy"),
            name="y'",
        )
        elim_y2 = apps(const(EXISTS_REC_NAME, [1]), A(2), pred_y2, motive_y2, minor_y2, app(h_inv(2), bvar(0)))
        pf = lam(A(0), lam(A(1), elim_y2, name="y"), name="x")
        return ("group_product_inverse", prop, pf)


# ---------------------------------------------------------------------------
# Unified Theory-Internal Explorer + 1-Step Universal Transfer
# ---------------------------------------------------------------------------


class AbstractTheoryProver:
    """Runs internal deduction on a ``BundledTheory`` and transfers every theorem in 1 step."""

    def __init__(self, *, legacy_templates: bool = False) -> None:
        from engine.structural_logic import StructuralLogicEngine
        self.eq_engine = BoundedRewriteEngine()
        self.logic_engine = LegacyTemplateLogicEngine() if legacy_templates else StructuralLogicEngine()

    def explore_theory(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        theory: BundledTheory,
        *,
        max_theorems: int = 8,
        step: int = 100,
    ) -> dict[str, Any]:
        ensure_f1_eq_helpers(client, db)
        raw_results: list[tuple[str, Term, Term]] = []
        raw_results.extend(self.logic_engine.discover_theorems(theory))
        raw_results.extend(self.eq_engine.discover_theorems(theory, max_results=max_theorems))

        abstract_theorems: list[dict[str, Any]] = []
        transferred_theorems: list[dict[str, Any]] = []
        rejected_candidates: list[dict[str, Any]] = []
        seen_sigs: set[str] = set()

        for tag, target_prop, proof_body in raw_results:
            if len(abstract_theorems) >= max_theorems:
                break
            psig = alpha_canonical_json(target_prop)
            if psig in seen_sigs:
                continue
            seen_sigs.add(psig)

            thm_name = _next_numbered_name(db, "MG.TThm.")
            decl = _build_theory_theorem_decl(thm_name, theory, target_prop, proof_body)
            res = client.check_decl(decl, commit=True)
            if not res.get("ok"):
                rejected_candidates.append({"stage": "abstract", "tag": tag, "error": res.get("error")})
                continue
            db.record_declaration(
                "theorem",
                thm_name,
                decl["type"],
                value_ast=decl["value"],
                used_axioms=res.get("used_axioms", []),
                step_discovered=step,
                origin="abstraction",
                dependencies=[(theory.name, "type_uses")],
            )

            # 1-Step Universal Transfer to ALL concrete instances of `theory`!
            xfers_for_thm: list[dict[str, Any]] = []
            for inst_idx, inst in enumerate(theory.instances, 1):
                xfer_name = f"MG.Xfer.{thm_name.split('.')[-1]}_{inst_idx}"
                concrete_prop = _instantiate_target_prop(target_prop, theory, inst["carrier"], inst["fields"])
                xfer_val = app(const(thm_name), const(inst["name"]))
                x_res = client.check_decl(prove_decl(xfer_name, concrete_prop, xfer_val), commit=True)
                if not x_res.get("ok"):
                    rejected_candidates.append({"stage": "transfer", "instance": inst["name"],
                                                "error": x_res.get("error")})
                    continue
                db.record_declaration(
                    "theorem",
                    xfer_name,
                    concrete_prop,
                    value_ast=xfer_val,
                    used_axioms=x_res.get("used_axioms", []),
                    step_discovered=step,
                    origin="abstraction",
                    dependencies=[(thm_name, "proof_uses"), (inst["name"], "proof_uses")],
                )
                rec = {
                    "name": xfer_name,
                    "from_abstract": thm_name,
                    "instance": inst["name"],
                    "carrier": inst["carrier"],
                    "used_axioms": x_res.get("used_axioms", []),
                }
                xfers_for_thm.append(rec)
                transferred_theorems.append(rec)

            abstract_theorems.append(
                {
                    "name": thm_name,
                    "tag": tag,
                    "theory": theory.name,
                    "num_transfers": len(xfers_for_thm),
                    "used_axioms": res.get("used_axioms", []),
                    "target_prop": target_prop,
                }
            )

        return {
            "theory_name": theory.name,
            "law_tags": list(theory.law_tags),
            "distinct_types": list(theory.distinct_types),
            "num_instances": len(theory.instances),
            "abstract_theorems": abstract_theorems,
            "transferred_theorems": transferred_theorems,
            "rejected_candidates": rejected_candidates,
        }
