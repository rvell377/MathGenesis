"""Domain-independent bounded BFS equational rewriter over concrete proved lemmas.

Used by B1 (concrete lemma reuse) and B2 (instantiated abstract axiom reuse).
Produces pure Core Term AST proofs using only ``MG.F1.Eq.refl`` and the declared
F1 equality helpers (``eq_symm``, ``eq_trans``, ``congr_arg``, ``congr_arg2``).
Failure returns ``None`` (unknown, never false).
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass

from engine.ast_types import Term, app, apps, bvar, canonical_json, const, lam
from engine.search import (
    CONGR_ARG2_NAME,
    CONGR_ARG_NAME,
    EQ_NAME,
    EQ_REFL_NAME,
    EQ_SYMM_NAME,
    EQ_TRANS_NAME,
)


@dataclass(frozen=True)
class ConcreteEqRule:
    thm_name: str
    num_vars: int
    lhs: Term
    rhs: Term


def parse_concrete_eq(goal: Term, carrier_name: str) -> tuple[int, Term, Term] | None:
    """Parse ``∀ (x0 : T) ... (x_{n-1} : T), Eq.{1} T lhs rhs``."""
    nv = 0
    cur = goal
    while cur.get("tag") == "forall":
        bt = cur["binderType"]
        if bt.get("tag") != "const" or bt["name"] != carrier_name:
            return None
        nv += 1
        cur = cur["body"]
    if nv == 0 or cur.get("tag") != "app":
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
        and ty_arg.get("tag") == "const"
        and ty_arg["name"] == carrier_name
    ):
        return nv, lhs, rhs
    return None


def _term_size(t: Term) -> int:
    if t["tag"] == "app":
        return 1 + _term_size(t["fn"]) + _term_size(t["arg"])
    return 1


def _match(pat: Term, tgt: Term, num_vars: int, binds: list[Term | None]) -> bool:
    ptag = pat["tag"]
    if ptag == "bvar":
        idx = pat["idx"]
        if 0 <= idx < num_vars:
            slot = num_vars - 1 - idx
            if binds[slot] is None:
                binds[slot] = tgt
                return True
            return binds[slot] == tgt
        return False
    if ptag == "app":
        if tgt.get("tag") != "app":
            return False
        return _match(pat["fn"], tgt["fn"], num_vars, binds) and _match(pat["arg"], tgt["arg"], num_vars, binds)
    return pat == tgt


def _subst(pat: Term, num_vars: int, binds: list[Term]) -> Term:
    ptag = pat["tag"]
    if ptag == "bvar":
        idx = pat["idx"]
        return binds[num_vars - 1 - idx]
    if ptag == "app":
        return app(_subst(pat["fn"], num_vars, binds), _subst(pat["arg"], num_vars, binds))
    return dict(pat)


def _refl(T: Term, x: Term) -> Term:
    return apps(const(EQ_REFL_NAME, [1]), T, x)


def _symm(T: Term, a: Term, b: Term, h: Term) -> Term:
    return apps(const(EQ_SYMM_NAME, [1]), T, a, b, h)


def _trans(T: Term, a: Term, b: Term, c: Term, h1: Term, h2: Term) -> Term:
    return apps(const(EQ_TRANS_NAME, [1]), T, a, b, c, h1, h2)


def _congr1(T: Term, f: Term, a: Term, b: Term, h: Term) -> Term:
    return apps(const(CONGR_ARG_NAME, [1, 1]), T, T, f, a, b, h)


def _congr2(T: Term, f: Term, a1: Term, a2: Term, b1: Term, b2: Term, ha: Term, hb: Term) -> Term:
    return apps(const(CONGR_ARG2_NAME, [1, 1, 1]), T, T, T, f, a1, a2, b1, b2, ha, hb)


def prove_by_concrete_rewriting(
    carrier_name: str,
    op_name: str,
    op_arity: int,
    lemmas: list[tuple[str, Term]],
    target_goal: Term,
    *,
    max_nodes: int = 80,
    max_depth: int = 3,
    max_term_size: int = 13,
) -> Term | None:
    """Attempt to prove ``target_goal`` via bounded BFS rewriting from ``lemmas``."""
    parsed = parse_concrete_eq(target_goal, carrier_name)
    if parsed is None:
        return None
    nv, start_t, goal_t = parsed
    T = const(carrier_name)
    op_c = const(op_name)

    if start_t == goal_t:
        pf: Term = _refl(T, start_t)
        for _ in range(nv):
            pf = lam(T, pf)
        return pf

    rules: list[ConcreteEqRule] = []
    for thm_name, lem_goal in lemmas:
        p = parse_concrete_eq(lem_goal, carrier_name)
        if p is not None:
            rules.append(ConcreteEqRule(thm_name=thm_name, num_vars=p[0], lhs=p[1], rhs=p[2]))
    if not rules:
        return None

    def _step_rewrites(t: Term) -> list[tuple[Term, Term]]:
        out: list[tuple[Term, Term]] = []
        for r in rules:
            for forward in (True, False):
                pat = r.lhs if forward else r.rhs
                rep = r.rhs if forward else r.lhs
                binds: list[Term | None] = [None] * r.num_vars
                if _match(pat, t, r.num_vars, binds) and all(b is not None for b in binds):
                    resolved = [b for b in binds if b is not None]
                    t_new = _subst(rep, r.num_vars, resolved)
                    if _term_size(t_new) <= max_term_size:
                        pf_step = apps(const(r.thm_name), *resolved)
                        if not forward:
                            pf_step = _symm(T, t_new, t, pf_step)
                        out.append((t_new, pf_step))
        if t["tag"] == "app":
            fn, arg = t["fn"], t["arg"]
            if op_arity == 1 and fn == op_c:
                for arg2, p_arg in _step_rewrites(arg):
                    out.append((app(op_c, arg2), _congr1(T, op_c, arg, arg2, p_arg)))
            elif op_arity == 2 and fn["tag"] == "app" and fn["fn"] == op_c:
                a1, a2 = fn["arg"], arg
                for a1_new, p1 in _step_rewrites(a1):
                    out.append((apps(op_c, a1_new, a2), _congr2(T, op_c, a1, a1_new, a2, a2, p1, _refl(T, a2))))
                for a2_new, p2 in _step_rewrites(a2):
                    out.append((apps(op_c, a1, a2_new), _congr2(T, op_c, a1, a1, a2, a2_new, _refl(T, a1), p2)))
        return out

    start_k = canonical_json(start_t)
    goal_k = canonical_json(goal_t)
    visited: dict[str, tuple[Term, int, Term]] = {start_k: (start_t, 0, _refl(T, start_t))}
    q: deque[str] = deque([start_k])

    while q and len(visited) < max_nodes:
        cur_k = q.popleft()
        cur_t, dist, cur_pf = visited[cur_k]
        if dist >= max_depth:
            continue
        for nxt_t, step_pf in _step_rewrites(cur_t):
            nxt_k = canonical_json(nxt_t)
            if nxt_k in visited:
                continue
            full_pf = step_pf if dist == 0 else _trans(T, start_t, cur_t, nxt_t, cur_pf, step_pf)
            if nxt_k == goal_k:
                pf_final: Term = full_pf
                for _ in range(nv):
                    pf_final = lam(T, pf_final)
                return pf_final
            visited[nxt_k] = (nxt_t, dist + 1, full_pf)
            q.append(nxt_k)
    return None
