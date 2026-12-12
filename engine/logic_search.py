"""Propositional logic conjecture generation, truth-table refutation, and Core-AST proof search.

Operates purely on Lean 4 Core Term ASTs (zero tactics, zero ``Init``), targeting
``Foundations.F1`` (constructive) and optionally ``MG.Axiom.em`` (classical).
"""

from __future__ import annotations

import itertools
import random
from dataclasses import dataclass
from typing import Any, Callable

from engine.ast_types import (
    PROP,
    Term,
    app,
    apps,
    ast_hash,
    bvar,
    const,
    forall_,
    lam,
    prove_decl,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB

# ---------------------------------------------------------------------------
# Propositional Formula AST & Lean Core Term translation
# ---------------------------------------------------------------------------

VAR_NAMES: tuple[str, ...] = ("p", "q", "r", "s")

_C_TRUE = const("MG.F1.True")
_C_TRUE_INTRO = const("MG.F1.True.intro")
_C_FALSE = const("MG.F1.False")
_C_FALSE_REC = const("MG.F1.False.rec", [0])
_C_AND = const("MG.F1.And")
_C_AND_INTRO = const("MG.F1.And.intro")
_C_AND_REC = const("MG.F1.And.rec", [0])
_C_OR = const("MG.F1.Or")
_C_OR_INL = const("MG.F1.Or.inl")
_C_OR_INR = const("MG.F1.Or.inr")
_C_OR_REC = const("MG.F1.Or.rec")
_C_NOT = const("MG.F1.Not")
_C_EM = const("MG.Axiom.em")


class Formula:
    """Base class for immutable propositional formulas."""


@dataclass(frozen=True)
class Var(Formula):
    idx: int


@dataclass(frozen=True)
class Top(Formula):
    pass


@dataclass(frozen=True)
class Bot(Formula):
    pass


@dataclass(frozen=True)
class Not(Formula):
    a: Formula


@dataclass(frozen=True)
class And(Formula):
    a: Formula
    b: Formula


@dataclass(frozen=True)
class Or(Formula):
    a: Formula
    b: Formula


@dataclass(frozen=True)
class Imp(Formula):
    a: Formula
    b: Formula


def format_formula(f: Formula) -> str:
    """Pretty-print a propositional formula for logs and summaries."""
    if isinstance(f, Var):
        return VAR_NAMES[f.idx] if f.idx < len(VAR_NAMES) else f"p{f.idx}"
    if isinstance(f, Top):
        return "True"
    if isinstance(f, Bot):
        return "False"
    if isinstance(f, Not):
        inner = format_formula(f.a)
        return f"¬{inner}" if isinstance(f.a, (Var, Top, Bot, Not)) else f"¬({inner})"
    if isinstance(f, And):
        l = format_formula(f.a)
        r = format_formula(f.b)
        if isinstance(f.a, (Imp, Or)):
            l = f"({l})"
        if isinstance(f.b, (Imp, Or)):
            r = f"({r})"
        return f"{l} ∧ {r}"
    if isinstance(f, Or):
        l = format_formula(f.a)
        r = format_formula(f.b)
        if isinstance(f.a, Imp):
            l = f"({l})"
        if isinstance(f.b, Imp):
            r = f"({r})"
        return f"{l} ∨ {r}"
    if isinstance(f, Imp):
        l = format_formula(f.a)
        r = format_formula(f.b)
        if isinstance(f.a, Imp):
            l = f"({l})"
        return f"{l} → {r}"
    raise TypeError(f"Unknown formula: {f!r}")


def formula_vars(f: Formula) -> set[int]:
    """Collect variable indices occurring in ``f``."""
    if isinstance(f, Var):
        return {f.idx}
    if isinstance(f, (Top, Bot)):
        return set()
    if isinstance(f, Not):
        return formula_vars(f.a)
    if isinstance(f, (And, Or, Imp)):
        return formula_vars(f.a) | formula_vars(f.b)
    raise TypeError(f"Unknown formula: {f!r}")


def eval_formula(f: Formula, env: tuple[bool, ...]) -> bool:
    """Evaluate a propositional formula under a Boolean assignment."""
    if isinstance(f, Var):
        return env[f.idx]
    if isinstance(f, Top):
        return True
    if isinstance(f, Bot):
        return False
    if isinstance(f, Not):
        return not eval_formula(f.a, env)
    if isinstance(f, And):
        return eval_formula(f.a, env) and eval_formula(f.b, env)
    if isinstance(f, Or):
        return eval_formula(f.a, env) or eval_formula(f.b, env)
    if isinstance(f, Imp):
        return (not eval_formula(f.a, env)) or eval_formula(f.b, env)
    raise TypeError(f"Unknown formula: {f!r}")


def find_counterexample(f: Formula, n_vars: int) -> dict[str, bool] | None:
    """Return a falsifying Boolean assignment, or ``None`` if ``f`` is a tautology."""
    for vals in itertools.product((False, True), repeat=n_vars):
        if not eval_formula(f, vals):
            return {
                (VAR_NAMES[i] if i < len(VAR_NAMES) else f"p{i}"): vals[i]
                for i in range(n_vars)
            }
    return None


def formula_to_term(f: Formula, n_vars: int, hyp_depth: int = 0) -> Term:
    """Translate ``f`` to a Lean Core Term AST at hypothesis binder depth ``hyp_depth``."""
    if isinstance(f, Var):
        return bvar(hyp_depth + (n_vars - 1 - f.idx))
    if isinstance(f, Top):
        return _C_TRUE
    if isinstance(f, Bot):
        return _C_FALSE
    if isinstance(f, Not):
        return app(_C_NOT, formula_to_term(f.a, n_vars, hyp_depth))
    if isinstance(f, And):
        return apps(
            _C_AND,
            formula_to_term(f.a, n_vars, hyp_depth),
            formula_to_term(f.b, n_vars, hyp_depth),
        )
    if isinstance(f, Or):
        return apps(
            _C_OR,
            formula_to_term(f.a, n_vars, hyp_depth),
            formula_to_term(f.b, n_vars, hyp_depth),
        )
    if isinstance(f, Imp):
        return forall_(
            formula_to_term(f.a, n_vars, hyp_depth),
            formula_to_term(f.b, n_vars, hyp_depth + 1),
        )
    raise TypeError(f"Unknown formula: {f!r}")


def conjecture_to_type_ast(f: Formula, n_vars: int) -> Term:
    """Wrap ``f`` in ``∀ (p : Prop) ..., <f>``."""
    term = formula_to_term(f, n_vars, hyp_depth=0)
    for i in range(n_vars - 1, -1, -1):
        vname = VAR_NAMES[i] if i < len(VAR_NAMES) else f"p{i}"
        term = forall_(PROP, term, name=vname)
    return term


# ---------------------------------------------------------------------------
# Conjecture Generator
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LogicConjecture:
    name: str
    n_vars: int
    formula: Formula
    type_ast: Term
    ast_hash: str


class LogicConjectureGenerator:
    """Generates systematic and seeded propositional logic conjectures over 1..3 vars."""

    @staticmethod
    def core_schemas() -> list[tuple[str, int, Formula]]:
        p, q, r = Var(0), Var(1), Var(2)
        return [
            # 1-variable laws & non-tautologies
            ("id", 1, Imp(p, p)),
            ("ex_falso", 1, Imp(Bot(), p)),
            ("to_true", 1, Imp(p, Top())),
            ("dni", 1, Imp(p, Not(Not(p)))),
            ("dne", 1, Imp(Not(Not(p)), p)),
            ("em", 1, Or(p, Not(p))),
            ("non_contradiction", 1, Not(And(p, Not(p)))),
            ("triple_neg", 1, Imp(Not(Not(Not(p))), Not(p))),
            ("and_idem_l", 1, Imp(And(p, p), p)),
            ("and_idem_r", 1, Imp(p, And(p, p))),
            ("or_idem_l", 1, Imp(Or(p, p), p)),
            ("or_idem_r", 1, Imp(p, Or(p, p))),
            ("false_p_to_bot", 1, Imp(p, Bot())),
            ("false_top_to_p", 1, Imp(Top(), p)),
            ("false_not_p_to_p", 1, Imp(Not(p), p)),
            # 2-variable laws & non-tautologies
            ("and_comm", 2, Imp(And(p, q), And(q, p))),
            ("or_comm", 2, Imp(Or(p, q), Or(q, p))),
            ("and_elim_l", 2, Imp(And(p, q), p)),
            ("and_elim_r", 2, Imp(And(p, q), q)),
            ("or_intro_l", 2, Imp(p, Or(p, q))),
            ("or_intro_r", 2, Imp(q, Or(p, q))),
            ("contrapositive", 2, Imp(Imp(p, q), Imp(Not(q), Not(p)))),
            ("contrapositive_conv", 2, Imp(Imp(Not(q), Not(p)), Imp(p, q))),
            ("demorgan_nor_to_and", 2, Imp(Not(Or(p, q)), And(Not(p), Not(q)))),
            ("demorgan_and_to_nor", 2, Imp(And(Not(p), Not(q)), Not(Or(p, q)))),
            ("demorgan_or_to_nand", 2, Imp(Or(Not(p), Not(q)), Not(And(p, q)))),
            ("demorgan_nand_to_or", 2, Imp(Not(And(p, q)), Or(Not(p), Not(q)))),
            ("peirce", 2, Imp(Imp(Imp(p, q), p), p)),
            ("imp_to_or", 2, Imp(Imp(p, q), Or(Not(p), q))),
            ("or_to_imp", 2, Imp(Or(Not(p), q), Imp(p, q))),
            ("const_k", 2, Imp(p, Imp(q, p))),
            ("pair_intro", 2, Imp(p, Imp(q, And(p, q)))),
            ("disj_syllogism", 2, Imp(Or(p, q), Imp(Not(p), q))),
            ("false_or_to_and", 2, Imp(Or(p, q), And(p, q))),
            ("false_p_to_q", 2, Imp(p, q)),
            ("false_imp_conv", 2, Imp(Imp(p, q), Imp(q, p))),
            ("false_or_elim_l", 2, Imp(Or(p, q), p)),
            # 3-variable laws & non-tautologies
            ("and_assoc_lr", 3, Imp(And(And(p, q), r), And(p, And(q, r)))),
            ("and_assoc_rl", 3, Imp(And(p, And(q, r)), And(And(p, q), r))),
            ("or_assoc_lr", 3, Imp(Or(Or(p, q), r), Or(p, Or(q, r)))),
            ("or_assoc_rl", 3, Imp(Or(p, Or(q, r)), Or(Or(p, q), r))),
            ("syllogism", 3, Imp(Imp(p, q), Imp(Imp(q, r), Imp(p, r)))),
            ("comb_s", 3, Imp(Imp(p, Imp(q, r)), Imp(Imp(p, q), Imp(p, r)))),
            ("curry", 3, Imp(Imp(And(p, q), r), Imp(p, Imp(q, r)))),
            ("uncurry", 3, Imp(Imp(p, Imp(q, r)), Imp(And(p, q), r))),
            ("and_or_distrib_lr", 3, Imp(And(p, Or(q, r)), Or(And(p, q), And(p, r)))),
            ("and_or_distrib_rl", 3, Imp(Or(And(p, q), And(p, r)), And(p, Or(q, r)))),
            ("or_elim_cases", 3, Imp(Imp(p, r), Imp(Imp(q, r), Imp(Or(p, q), r)))),
            ("false_bad_syllogism", 3, Imp(Imp(p, q), Imp(Imp(r, q), Imp(p, r)))),
        ]

    @staticmethod
    def _random_formula(rng: random.Random, n_vars: int, max_depth: int) -> Formula:
        if max_depth <= 0 or rng.random() < 0.35:
            choice = rng.randrange(n_vars + 2)
            if choice < n_vars:
                return Var(choice)
            return Top() if choice == n_vars else Bot()
        op = rng.choice(("not", "and", "or", "imp"))
        if op == "not":
            return Not(LogicConjectureGenerator._random_formula(rng, n_vars, max_depth - 1))
        a = LogicConjectureGenerator._random_formula(rng, n_vars, max_depth - 1)
        b = LogicConjectureGenerator._random_formula(rng, n_vars, max_depth - 1)
        if op == "and":
            return And(a, b)
        if op == "or":
            return Or(a, b)
        return Imp(a, b)

    def generate(self, *, seed: int = 42, max_conjectures: int = 60) -> list[LogicConjecture]:
        """Generate deduplicated propositional logic conjectures."""
        seen: set[str] = set()
        out: list[LogicConjecture] = []

        def _add(name: str, n_vars: int, formula: Formula) -> None:
            if len(out) >= max_conjectures:
                return
            t_ast = conjecture_to_type_ast(formula, n_vars)
            h = ast_hash(t_ast)
            if h in seen:
                return
            seen.add(h)
            out.append(LogicConjecture(name=name, n_vars=n_vars, formula=formula, type_ast=t_ast, ast_hash=h))

        for name, n_vars, formula in self.core_schemas():
            _add(name, n_vars, formula)

        rng = random.Random(seed)
        attempts = 0
        extra_idx = 0
        while len(out) < max_conjectures and attempts < max_conjectures * 20:
            attempts += 1
            n_vars = rng.choice((1, 2, 3))
            lhs = self._random_formula(rng, n_vars, max_depth=2)
            rhs = self._random_formula(rng, n_vars, max_depth=2)
            formula = Imp(lhs, rhs)
            extra_idx += 1
            _add(f"gen_{extra_idx:03d}", n_vars, formula)

        return out


# ---------------------------------------------------------------------------
# Pure Core Term AST Proof Searcher (Intuitionistic + Optional Classical EM)
# ---------------------------------------------------------------------------

TermFn = Callable[[int], Term]
CtxEntry = tuple[Formula, TermFn]


def _bvar_fn(bind_depth: int) -> TermFn:
    return lambda cur_depth: bvar(cur_depth - 1 - bind_depth)


def _app_fn(fn: TermFn, arg: TermFn) -> TermFn:
    return lambda cur_depth: app(fn(cur_depth), arg(cur_depth))


class LogicProofSearcher:
    """Natural-deduction / sequent calculus searcher emitting verified Lean Core Term ASTs."""

    def __init__(self, *, max_depth: int = 12, max_nodes: int = 2000) -> None:
        self.max_depth = max_depth
        self.max_nodes = max_nodes

    def search(
        self,
        formula: Formula,
        n_vars: int,
        *,
        use_classical: bool = False,
    ) -> Term | None:
        """Search for a Core Term AST proof of ``∀ (p_0 ... p_{n-1} : Prop), formula``.

        Always tries pure intuitionistic search first so constructively valid
        theorems never incur a ``MG.Axiom.em`` dependency.
        """
        body = self._run(formula, n_vars, use_classical=False)
        if body is None and use_classical:
            body = self._run(formula, n_vars, use_classical=True)
        if body is None:
            return None

        proof = body
        for i in range(n_vars - 1, -1, -1):
            vname = VAR_NAMES[i] if i < len(VAR_NAMES) else f"p{i}"
            proof = lam(PROP, proof, name=vname)
        return proof

    def _run(self, formula: Formula, n_vars: int, *, use_classical: bool) -> Term | None:
        self._nodes = 0
        all_vars = tuple(sorted(formula_vars(formula)))
        return self._prove(
            ctx=(),
            goal=formula,
            n_vars=n_vars,
            cur_depth=0,
            depth_left=self.max_depth,
            use_classical=use_classical,
            em_vars=all_vars,
            split_vars=frozenset(),
        )

    def _ex_falso(self, bot_tm: Term, goal: Formula, n_vars: int, cur_depth: int) -> Term:
        motive = lam(_C_FALSE, formula_to_term(goal, n_vars, cur_depth + 1))
        return apps(_C_FALSE_REC, motive, bot_tm)

    def _saturate(self, ctx: tuple[CtxEntry, ...]) -> tuple[tuple[CtxEntry, ...], TermFn | None]:
        """Forward-chain modus ponens and ``Not`` elimination to a fixpoint."""
        known: dict[Formula, TermFn] = {}
        entries: list[CtxEntry] = []
        for f, fn in ctx:
            if f not in known:
                known[f] = fn
                entries.append((f, fn))
            if isinstance(f, Bot):
                return tuple(entries), fn

        changed = True
        while changed:
            changed = False
            for f, fn in list(entries):
                if isinstance(f, Imp) and f.a in known:
                    derived = _app_fn(fn, known[f.a])
                    if isinstance(f.b, Bot):
                        return tuple(entries), derived
                    if f.b not in known:
                        known[f.b] = derived
                        entries.append((f.b, derived))
                        changed = True
                elif isinstance(f, Not) and f.a in known:
                    return tuple(entries), _app_fn(fn, known[f.a])
        return tuple(entries), None

    def _prove(
        self,
        ctx: tuple[CtxEntry, ...],
        goal: Formula,
        n_vars: int,
        cur_depth: int,
        depth_left: int,
        use_classical: bool,
        em_vars: tuple[int, ...],
        split_vars: frozenset[int],
    ) -> Term | None:
        self._nodes += 1
        if self._nodes > self.max_nodes or depth_left < 0:
            return None

        ctx, bot_fn = self._saturate(ctx)
        if bot_fn is not None:
            return self._ex_falso(bot_fn(cur_depth), goal, n_vars, cur_depth)

        # 1. Axiom / direct match
        for f, fn in ctx:
            if f == goal:
                return fn(cur_depth)

        # 2. Top intro
        if isinstance(goal, Top):
            return _C_TRUE_INTRO

        # 3. Invertible right rules
        if isinstance(goal, Imp):
            new_ctx = ctx + ((goal.a, _bvar_fn(cur_depth)),)
            body = self._prove(
                new_ctx, goal.b, n_vars, cur_depth + 1, depth_left,
                use_classical, em_vars, split_vars,
            )
            if body is not None:
                return lam(formula_to_term(goal.a, n_vars, cur_depth), body)
            return None

        if isinstance(goal, Not):
            new_ctx = ctx + ((goal.a, _bvar_fn(cur_depth)),)
            body = self._prove(
                new_ctx, Bot(), n_vars, cur_depth + 1, depth_left,
                use_classical, em_vars, split_vars,
            )
            if body is not None:
                return lam(formula_to_term(goal.a, n_vars, cur_depth), body)
            return None

        if isinstance(goal, And):
            pa = self._prove(
                ctx, goal.a, n_vars, cur_depth, depth_left,
                use_classical, em_vars, split_vars,
            )
            if pa is None:
                return None
            pb = self._prove(
                ctx, goal.b, n_vars, cur_depth, depth_left,
                use_classical, em_vars, split_vars,
            )
            if pb is None:
                return None
            return apps(
                _C_AND_INTRO,
                formula_to_term(goal.a, n_vars, cur_depth),
                formula_to_term(goal.b, n_vars, cur_depth),
                pa,
                pb,
            )

        # 4. Invertible left rules: decompose And, then Or
        for i, (f, fn) in enumerate(ctx):
            if isinstance(f, And):
                rest = ctx[:i] + ctx[i + 1 :]
                new_ctx = rest + (
                    (f.a, _bvar_fn(cur_depth)),
                    (f.b, _bvar_fn(cur_depth + 1)),
                )
                body = self._prove(
                    new_ctx, goal, n_vars, cur_depth + 2, depth_left,
                    use_classical, em_vars, split_vars,
                )
                if body is not None:
                    a_tm = formula_to_term(f.a, n_vars, cur_depth)
                    b_tm = formula_to_term(f.b, n_vars, cur_depth)
                    motive = lam(
                        formula_to_term(f, n_vars, cur_depth),
                        formula_to_term(goal, n_vars, cur_depth + 1),
                    )
                    minor = lam(
                        a_tm,
                        lam(formula_to_term(f.b, n_vars, cur_depth + 1), body),
                    )
                    return apps(_C_AND_REC, a_tm, b_tm, motive, minor, fn(cur_depth))
                return None

        for i, (f, fn) in enumerate(ctx):
            if isinstance(f, Or):
                rest = ctx[:i] + ctx[i + 1 :]
                body_l = self._prove(
                    rest + ((f.a, _bvar_fn(cur_depth)),),
                    goal, n_vars, cur_depth + 1, depth_left,
                    use_classical, em_vars, split_vars,
                )
                if body_l is None:
                    return None
                body_r = self._prove(
                    rest + ((f.b, _bvar_fn(cur_depth)),),
                    goal, n_vars, cur_depth + 1, depth_left,
                    use_classical, em_vars, split_vars,
                )
                if body_r is None:
                    return None
                a_tm = formula_to_term(f.a, n_vars, cur_depth)
                b_tm = formula_to_term(f.b, n_vars, cur_depth)
                motive = lam(
                    formula_to_term(f, n_vars, cur_depth),
                    formula_to_term(goal, n_vars, cur_depth + 1),
                )
                return apps(
                    _C_OR_REC, a_tm, b_tm, motive,
                    lam(a_tm, body_l),
                    lam(b_tm, body_r),
                    fn(cur_depth),
                )

        # 5. Non-invertible right rule: Or intro
        if isinstance(goal, Or):
            pa = self._prove(
                ctx, goal.a, n_vars, cur_depth, depth_left - 1,
                use_classical, em_vars, split_vars,
            )
            if pa is not None:
                return apps(
                    _C_OR_INL,
                    formula_to_term(goal.a, n_vars, cur_depth),
                    formula_to_term(goal.b, n_vars, cur_depth),
                    pa,
                )
            pb = self._prove(
                ctx, goal.b, n_vars, cur_depth, depth_left - 1,
                use_classical, em_vars, split_vars,
            )
            if pb is not None:
                return apps(
                    _C_OR_INR,
                    formula_to_term(goal.a, n_vars, cur_depth),
                    formula_to_term(goal.b, n_vars, cur_depth),
                    pb,
                )

        # 6. Non-invertible left rules: Imp / Not elimination on complex antecedents
        if depth_left > 0:
            for i, (f, fn) in enumerate(ctx):
                if isinstance(f, (Imp, Not)):
                    ant = f.a
                    con = f.b if isinstance(f, Imp) else Bot()
                    rest = ctx[:i] + ctx[i + 1 :]
                    pa = self._prove(
                        rest, ant, n_vars, cur_depth, depth_left - 1,
                        use_classical=False, em_vars=em_vars, split_vars=split_vars,
                    )
                    if pa is not None:
                        derived_tm = app(fn(cur_depth), pa)
                        if isinstance(con, Bot):
                            return self._ex_falso(derived_tm, goal, n_vars, cur_depth)
                        # Bind derived term via a lambda application to avoid shifting issues
                        res = self._prove(
                            rest + ((con, _bvar_fn(cur_depth)),),
                            goal, n_vars, cur_depth + 1, depth_left - 1,
                            use_classical, em_vars, split_vars,
                        )
                        if res is not None:
                            return app(lam(formula_to_term(con, n_vars, cur_depth), res), derived_tm)

        # 7. Classical step: case-split on MG.Axiom.em v
        if use_classical and depth_left > 0:
            known_formulas = {f for f, _ in ctx}
            for v in em_vars:
                if v in split_vars:
                    continue
                pv = Var(v)
                npv = Not(pv)
                if pv in known_formulas or npv in known_formulas:
                    continue
                next_splits = split_vars | {v}
                body_l = self._prove(
                    ctx + ((pv, _bvar_fn(cur_depth)),),
                    goal, n_vars, cur_depth + 1, depth_left - 1,
                    use_classical, em_vars, next_splits,
                )
                if body_l is None:
                    continue
                body_r = self._prove(
                    ctx + ((npv, _bvar_fn(cur_depth)),),
                    goal, n_vars, cur_depth + 1, depth_left - 1,
                    use_classical, em_vars, next_splits,
                )
                if body_r is None:
                    continue
                p_tm = formula_to_term(pv, n_vars, cur_depth)
                np_tm = formula_to_term(npv, n_vars, cur_depth)
                motive = lam(
                    apps(_C_OR, p_tm, np_tm),
                    formula_to_term(goal, n_vars, cur_depth + 1),
                )
                return apps(
                    _C_OR_REC, p_tm, np_tm, motive,
                    lam(p_tm, body_l),
                    lam(np_tm, body_r),
                    app(_C_EM, p_tm),
                )

        return None


# ---------------------------------------------------------------------------
# Logic Search Engine
# ---------------------------------------------------------------------------


class LogicSearchEngine:
    """Orchestrates conjecture generation, truth-table refutation, proof search, and DB logging."""

    def __init__(
        self,
        generator: LogicConjectureGenerator | None = None,
        searcher: LogicProofSearcher | None = None,
    ) -> None:
        self.generator = generator or LogicConjectureGenerator()
        self.searcher = searcher or LogicProofSearcher()

    def run_search(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        seed: int = 42,
        classical: bool = False,
        max_conjectures: int = 60,
    ) -> dict[str, Any]:
        """Run propositional logic discovery against ``client`` and persist into ``db``."""
        conjectures = self.generator.generate(seed=seed, max_conjectures=max_conjectures)

        proved_theorems: list[dict[str, Any]] = []
        refuted_conjectures: list[dict[str, Any]] = []
        open_conjectures: list[dict[str, Any]] = []
        axiom_counts: dict[str, int] = {}
        constructive_count = 0
        classical_count = 0
        kernel_rejections = 0

        for step, conj in enumerate(conjectures, start=1):
            pretty = format_formula(conj.formula)
            cex = find_counterexample(conj.formula, conj.n_vars)
            if cex is not None:
                conj_id = db.record_conjecture(conj.type_ast, status="refuted", step=step)
                refuted_conjectures.append(
                    {
                        "conj_id": conj_id,
                        "name": conj.name,
                        "formula": pretty,
                        "counterexample": cex,
                    }
                )
                continue

            conj_id = db.record_conjecture(conj.type_ast, status="open", step=step)
            proof_term = self.searcher.search(conj.formula, conj.n_vars, use_classical=classical)
            if proof_term is None:
                open_conjectures.append(
                    {"conj_id": conj_id, "name": conj.name, "formula": pretty}
                )
                continue

            decl_name = f"MG.Search.logic_{step:03d}_{conj.name}"
            decl = prove_decl(decl_name, conj.type_ast, proof_term)
            resp = client.check_decl(decl, commit=True)
            if not resp.get("ok"):
                kernel_rejections += 1
                open_conjectures.append(
                    {
                        "conj_id": conj_id,
                        "name": conj.name,
                        "formula": pretty,
                        "kernel_error": resp.get("error", "unknown"),
                    }
                )
                continue

            used_axioms = sorted(set(resp.get("used_axioms", [])))
            decl_id = db.record_declaration(
                "theorem",
                decl_name,
                conj.type_ast,
                value_ast=proof_term,
                used_axioms=used_axioms,
                step_discovered=step,
                origin="search",
            )
            db.update_conjecture_status(conj_id, "proved", proved_by_decl_id=decl_id, step=step)

            if used_axioms:
                classical_count += 1
                for ax in used_axioms:
                    axiom_counts[ax] = axiom_counts.get(ax, 0) + 1
            else:
                constructive_count += 1

            proved_theorems.append(
                {
                    "decl_id": decl_id,
                    "conj_id": conj_id,
                    "name": decl_name,
                    "schema": conj.name,
                    "formula": pretty,
                    "used_axioms": used_axioms,
                }
            )

        return {
            "proved_theorems": proved_theorems,
            "refuted_conjectures": refuted_conjectures,
            "open_conjectures": open_conjectures,
            "used_axioms_summary": {
                "constructive": constructive_count,
                "classical": classical_count,
                "by_axiom": axiom_counts,
            },
            "stats": {
                "total_conjectures": len(conjectures),
                "proved": len(proved_theorems),
                "refuted": len(refuted_conjectures),
                "open": len(open_conjectures),
                "kernel_rejections": kernel_rejections,
                "classical_mode": classical,
                "seed": seed,
            },
        }
