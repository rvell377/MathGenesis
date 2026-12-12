"""Bounded syntax-directed search. No named mathematical laws or operation recipes.

The biases are explicit: simple typed application, Pi introduction/elimination,
beta reduction, bounded term size and bounded search. Failure means unknown.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import Iterator

from engine.ast_types import Term, app, apps, bvar, canonical_json, lam, shift_bvars


def key(t: Term) -> str:
    def clean(x):
        if isinstance(x, dict):
            return {k: clean(v) for k, v in x.items()
                    if not (k == "name" and x.get("tag") in ("forall", "lam", "let"))
                    and not (k == "binderInfo" and v == "default")}
        if isinstance(x, list):
            return [clean(v) for v in x]
        return x
    return canonical_json(clean(t))


def instantiate(body: Term, value: Term, depth: int = 0) -> Term:
    """Remove one binder, capture-avoiding; supports every Core AST node."""
    tag = body["tag"]
    if tag == "bvar":
        i = body["idx"]
        return shift_bvars(value, depth) if i == depth else bvar(i - (i > depth))
    out = dict(body)
    if tag == "app":
        out.update(fn=instantiate(body["fn"], value, depth), arg=instantiate(body["arg"], value, depth))
    elif tag in ("lam", "forall"):
        out.update(binderType=instantiate(body["binderType"], value, depth),
                   body=instantiate(body["body"], value, depth + 1))
    elif tag == "let":
        out.update(type=instantiate(body["type"], value, depth),
                   val=instantiate(body["val"], value, depth),
                   body=instantiate(body["body"], value, depth + 1))
    return out


def normalize(t: Term) -> Term:
    """Beta/zeta only. Kernel conversion remains the authority."""
    tag = t["tag"]
    if tag == "app":
        fn, arg = normalize(t["fn"]), normalize(t["arg"])
        if fn["tag"] == "lam":
            return normalize(instantiate(fn["body"], arg))
        return app(fn, arg)
    if tag == "let":
        return normalize(instantiate(t["body"], t["val"]))
    if tag in ("lam", "forall"):
        return {**t, "binderType": normalize(t["binderType"]), "body": normalize(t["body"])}
    return dict(t)


def compositions(total: int, count: int) -> Iterator[tuple[int, ...]]:
    if count == 0:
        if total == 0:
            yield ()
    elif count == 1:
        if total >= 1:
            yield (total,)
    else:
        for first in range(1, total - count + 2):
            for rest in compositions(total - first, count - 1):
                yield (first, *rest)


def terms(atoms: list[Term], operations: list[tuple[Term, int]], *,
          max_size: int = 5, max_terms: int = 150) -> list[Term]:
    """Enumerate one-sort terms by node cost (operation application costs one).

    Argument tuples are enumerated uniformly, including repeated arguments.
    No special priority for permutations, identities, or associativity shapes.
    """
    levels: dict[int, list[Term]] = {}
    seen: set[str] = set()
    result: list[Term] = []
    for size in range(1, max_size + 1):
        layer: list[Term] = []
        candidates = list(atoms) if size == 1 else []
        for op, arity in operations:
            if arity <= 0:
                continue
            for costs in compositions(size - 1, arity):
                for args in product(*(levels.get(c, []) for c in costs)):
                    candidates.append(apps(op, *args))
                    if len(candidates) >= max_terms * 4:
                        break
                if len(candidates) >= max_terms * 4:
                    break
        for t in candidates:
            sig = key(t)
            if sig not in seen:
                seen.add(sig)
                layer.append(t)
                result.append(t)
                if len(result) >= max_terms:
                    return result
        levels[size] = layer
    return result


@dataclass
class SearchBudget:
    rounds: int = 6
    max_facts: int = 400
    max_applications: int = 12000
    max_binders: int = 12


class PiProver:
    """Generic dependent function introduction and bounded forward application.

    Context entries are (term, type), both scoped at the current binder depth.
    No unification metavariables, axiom-name dispatch, or theorem templates.
    """
    def __init__(self, budget: SearchBudget | None = None):
        self.budget = budget or SearchBudget()
        self.applications = 0

    def prove(self, goal: Term, context: list[tuple[Term, Term]] | None = None) -> Term | None:
        self.applications = 0
        return self._prove(normalize(goal), context or [], 0)

    def _prove(self, goal: Term, context: list[tuple[Term, Term]], depth: int) -> Term | None:
        if depth > self.budget.max_binders:
            return None
        if goal["tag"] == "forall":
            shifted = [(shift_bvars(t, 1), shift_bvars(ty, 1)) for t, ty in context]
            shifted.append((bvar(0), shift_bvars(goal["binderType"], 1)))
            pf = self._prove(goal["body"], shifted, depth + 1)
            return None if pf is None else lam(goal["binderType"], pf)
        facts: list[tuple[Term, Term]] = []
        seen: set[tuple[str, str]] = set()
        goal_key = key(goal)
        for t, ty in context:
            ty = normalize(ty)
            if key(ty) == goal_key:
                return t
            sig = (key(t), key(ty))
            if sig not in seen:
                seen.add(sig)
                facts.append((t, ty))
        attempted: set[tuple[int, int]] = set()
        for _ in range(self.budget.rounds):
            added: list[tuple[Term, Term]] = []
            by_type: dict[str, list[tuple[int, Term]]] = {}
            for i, (t, ty) in enumerate(facts):
                by_type.setdefault(key(ty), []).append((i, t))
            for i, (f, ty) in enumerate(facts):
                if ty["tag"] != "forall":
                    continue
                for j, arg in by_type.get(key(ty["binderType"]), []):
                    if (i, j) in attempted:
                        continue
                    attempted.add((i, j))
                    self.applications += 1
                    if self.applications > self.budget.max_applications:
                        return None
                    val = app(f, arg)
                    result_ty = normalize(instantiate(ty["body"], arg))
                    if key(result_ty) == goal_key:
                        return val
                    sig = (key(val), key(result_ty))
                    if sig not in seen:
                        seen.add(sig)
                        added.append((val, result_ty))
                    if len(facts) + len(added) >= self.budget.max_facts:
                        break
                if len(facts) + len(added) >= self.budget.max_facts:
                    break
            if not added:
                break
            facts.extend(added)
            if len(facts) >= self.budget.max_facts:
                break
        return None
