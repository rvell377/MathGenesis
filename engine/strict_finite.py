"""Finite-domain baseline: uniform function tables, term grammar, exhaustive proof.

This is a deliberately bounded fragment, not an open-ended mathematics claim.
Python observations only propose conjectures; Lean validates each proof.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import product
import random

from engine.ast_types import (
    TYPE0, Term, apps, arrow, bvar, const, define_decl, forall_, inductive_decl,
    lam, prove_decl, shift_bvars,
)
from engine.structural_search import instantiate, terms

EQ = "MG.F1.Eq"
REFL = "MG.F1.Eq.refl"


@dataclass
class FiniteCarrier:
    name: str
    constructors: list[str]


@dataclass
class TableOperation:
    name: str
    arity: int
    table: tuple[int, ...]


def commit(client, db, decl, *, origin="search"):
    res = client.check_decl(decl, commit=True)
    if not res.get("ok"):
        raise RuntimeError(f"Kernel rejected {decl['name']}: {res.get('error')}")
    if res.get("used_axioms"):
        raise RuntimeError(f"Unexpected axioms in {decl['name']}")
    db.record_declaration(
        decl["op"], decl["name"], decl["type"],
        value_ast={"ctors": decl["ctors"]} if decl["op"] == "inductive" else decl["value"],
        used_axioms=[], origin=origin,
    )
    return res


def generate_carriers(client, db, max_cardinality=3):
    """Enumerate all nullary-constructor signatures of size 2..bound.

    Singleton/empty types are excluded explicitly to avoid degenerate results.
    """
    result = []
    for n in range(2, max_cardinality + 1):
        name = f"MG.Type.{n - 1:04d}"
        cs = [f"{name}.c{i}" for i in range(n)]
        commit(client, db, inductive_decl(name, TYPE0, [(c, const(name)) for c in cs]))
        result.append(FiniteCarrier(name, cs))
    return result


def table_value(carrier: FiniteCarrier, arity: int, table: tuple[int, ...]) -> Term:
    T = const(carrier.name)
    n = len(carrier.constructors)
    if arity < 1 or len(table) != n ** arity or any(v < 0 or v >= n for v in table):
        raise ValueError("Invalid total function table")

    def branch(depth, offset):
        if depth == arity:
            return const(carrier.constructors[table[offset]])
        minors = [branch(depth + 1, offset * n + i) for i in range(n)]
        return apps(const(carrier.name + ".rec", [1]), lam(T, T), *minors, bvar(arity - depth - 1))

    value = branch(0, 0)
    for _ in range(arity):
        value = lam(T, value)
    return value


def essential_arguments(table, n, arity):
    """Every argument must affect some output. No named-law filtering."""
    inputs = list(product(range(n), repeat=arity))
    for slot in range(arity):
        groups = {}
        for xs, y in zip(inputs, table):
            groups.setdefault(xs[:slot] + xs[slot + 1:], set()).add(y)
        if not any(len(v) > 1 for v in groups.values()):
            return False
    return True


def generate_operations(client, db, carrier, *, seed=0, max_arity=2,
                        max_operations=8, candidate_budget=128, start_id=1):
    n = len(carrier.constructors)
    rng = random.Random(seed)
    result = []
    attempted = 0
    for arity in range(1, max_arity + 1):
        cells = n ** arity
        space = n ** cells
        # Uniform sampling without replacement; a complete small space is shuffled.
        # randrange supports huge integers, so no allocation proportional to space.
        ranks = []
        seen = set()
        while len(ranks) < min(space, candidate_budget):
            rank = rng.randrange(space)
            if rank not in seen:
                ranks.append(rank)
                seen.add(rank)
        count = 0
        for rank in ranks:
            attempted += 1
            digits = []
            for _ in range(cells):
                digits.append(rank % n)
                rank //= n
            table = tuple(digits)
            if not essential_arguments(table, n, arity):
                continue
            # Remove the unary identity by its truth table, not a mathematical name.
            if arity == 1 and table == tuple(range(n)):
                continue
            name = f"MG.Op.{start_id + len(result):04d}"
            ty = const(carrier.name)
            for _ in range(arity):
                ty = arrow(const(carrier.name), ty)
            commit(client, db, define_decl(name, ty, table_value(carrier, arity, table)))
            result.append(TableOperation(name, arity, table))
            count += 1
            if count >= max_operations:
                break
    return result, attempted


def evaluate(t, values, carrier, operations):
    if t["tag"] == "bvar":
        return values[-1 - t["idx"]]
    if t["tag"] == "const" and t["name"] in carrier.constructors:
        return carrier.constructors.index(t["name"])
    args = []
    while t["tag"] == "app":
        args.append(t["arg"])
        t = t["fn"]
    op = operations[t["name"]]
    if len(args) != op.arity:
        raise ValueError("Non-saturated operation")
    index = 0
    for arg in reversed(args):
        index = index * len(carrier.constructors) + evaluate(arg, values, carrier, operations)
    return op.table[index]


def exhaustive_proof(goal: Term, carrier: FiniteCarrier) -> Term:
    """Compile complete finite case analysis, never infer a universal claim from samples."""
    T = const(carrier.name)
    if goal["tag"] == "forall":
        if goal["binderType"] != T:
            raise ValueError("Only quantification over this finite carrier is supported")
        motive = lam(T, goal["body"])
        minors = [exhaustive_proof(instantiate(goal["body"], const(c)), carrier)
                  for c in carrier.constructors]
        return lam(T, apps(const(carrier.name + ".rec", [0]),
                           shift_bvars(motive, 1), *(shift_bvars(m, 1) for m in minors), bvar(0)))
    # Lean must check that the other side reduces to this side.
    return apps(const(REFL, [1]), T, goal["fn"]["arg"])


def discover_equations(client, db, carrier, operations, *, max_variables=2,
                       max_term_size=5, max_terms=70, max_laws_per_operation=10, start_id=1):
    T = const(carrier.name)
    found = []
    tested_pairs = 0
    for op in operations:
        accepted = 0
        for nv in range(1, max_variables + 1):
            candidates = terms([bvar(i) for i in range(nv)], [(const(op.name), op.arity)],
                               max_size=max_term_size, max_terms=max_terms)
            buckets = {}
            assignments = list(product(range(len(carrier.constructors)), repeat=nv))
            for t in candidates:
                sig = tuple(evaluate(t, xs, carrier, {op.name: op}) for xs in assignments)
                if sig not in buckets:
                    buckets[sig] = t
                    continue
                lhs, rhs = t, buckets[sig]
                tested_pairs += 1
                goal = apps(const(EQ, [1]), T, lhs, rhs)
                for _ in range(nv):
                    goal = forall_(T, goal)
                name = f"MG.VT.{start_id + len(found):04d}"
                proof = exhaustive_proof(goal, carrier)
                commit(client, db, prove_decl(name, goal, proof))
                found.append({"name": name, "operation": op.name, "variables": nv,
                              "type": goal, "used_axioms": [], "method": "exhaustive_recursors"})
                accepted += 1
                if accepted >= max_laws_per_operation:
                    break
            if accepted >= max_laws_per_operation:
                break
    return found, tested_pairs
