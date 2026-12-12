"""Foundation-1 inductive type synthesis and generic recursor operation synthesis.

Synthesizes novel inductive types ``MG.Type.XXXX`` from scratch on ``Foundation-1``
and discovers non-trivial, observationally distinct unary (``T -> T``) and binary
(``T -> T -> T``) operations ``MG.Op.XXXX`` using each type's recursor ``T.rec.{1}``.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Callable, Sequence

from engine.ast_types import (
    TYPE0, Term, app, apps, arrow, bvar, const, define_decl, inductive_decl, lam,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB


@dataclass(frozen=True)
class InductiveSpec:
    """Metadata describing a kernel-verified inductive type."""

    name: str
    signature: tuple[int, ...]
    ctor_names: list[str]
    ctor_arities: list[int]
    rec_name: str
    is_finite: bool


@dataclass(frozen=True)
class DiscoveredOp:
    """Metadata describing a kernel-verified operation on an inductive type."""

    name: str
    type_name: str
    arity: int
    type_ast: Term
    value_ast: Term


def _default_signature_space(max_ctors: int = 4) -> list[tuple[int, ...]]:
    """Enumerate deduplicated constructor-arity signatures in {0, 1, 2} with >=1 base ctor."""
    sigs: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    for k in range(2, max_ctors + 1):
        for comb in itertools.combinations_with_replacement((0, 1, 2), k):
            if 0 in comb and comb not in seen:
                seen.add(comb)
                sigs.append(comb)

    def _key(s: tuple[int, ...]) -> tuple[int, int, int, tuple[int, ...]]:
        tier = 0 if (all(a == 0 for a in s) and len(s) <= 3) else (1 if s.count(0) == 1 else 2)
        return (tier, sum(s), len(s), s)

    sigs.sort(key=_key)
    return sigs


class InductiveTypeSynthesizer:
    """Synthesizes and commits novel inductive types ``MG.Type.XXXX``."""

    def __init__(self, start_id: int = 1) -> None:
        self._next_type_id = start_id

    def synthesize_types(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        signatures: Sequence[Sequence[int]] | None = None,
        max_types: int = 5,
        step_offset: int = 0,
    ) -> list[InductiveSpec]:
        """Synthesize, kernel-verify, and record up to ``max_types`` inductive types."""
        raw = (
            [tuple(sorted(int(a) for a in s)) for s in signatures]
            if signatures is not None
            else _default_signature_space()
        )
        dedup: list[tuple[int, ...]] = []
        seen: set[tuple[int, ...]] = set()
        for sig in raw:
            if sig and 0 in sig and all(a in (0, 1, 2) for a in sig) and sig not in seen:
                seen.add(sig)
                dedup.append(sig)

        specs: list[InductiveSpec] = []
        for sig in dedup[:max_types]:
            type_name = f"MG.Type.{self._next_type_id:04d}"
            self._next_type_id += 1
            t_const = const(type_name)
            ctor_arities = list(sig)
            ctor_names: list[str] = []
            ctors: list[tuple[str, Term]] = []
            for idx, arity in enumerate(ctor_arities):
                cname = f"{type_name}.c{idx}"
                ctor_names.append(cname)
                ctype = t_const
                for _ in range(arity):
                    ctype = arrow(t_const, ctype)
                ctors.append((cname, ctype))

            decl = inductive_decl(type_name, TYPE0, ctors, num_params=0)
            resp = client.check_decl(decl, commit=True)
            if not resp.get("ok"):
                raise RuntimeError(f"Kernel rejected {type_name} {sig}: {resp.get('error')}")
            used_axioms = list(resp.get("used_axioms") or [])
            if used_axioms:
                raise RuntimeError(f"Inductive type {type_name} used axioms: {used_axioms}")

            db.record_declaration(
                "inductive",
                type_name,
                TYPE0,
                value_ast={"ctors": decl["ctors"]},
                used_axioms=used_axioms,
                step_discovered=step_offset + len(specs),
                origin="search",
            )
            specs.append(
                InductiveSpec(
                    name=type_name,
                    signature=sig,
                    ctor_names=ctor_names,
                    ctor_arities=ctor_arities,
                    rec_name=f"{type_name}.rec",
                    is_finite=all(a == 0 for a in ctor_arities),
                )
            )
        return specs

    @staticmethod
    def generate_closed_terms(
        spec: InductiveSpec, max_depth: int = 2, max_terms: int = 6
    ) -> list[Term]:
        """Generate small closed terms of ``spec`` for observational testing."""
        if spec.is_finite:
            return [const(c) for c in spec.ctor_names]

        terms = [const(c) for c, a in zip(spec.ctor_names, spec.ctor_arities) if a == 0]
        u_ctors = [const(c) for c, a in zip(spec.ctor_names, spec.ctor_arities) if a == 1]
        b_ctors = [const(c) for c, a in zip(spec.ctor_names, spec.ctor_arities) if a == 2]

        frontier = list(terms)
        for _ in range(max_depth):
            if len(terms) >= max_terms or not frontier:
                break
            next_layer: list[Term] = []
            for u in u_ctors:
                for t in frontier:
                    if len(terms) + len(next_layer) < max_terms:
                        next_layer.append(app(u, t))
            for b in b_ctors:
                for t_new in frontier:
                    for t_old in terms:
                        if len(terms) + len(next_layer) < max_terms:
                            next_layer.append(apps(b, t_old, t_new))
                        if t_old is not t_new and len(terms) + len(next_layer) < max_terms:
                            next_layer.append(apps(b, t_new, t_old))
            terms.extend(next_layer)
            frontier = next_layer
        return terms[:max_terms]


class _ObservationalOracle:
    """Fingerprints closed terms up to kernel definitional equality (``is_def_eq``)."""

    def __init__(self, client: KernelClient, seed_terms: Sequence[Term]) -> None:
        self._client = client
        self._reps: list[Term] = list(seed_terms)

    def term_id(self, term: Term) -> int | None:
        for idx, rep in enumerate(self._reps):
            resp = self._client.is_def_eq(term, rep)
            if not resp.get("ok"):
                return None
            if resp.get("is_def_eq"):
                return idx
        self._reps.append(term)
        return len(self._reps) - 1

    def unary_sig(self, fn_val: Term, terms: Sequence[Term]) -> tuple[int, ...] | None:
        ids = [self.term_id(app(fn_val, t)) for t in terms]
        return None if any(i is None for i in ids) else tuple(ids)  # type: ignore[arg-type]

    def binary_sig(self, fn_val: Term, terms: Sequence[Term]) -> tuple[int, ...] | None:
        ids = [self.term_id(apps(fn_val, t1, t2)) for t1 in terms for t2 in terms]
        return None if any(i is None for i in ids) else tuple(ids)  # type: ignore[arg-type]


def _is_trivial_unary(sig: tuple[int, ...], n: int) -> bool:
    return len(set(sig)) <= 1 or sig == tuple(range(n))


def _is_trivial_binary(sig: tuple[int, ...], n: int) -> bool:
    if len(set(sig)) <= 1:
        return True
    rows = [sig[i * n : (i + 1) * n] for i in range(n)]
    if all(all(rows[i][j] == i for j in range(n)) for i in range(n)):
        return True
    if all(all(rows[i][j] == j for j in range(n)) for i in range(n)):
        return True
    return all(len(set(r)) == 1 for r in rows) or len(set(rows)) == 1


def _wrap_minor(t_const: Term, arity: int, body: Term) -> Term:
    if arity == 0:
        return body
    if arity == 1:
        return lam(t_const, lam(t_const, body, name="ih"), name="x")
    if arity == 2:
        return lam(
            t_const,
            lam(t_const, lam(t_const, lam(t_const, body, name="ihr"), name="ihl"), name="r"),
            name="l",
        )
    raise ValueError(f"Unsupported constructor arity: {arity}")


def _build_rec(spec: InductiveSpec, minors: Sequence[Term], arity: int) -> Term:
    t_const = const(spec.name)
    motive = lam(t_const, t_const, name="_")
    if arity == 1:
        return lam(t_const, apps(const(spec.rec_name, [1]), motive, *minors, bvar(0)), name="a")
    rec_app = apps(const(spec.rec_name, [1]), motive, *minors, bvar(1))
    return lam(t_const, lam(t_const, rec_app, name="b"), name="a")


_MinorFn = Callable[[int, Term], Term]


def _make_rec_op(
    spec: InductiveSpec, arity: int, base_fn: _MinorFn, u_fn: _MinorFn, b_fn: _MinorFn
) -> Term:
    t_const = const(spec.name)
    minors: list[Term] = []
    for idx, (cname, a) in enumerate(zip(spec.ctor_names, spec.ctor_arities)):
        ct = const(cname)
        body = base_fn(idx, ct) if a == 0 else (u_fn(idx, ct) if a == 1 else b_fn(idx, ct))
        minors.append(_wrap_minor(t_const, a, body))
    return _build_rec(spec, minors, arity)


class GenericRecursorOpSynthesizer:
    """Synthesizes unary and binary operations on any ``InductiveSpec`` via ``T.rec.{1}``."""

    def __init__(self, start_id: int = 1) -> None:
        self._next_op_id = start_id

    def synthesize_ops_for_type(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: InductiveSpec,
        *,
        max_unary: int = 4,
        max_binary: int = 5,
        step_offset: int = 0,
    ) -> list[DiscoveredOp]:
        """Discover, verify, and commit observationally distinct unary & binary ops."""
        t_const = const(spec.name)
        unary_type = arrow(t_const, t_const)
        binary_type = arrow(t_const, arrow(t_const, t_const))

        test_terms = InductiveTypeSynthesizer.generate_closed_terms(spec)
        bin_terms = test_terms if spec.is_finite else test_terms[:3]
        oracle = _ObservationalOracle(client, test_terms)

        discovered: list[DiscoveredOp] = []
        unary_ops: list[DiscoveredOp] = []
        binary_ops: list[DiscoveredOp] = []
        seen_u: set[tuple[int, ...]] = set()
        seen_b: set[tuple[int, ...]] = set()

        def _try_commit(arity: int, op_type: Term, op_val: Term) -> DiscoveredOp | None:
            if arity == 1:
                sig = oracle.unary_sig(op_val, test_terms)
                if sig is None or _is_trivial_unary(sig, len(test_terms)) or sig in seen_u:
                    return None
            else:
                sig = oracle.binary_sig(op_val, bin_terms)
                if sig is None or _is_trivial_binary(sig, len(bin_terms)) or sig in seen_b:
                    return None

            op_name = f"MG.Op.{self._next_op_id:04d}"
            resp = client.check_decl(define_decl(op_name, op_type, op_val), commit=True)
            if not resp.get("ok"):
                return None
            used_axioms = list(resp.get("used_axioms") or [])
            if used_axioms:
                raise RuntimeError(f"Operation {op_name} used axioms: {used_axioms}")

            self._next_op_id += 1
            (seen_u if arity == 1 else seen_b).add(sig)
            deps = [(spec.name, "type_uses")] + [
                (c, "proof_uses")
                for c in (resp.get("used_constants") or [])
                if isinstance(c, str) and c.startswith("MG.Op.")
            ]
            db.record_declaration(
                "def",
                op_name,
                op_type,
                value_ast=op_val,
                used_axioms=used_axioms,
                step_discovered=step_offset + len(discovered),
                origin="search",
                dependencies=deps,
            )
            op = DiscoveredOp(op_name, spec.name, arity, op_type, op_val)
            discovered.append(op)
            return op

        for cand in self._unary_candidates(spec):
            if len(unary_ops) >= max_unary:
                break
            op = _try_commit(1, unary_type, cand)
            if op is not None:
                unary_ops.append(op)

        for cand in self._binary_candidates_pass1(spec, unary_ops):
            if len(binary_ops) >= max_binary:
                break
            op = _try_commit(2, binary_type, cand)
            if op is not None:
                binary_ops.append(op)
                if not spec.is_finite and len(binary_ops) < max_binary:
                    for ic in self._binary_iterated_candidates(spec, op):
                        if len(binary_ops) >= max_binary:
                            break
                        op2 = _try_commit(2, binary_type, ic)
                        if op2 is not None:
                            binary_ops.append(op2)

        if not spec.is_finite and len(binary_ops) < max_binary:
            for base_op in list(binary_ops):
                for ic in self._binary_iterated_candidates(spec, base_op):
                    if len(binary_ops) >= max_binary:
                        break
                    op2 = _try_commit(2, binary_type, ic)
                    if op2 is not None:
                        binary_ops.append(op2)

        return discovered

    @staticmethod
    def _unary_candidates(spec: InductiveSpec) -> list[Term]:
        c_terms = [const(c) for c in spec.ctor_names]
        arities = spec.ctor_arities
        n = len(c_terms)

        if spec.is_finite:
            perms: list[tuple[int, ...]] = [tuple((i + 1) % n for i in range(n))]
            if n >= 3:
                perms.append(tuple(0 if i == 0 else n - i for i in range(n)))
            perms.extend(p for p in itertools.permutations(range(n)) if p not in perms)
            return [_build_rec(spec, [c_terms[i] for i in p], 1) for p in perms]

        base_idxs = [i for i, a in enumerate(arities) if a == 0]
        u_idxs = [i for i, a in enumerate(arities) if a == 1]
        b_idxs = [i for i, a in enumerate(arities) if a == 2]
        b0 = c_terms[base_idxs[0]]
        id_base: _MinorFn = lambda _i, ct: ct
        id_u: _MinorFn = lambda _i, ct: app(ct, bvar(0))
        id_b: _MinorFn = lambda _i, ct: apps(ct, bvar(1), bvar(0))

        cands: list[Term] = []
        if b_idxs:  # mirror involution on 2-ary constructors
            cands.append(_make_rec_op(spec, 1, id_base, id_u, lambda _i, ct: apps(ct, bvar(0), bvar(1))))
        if len(u_idxs) >= 2:  # branch-swap involution
            smap = {u_idxs[k]: c_terms[u_idxs[(k + 1) % len(u_idxs)]] for k in range(len(u_idxs))}
            cands.append(_make_rec_op(spec, 1, id_base, lambda i, _ct: app(smap[i], bvar(0)), id_b))
        if u_idxs:  # pred & double
            cands.append(_make_rec_op(spec, 1, id_base, lambda _i, _ct: bvar(1), id_b))
            cands.append(_make_rec_op(spec, 1, id_base, lambda _i, ct: app(ct, app(ct, bvar(0))), id_b))
        if b_idxs:  # symmetrize left/right
            cands.append(_make_rec_op(spec, 1, id_base, id_u, lambda _i, ct: apps(ct, bvar(1), bvar(1))))
            cands.append(_make_rec_op(spec, 1, id_base, id_u, lambda _i, ct: apps(ct, bvar(0), bvar(0))))
        for ui in u_idxs:  # base shift
            cands.append(_make_rec_op(spec, 1, lambda _i, _ct, u=c_terms[ui]: app(u, b0), id_u, id_b))
            cands.append(
                _make_rec_op(
                    spec, 1, lambda _i, _ct, u=c_terms[ui]: app(u, b0),
                    lambda _i, ct: app(ct, app(ct, bvar(0))), id_b,
                )
            )
        for bi in b_idxs:
            cands.append(_make_rec_op(spec, 1, lambda _i, _ct, b=c_terms[bi]: apps(b, b0, b0), id_u, id_b))
        if len(u_idxs) >= 2:
            for d in u_idxs:
                cands.append(
                    _make_rec_op(spec, 1, id_base, lambda i, ct, drop=d: bvar(0) if i == drop else app(ct, bvar(0)), id_b)
                )
        return cands

    @staticmethod
    def _binary_candidates_pass1(
        spec: InductiveSpec, unary_ops: Sequence[DiscoveredOp]
    ) -> list[Term]:
        c_terms = [const(c) for c in spec.ctor_names]
        arities = spec.ctor_arities
        n = len(c_terms)
        cands: list[Term] = []

        if spec.is_finite:
            for u in unary_ops:  # cyclic Z_n addition: m_i = u^i(b)
                u_c, minors, cur = const(u.name), [], bvar(0)
                for _ in range(n):
                    minors.append(cur)
                    cur = app(u_c, cur)
                cands.append(_build_rec(spec, minors, 2))
            for k in range(n):  # absorbing / AND-OR-like
                cands.append(_build_rec(spec, [c_terms[k] if i == k else bvar(0) for i in range(n)], 2))
            for u in unary_ops[:2]:  # twisted absorbing
                u_c = const(u.name)
                for k in range(n):
                    cands.append(_build_rec(spec, [c_terms[k] if i == k else app(u_c, bvar(0)) for i in range(n)], 2))
            return cands

        u_idxs = [i for i, a in enumerate(arities) if a == 1]
        b_idxs = [i for i, a in enumerate(arities) if a == 2]
        base_b: _MinorFn = lambda _i, _ct: bvar(0)
        id_u: _MinorFn = lambda _i, ct: app(ct, bvar(0))
        id_b: _MinorFn = lambda _i, ct: apps(ct, bvar(1), bvar(0))

        # Structural graft / addition
        cands.append(_make_rec_op(spec, 2, base_b, id_u, id_b))
        if b_idxs:
            cands.append(_make_rec_op(spec, 2, base_b, id_u, lambda _i, ct: apps(ct, bvar(0), bvar(1))))
            cands.append(_make_rec_op(spec, 2, base_b, id_u, lambda _i, ct: apps(ct, bvar(1), bvar(4))))
            cands.append(_make_rec_op(spec, 2, base_b, id_u, lambda _i, ct: apps(ct, bvar(4), bvar(0))))
        if len(u_idxs) >= 2:
            smap = {u_idxs[k]: c_terms[u_idxs[(k + 1) % len(u_idxs)]] for k in range(len(u_idxs))}
            cands.append(_make_rec_op(spec, 2, base_b, lambda i, _ct: app(smap[i], bvar(0)), id_b))
        if u_idxs:
            for u in unary_ops:
                cands.append(_make_rec_op(spec, 2, base_b, lambda _i, _ct, f=const(u.name): app(f, bvar(0)), id_b))
        return cands

    @staticmethod
    def _binary_iterated_candidates(spec: InductiveSpec, base_op: DiscoveredOp) -> list[Term]:
        c_terms = [const(c) for c in spec.ctor_names]
        arities = spec.ctor_arities
        b0 = c_terms[next(i for i, a in enumerate(arities) if a == 0)]
        u_idxs = [i for i, a in enumerate(arities) if a == 1]
        op_c = const(base_op.name)

        base_vals = [b0] + ([app(c_terms[u_idxs[0]], b0)] if u_idxs else [])
        return [
            _make_rec_op(
                spec,
                2,
                lambda _i, _ct, bv=bv: bv,
                lambda _i, _ct: apps(op_c, bvar(2), bvar(0)),
                lambda _i, _ct: apps(op_c, bvar(1), bvar(0)),
            )
            for bv in base_vals
        ]
