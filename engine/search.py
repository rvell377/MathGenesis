"""Phase 2 non-learning mathematical search engine for Project MathGenesis.

Programmatically discovers definitions, equational conjectures, and pure Core Term
AST proofs from Foundation-2 (``MG.F2.Nat`` and ``MG.F1.Eq``) without any
hardcoded mathematical theorem names or proofs.
"""

from __future__ import annotations

import json
import random
import time
from collections import deque
from dataclasses import dataclass
from itertools import product
from typing import Any, Callable, Mapping, Sequence

from engine.ast_types import (
    PROP,
    Term,
    app,
    apps,
    arrow,
    ast_hash,
    ast_size,
    bvar,
    canonical_json,
    const,
    define_decl,
    forall_,
    lam,
    prove_decl,
    shift_bvars,
    sort,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB

# ---------------------------------------------------------------------------
# Foundation-2 constant names
# ---------------------------------------------------------------------------

NAT_NAME = "MG.F2.Nat"
ZERO_NAME = "MG.F2.Nat.zero"
SUCC_NAME = "MG.F2.Nat.succ"
NAT_REC_NAME = "MG.F2.Nat.rec"
EQ_NAME = "MG.F1.Eq"
EQ_REFL_NAME = "MG.F1.Eq.refl"
EQ_REC_NAME = "MG.F1.Eq.rec"

EQ_SYMM_NAME = "MG.H.eq_symm"
EQ_TRANS_NAME = "MG.H.eq_trans"
CONGR_ARG_NAME = "MG.H.congr_arg"
CONGR_ARG2_NAME = "MG.H.congr_arg2"

NAT = const(NAT_NAME)
ZERO = const(ZERO_NAME)
SUCC = const(SUCC_NAME)
NAT_UNARY_TYPE = arrow(NAT, NAT)
NAT_BINARY_TYPE = arrow(NAT, arrow(NAT, NAT))


# ---------------------------------------------------------------------------
# Pure AST helpers
# ---------------------------------------------------------------------------


def nat_numeral(n: int) -> Term:
    """Build the Foundation-2 numeral ``succ^n zero``."""
    cur = ZERO
    for _ in range(n):
        cur = app(SUCC, cur)
    return cur


def eq_nat(lhs: Term, rhs: Term) -> Term:
    """Build ``MG.F1.Eq.{1} MG.F2.Nat lhs rhs``."""
    return apps(const(EQ_NAME, [1]), NAT, lhs, rhs)


def eq_refl_nat(t: Term) -> Term:
    """Build ``MG.F1.Eq.refl.{1} MG.F2.Nat t``."""
    return apps(const(EQ_REFL_NAME, [1]), NAT, t)


def forall_nats(num_vars: int, body: Term, names: Sequence[str] | None = None) -> Term:
    """Wrap ``body`` in ``num_vars`` nested ``∀ (_ : Nat), ...`` binders."""
    cur = body
    default_names = ["x", "y", "z", "w", "u", "v"]
    for i in range(num_vars - 1, -1, -1):
        nm = names[i] if names is not None and i < len(names) else default_names[i % len(default_names)]
        cur = forall_(NAT, cur, name=nm)
    return cur


def lam_nats(num_vars: int, body: Term, names: Sequence[str] | None = None) -> Term:
    """Wrap ``body`` in ``num_vars`` nested ``fun (_ : Nat) => ...`` binders."""
    cur = body
    default_names = ["x", "y", "z", "w", "u", "v"]
    for i in range(num_vars - 1, -1, -1):
        nm = names[i] if names is not None and i < len(names) else default_names[i % len(default_names)]
        cur = lam(NAT, cur, name=nm)
    return cur


def subst_bvar(term: Term, target_idx: int, replacement: Term) -> Term:
    """Substitute free ``bvar(target_idx)`` with ``replacement`` (same binder depth)."""
    tag = term["tag"]
    if tag == "bvar":
        if term["idx"] == target_idx:
            return replacement
        return dict(term)
    if tag in ("sort", "const"):
        return dict(term)
    if tag == "app":
        return {
            "tag": "app",
            "fn": subst_bvar(term["fn"], target_idx, replacement),
            "arg": subst_bvar(term["arg"], target_idx, replacement),
        }
    if tag in ("lam", "forall"):
        out = dict(term)
        out["binderType"] = subst_bvar(term["binderType"], target_idx, replacement)
        out["body"] = subst_bvar(term["body"], target_idx + 1, shift_bvars(replacement, 1, 0))
        return out
    if tag == "let":
        out = dict(term)
        out["type"] = subst_bvar(term["type"], target_idx, replacement)
        out["val"] = subst_bvar(term["val"], target_idx, replacement)
        out["body"] = subst_bvar(term["body"], target_idx + 1, shift_bvars(replacement, 1, 0))
        return out
    raise ValueError(f"Unknown AST tag in subst_bvar: {tag!r}")


def subst_bvars(term: Term, mapping: Mapping[int, Term]) -> Term:
    """Simultaneously substitute free ``bvar(k)`` for ``k in mapping``."""
    if not mapping:
        return term
    tag = term["tag"]
    if tag == "bvar":
        idx = term["idx"]
        if idx in mapping:
            return mapping[idx]
        return dict(term)
    if tag in ("sort", "const"):
        return dict(term)
    if tag == "app":
        return {
            "tag": "app",
            "fn": subst_bvars(term["fn"], mapping),
            "arg": subst_bvars(term["arg"], mapping),
        }
    if tag in ("lam", "forall"):
        shifted = {k + 1: shift_bvars(v, 1, 0) for k, v in mapping.items()}
        out = dict(term)
        out["binderType"] = subst_bvars(term["binderType"], mapping)
        out["body"] = subst_bvars(term["body"], shifted)
        return out
    if tag == "let":
        shifted = {k + 1: shift_bvars(v, 1, 0) for k, v in mapping.items()}
        out = dict(term)
        out["type"] = subst_bvars(term["type"], mapping)
        out["val"] = subst_bvars(term["val"], mapping)
        out["body"] = subst_bvars(term["body"], shifted)
        return out
    raise ValueError(f"Unknown AST tag in subst_bvars: {tag!r}")


def extract_consts(term: Term) -> set[str]:
    """Collect all constant names referenced in a Term AST."""
    found: set[str] = set()

    def _walk(node: Term) -> None:
        tag = node["tag"]
        if tag == "const":
            found.add(node["name"])
        elif tag == "app":
            _walk(node["fn"])
            _walk(node["arg"])
        elif tag in ("lam", "forall"):
            _walk(node["binderType"])
            _walk(node["body"])
        elif tag == "let":
            _walk(node["type"])
            _walk(node["val"])
            _walk(node["body"])

    _walk(term)
    return found


def extract_free_bvars(term: Term, cutoff: int = 0) -> set[int]:
    """Collect all free de Bruijn indices (shifted down by ``cutoff``)."""
    found: set[int] = set()

    def _walk(node: Term, depth: int) -> None:
        tag = node["tag"]
        if tag == "bvar":
            idx = node["idx"]
            if idx >= depth:
                found.add(idx - depth)
        elif tag == "app":
            _walk(node["fn"], depth)
            _walk(node["arg"], depth)
        elif tag in ("lam", "forall"):
            _walk(node["binderType"], depth)
            _walk(node["body"], depth + 1)
        elif tag == "let":
            _walk(node["type"], depth)
            _walk(node["val"], depth)
            _walk(node["body"], depth + 1)

    _walk(term, cutoff)
    return found


def parse_nat_equality(type_ast: Term) -> tuple[int, Term, Term] | None:
    """Parse ``∀ (x0 : Nat) ... (x_{k-1} : Nat), Eq Nat lhs rhs`` -> ``(k, lhs, rhs)``."""
    num_vars = 0
    cur = type_ast
    while cur.get("tag") == "forall":
        bt = cur["binderType"]
        if bt.get("tag") != "const" or bt.get("name") != NAT_NAME:
            return None
        num_vars += 1
        cur = cur["body"]

    # Expect apps(const(EQ_NAME, [1]), NAT, lhs, rhs)
    if cur.get("tag") != "app":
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
        and head.get("name") == EQ_NAME
        and ty_arg.get("tag") == "const"
        and ty_arg.get("name") == NAT_NAME
    ):
        return num_vars, lhs, rhs
    return None


def _term_key(term: Term) -> str:
    """Fast canonical key for alpha-free Nat term comparison."""
    return canonical_json(term)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DiscoveredDef:
    """Metadata for a discovered unary or binary ``Nat`` definition."""

    name: str
    arity: int  # 1 or 2
    type_ast: Term
    value_ast: Term
    decl_id: int
    rec_arg: int  # 0 for unary or rec-on-first-arg; 1 for rec-on-second-arg
    base_ast: Term
    step_ast: Term


@dataclass(frozen=True)
class EquationalLemma:
    """A proved equational theorem usable for rewriting."""

    name: str
    num_vars: int
    lhs: Term
    rhs: Term
    type_ast: Term
    decl_id: int


# ---------------------------------------------------------------------------
# DefinitionSynthesizer
# ---------------------------------------------------------------------------


class DefinitionSynthesizer:
    """Synthesizes unary and binary ``Nat`` definitions via ``MG.F2.Nat.rec``.

    Prunes functionally identical candidates using observational equivalence
    via ``KernelClient.is_def_eq`` on small test inputs ``(0, 1, 2)``.
    """

    def __init__(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        rng: random.Random | None = None,
        step_counter: list[int] | None = None,
    ) -> None:
        self.client = client
        self.db = db
        self.rng = rng if rng is not None else random.Random(42)
        self._step = step_counter if step_counter is not None else [0]
        self._test_nums: list[Term] = [nat_numeral(i) for i in (0, 1, 2)]
        # Reordered binary test inputs so inequivalent ops diverge on the first 1-2 checks
        self._bin_test_pairs: list[tuple[Term, Term]] = [
            (self._test_nums[1], self._test_nums[2]),
            (self._test_nums[2], self._test_nums[1]),
            (self._test_nums[2], self._test_nums[2]),
            (self._test_nums[1], self._test_nums[1]),
            (self._test_nums[0], self._test_nums[1]),
            (self._test_nums[1], self._test_nums[0]),
            (self._test_nums[0], self._test_nums[2]),
            (self._test_nums[2], self._test_nums[0]),
            (self._test_nums[0], self._test_nums[0]),
        ]
        # Baseline trivial functions to avoid wasting definition slots on projections/constants
        self._unary_baselines: list[Term] = [
            lam(NAT, ZERO, name="x"),
            lam(NAT, nat_numeral(1), name="x"),
            lam(NAT, bvar(0), name="x"),
            lam(NAT, app(SUCC, bvar(0)), name="x"),
        ]
        self._binary_baselines: list[Term] = [
            lam(NAT, lam(NAT, ZERO, name="y"), name="x"),
            lam(NAT, lam(NAT, nat_numeral(1), name="y"), name="x"),
            lam(NAT, lam(NAT, bvar(1), name="y"), name="x"),
            lam(NAT, lam(NAT, bvar(0), name="y"), name="x"),
            lam(NAT, lam(NAT, app(SUCC, bvar(1)), name="y"), name="x"),
            lam(NAT, lam(NAT, app(SUCC, bvar(0)), name="y"), name="x"),
        ]
        self._def_idx = 0

    def _next_step(self) -> int:
        self._step[0] += 1
        return self._step[0]

    def _next_def_name(self) -> str:
        self._def_idx += 1
        return f"MG.D.{self._def_idx:04d}"

    def _is_def_eq(self, lhs: Term, rhs: Term) -> bool:
        res = self.client.is_def_eq(lhs, rhs)
        return bool(res.get("ok")) and bool(res.get("is_def_eq"))

    def _is_obs_equiv_unary(self, cand_val: Term, existing_vals: Sequence[Term]) -> bool:
        for existing in existing_vals:
            all_eq = True
            for x in (self._test_nums[2], self._test_nums[1], self._test_nums[0]):
                if not self._is_def_eq(app(cand_val, x), app(existing, x)):
                    all_eq = False
                    break
            if all_eq:
                return True
        return False

    def _is_obs_equiv_binary(self, cand_val: Term, existing_vals: Sequence[Term]) -> bool:
        for existing in existing_vals:
            all_eq = True
            for x, y in self._bin_test_pairs:
                if not self._is_def_eq(apps(cand_val, x, y), apps(existing, x, y)):
                    all_eq = False
                    break
            if all_eq:
                return True
        return False

    @staticmethod
    def _build_unary_rec(base_ast: Term, step_ast: Term) -> Term:
        """``fun (x : Nat) => Nat.rec.{1} (fun _ => Nat) base (fun n ih => step) x``."""
        motive = lam(NAT, NAT, name="_")
        step_fn = lam(NAT, lam(NAT, step_ast, name="ih"), name="n")
        return lam(
            NAT,
            apps(const(NAT_REC_NAME, [1]), motive, base_ast, step_fn, bvar(0)),
            name="x",
        )

    @staticmethod
    def _build_binary_rec_second(base_ast: Term, step_ast: Term) -> Term:
        """``fun (x y : Nat) => Nat.rec.{1} (fun _ => Nat) base (fun n ih => step) y``."""
        motive = lam(NAT, NAT, name="_")
        step_fn = lam(NAT, lam(NAT, step_ast, name="ih"), name="n")
        return lam(
            NAT,
            lam(
                NAT,
                apps(const(NAT_REC_NAME, [1]), motive, base_ast, step_fn, bvar(0)),
                name="y",
            ),
            name="x",
        )

    def _try_commit(
        self,
        arity: int,
        rec_arg: int,
        base_ast: Term,
        step_ast: Term,
        val_ast: Term,
        existing_vals: list[Term],
    ) -> DiscoveredDef | None:
        if arity == 1:
            if self._is_obs_equiv_unary(val_ast, existing_vals):
                return None
            type_ast = NAT_UNARY_TYPE
        else:
            if self._is_obs_equiv_binary(val_ast, existing_vals):
                return None
            type_ast = NAT_BINARY_TYPE

        name = self._next_def_name()
        decl = define_decl(name, type_ast, val_ast)
        res = self.client.check_decl(decl, commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            return None

        step_num = self._next_step()
        deps: list[tuple[str, str]] = []
        for c in sorted(extract_consts(type_ast)):
            deps.append((c, "type_uses"))
        for c in sorted(extract_consts(val_ast)):
            deps.append((c, "proof_uses"))

        decl_id = self.db.record_declaration(
            "define",
            name,
            type_ast,
            value_ast=val_ast,
            used_axioms=res.get("used_axioms", []),
            step_discovered=step_num,
            origin="search",
            dependencies=deps,
        )
        # Use the committed constant for faster subsequent observational checks
        existing_vals.append(const(name))
        return DiscoveredDef(
            name=name,
            arity=arity,
            type_ast=type_ast,
            value_ast=val_ast,
            decl_id=decl_id,
            rec_arg=rec_arg,
            base_ast=base_ast,
            step_ast=step_ast,
        )

    def synthesize(self, max_defs: int = 8) -> list[DiscoveredDef]:
        """Synthesize up to ``max_defs`` observationally distinct ``Nat`` operations."""
        discovered: list[DiscoveredDef] = []
        unary_seen: list[Term] = list(self._unary_baselines)
        binary_seen: list[Term] = list(self._binary_baselines)

        # Round 1: Primitive structural recursion schemas (using zero & succ only)
        # Unary candidates (depth [x]: x=bvar(0); step depth [x, n, ih]: ih=bvar(0), n=bvar(1), x=bvar(2))
        r1_unary: list[tuple[Term, Term]] = [
            (ZERO, bvar(1)),  # pred: 0 -> 0, succ n -> n
            (ZERO, app(SUCC, app(SUCC, bvar(0)))),  # double: 0 -> 0, succ n -> succ (succ ih)
        ]
        # Binary candidates (depth [x, y]: y=bvar(0), x=bvar(1); step depth [x, y, n, ih]: ih=0, n=1, y=2, x=3)
        r1_binary: list[tuple[Term, Term]] = [
            (bvar(1), app(SUCC, bvar(0))),  # add-like: base=x, step=succ ih
            (app(SUCC, bvar(1)), app(SUCC, bvar(0))),  # x + y + 1
            (bvar(1), app(SUCC, app(SUCC, bvar(0)))),  # x + 2*y
        ]

        # Deterministic ordering controlled by rng within each tier, keeping core schemas early
        # Try binary primitive first so add is always discovered even with tiny max_defs
        for base_ast, step_ast in r1_binary:
            if len(discovered) >= max_defs:
                return discovered
            val_ast = self._build_binary_rec_second(base_ast, step_ast)
            d = self._try_commit(2, 1, base_ast, step_ast, val_ast, binary_seen)
            if d is not None:
                discovered.append(d)

        for base_ast, step_ast in r1_unary:
            if len(discovered) >= max_defs:
                return discovered
            val_ast = self._build_unary_rec(base_ast, step_ast)
            d = self._try_commit(1, 0, base_ast, step_ast, val_ast, unary_seen)
            if d is not None:
                discovered.append(d)

        # Round 2 & 3: Compositional structural recursion schemas using already-discovered ops
        # Iteratively expand up to 2 compositional rounds (discovers mul from add, pow from mul, sub from pred, etc.)
        processed_ops: set[str] = set()
        for _round in range(2):
            if len(discovered) >= max_defs:
                break
            new_ops = [d for d in discovered if d.name not in processed_ops]
            if not new_ops:
                break
            for d in new_ops:
                processed_ops.add(d.name)

            # Build candidate (arity, base_ast, step_ast) using newly discovered ops
            # Priority tier 1: clean binary recursion schemas (base in {0, 1, x}, step = op ih x / op x ih / u ih)
            tier1_bin: list[tuple[Term, Term]] = []
            tier2_bin: list[tuple[Term, Term]] = []
            one = nat_numeral(1)

            for d in new_ops:
                op_c = const(d.name)
                if d.arity == 2:
                    # step = op ih x  (with base=0 gives mul from add, with base=1 gives pow from mul)
                    tier1_bin.append((ZERO, apps(op_c, bvar(0), bvar(3))))
                    tier1_bin.append((one, apps(op_c, bvar(0), bvar(3))))
                    tier2_bin.append((bvar(1), apps(op_c, bvar(0), bvar(3))))
                    # step = op x ih
                    tier2_bin.append((ZERO, apps(op_c, bvar(3), bvar(0))))
                    tier2_bin.append((one, apps(op_c, bvar(3), bvar(0))))
                    # step = op ih n
                    tier2_bin.append((ZERO, apps(op_c, bvar(0), bvar(1))))
                elif d.arity == 1:
                    # step = u ih  (with u=pred and base=x gives truncated subtraction)
                    tier1_bin.append((bvar(1), app(op_c, bvar(0))))
                    tier2_bin.append((ZERO, app(op_c, bvar(0))))

            # Shuffle within tier2 deterministically for exploration diversity; keep tier1 ordered
            self.rng.shuffle(tier2_bin)

            for base_ast, step_ast in tier1_bin + tier2_bin:
                if len(discovered) >= max_defs:
                    break
                val_ast = self._build_binary_rec_second(base_ast, step_ast)
                d_new = self._try_commit(2, 1, base_ast, step_ast, val_ast, binary_seen)
                if d_new is not None:
                    discovered.append(d_new)

        return discovered

    def synthesize_incremental(
        self,
        existing_defs: Sequence[DiscoveredDef],
        *,
        max_new_defs: int = 4,
        max_total_defs: int = 12,
    ) -> list[DiscoveredDef]:
        """Synthesize up to ``max_new_defs`` novel ``Nat`` operations beyond ``existing_defs``."""
        allowed_new = max(0, min(max_new_defs, max_total_defs - len(existing_defs)))
        if allowed_new == 0:
            return []

        newly_discovered: list[DiscoveredDef] = []
        all_defs: list[DiscoveredDef] = list(existing_defs)
        unary_seen: list[Term] = list(self._unary_baselines) + [
            const(d.name) for d in existing_defs if d.arity == 1
        ]
        binary_seen: list[Term] = list(self._binary_baselines) + [
            const(d.name) for d in existing_defs if d.arity == 2
        ]
        existing_hashes: set[str] = {ast_hash(d.value_ast) for d in existing_defs}

        r1_unary: list[tuple[Term, Term]] = [
            (ZERO, bvar(1)),
            (ZERO, app(SUCC, app(SUCC, bvar(0)))),
        ]
        r1_binary: list[tuple[Term, Term]] = [
            (bvar(1), app(SUCC, bvar(0))),
            (app(SUCC, bvar(1)), app(SUCC, bvar(0))),
            (bvar(1), app(SUCC, app(SUCC, bvar(0)))),
        ]

        for base_ast, step_ast in r1_binary:
            if len(newly_discovered) >= allowed_new:
                return newly_discovered
            val_ast = self._build_binary_rec_second(base_ast, step_ast)
            v_hash = ast_hash(val_ast)
            if v_hash in existing_hashes:
                continue
            d = self._try_commit(2, 1, base_ast, step_ast, val_ast, binary_seen)
            if d is not None:
                existing_hashes.add(v_hash)
                newly_discovered.append(d)
                all_defs.append(d)

        for base_ast, step_ast in r1_unary:
            if len(newly_discovered) >= allowed_new:
                return newly_discovered
            val_ast = self._build_unary_rec(base_ast, step_ast)
            v_hash = ast_hash(val_ast)
            if v_hash in existing_hashes:
                continue
            d = self._try_commit(1, 0, base_ast, step_ast, val_ast, unary_seen)
            if d is not None:
                existing_hashes.add(v_hash)
                newly_discovered.append(d)
                all_defs.append(d)

        processed_ops: set[str] = set()
        for _round in range(2):
            if len(newly_discovered) >= allowed_new:
                break
            new_ops = [d for d in all_defs if d.name not in processed_ops]
            if not new_ops:
                break
            for d in new_ops:
                processed_ops.add(d.name)

            tier1_bin: list[tuple[Term, Term]] = []
            tier2_bin: list[tuple[Term, Term]] = []
            one = nat_numeral(1)

            for d in new_ops:
                op_c = const(d.name)
                if d.arity == 2:
                    tier1_bin.append((ZERO, apps(op_c, bvar(0), bvar(3))))
                    tier1_bin.append((one, apps(op_c, bvar(0), bvar(3))))
                    tier2_bin.append((bvar(1), apps(op_c, bvar(0), bvar(3))))
                    tier2_bin.append((ZERO, apps(op_c, bvar(3), bvar(0))))
                    tier2_bin.append((one, apps(op_c, bvar(3), bvar(0))))
                    tier2_bin.append((ZERO, apps(op_c, bvar(0), bvar(1))))
                elif d.arity == 1:
                    tier1_bin.append((bvar(1), app(op_c, bvar(0))))
                    tier2_bin.append((ZERO, app(op_c, bvar(0))))

            self.rng.shuffle(tier2_bin)

            for base_ast, step_ast in tier1_bin + tier2_bin:
                if len(newly_discovered) >= allowed_new:
                    break
                val_ast = self._build_binary_rec_second(base_ast, step_ast)
                v_hash = ast_hash(val_ast)
                if v_hash in existing_hashes:
                    continue
                d_new = self._try_commit(2, 1, base_ast, step_ast, val_ast, binary_seen)
                if d_new is not None:
                    existing_hashes.add(v_hash)
                    newly_discovered.append(d_new)
                    all_defs.append(d_new)

        return newly_discovered


# ---------------------------------------------------------------------------
# ConjectureGenerator
# ---------------------------------------------------------------------------


class ConjectureGenerator:
    """Generates equational conjectures over discovered ops and filters counterexamples."""

    def __init__(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        rng: random.Random | None = None,
        step_counter: list[int] | None = None,
    ) -> None:
        self.client = client
        self.db = db
        self.rng = rng if rng is not None else random.Random(42)
        self._step = step_counter if step_counter is not None else [0]
        self._test_nums: list[Term] = [nat_numeral(i) for i in (0, 1, 2)]

    def _next_step(self) -> int:
        self._step[0] += 1
        return self._step[0]

    def _has_counterexample(self, num_vars: int, lhs: Term, rhs: Term) -> bool:
        """Fast counterexample filter via ``is_def_eq`` on ``{0, 1, 2}^num_vars``."""
        if num_vars == 0:
            res = self.client.is_def_eq(lhs, rhs)
            return not (res.get("ok") and res.get("is_def_eq"))

        if num_vars == 1:
            tuples = [(1,), (2,), (0,)]
        elif num_vars == 2:
            tuples = [
                (1, 2),
                (2, 1),
                (2, 2),
                (1, 1),
                (0, 1),
                (1, 0),
                (0, 2),
                (2, 0),
                (0, 0),
            ]
        else:
            # Put informative asymmetric tuples first for instant refutation
            priority = [
                (1, 2, 1),
                (2, 1, 2),
                (1, 1, 2),
                (2, 2, 1),
                (0, 1, 2),
                (1, 0, 2),
                (1, 2, 0),
            ]
            seen = set(priority)
            rest = [t for t in product((0, 1, 2), repeat=num_vars) if t not in seen]
            tuples = priority + rest

        for vals in tuples:
            # In ∀ x_0 ... x_{k-1}, x_0 is bvar(k-1), ..., x_{k-1} is bvar(0)
            mapping = {num_vars - 1 - i: self._test_nums[v] for i, v in enumerate(vals)}
            lhs_inst = subst_bvars(lhs, mapping)
            rhs_inst = subst_bvars(rhs, mapping)
            res = self.client.is_def_eq(lhs_inst, rhs_inst)
            if not (res.get("ok") and res.get("is_def_eq")):
                return True
        return False

    def generate(
        self,
        defs: Sequence[DiscoveredDef],
        max_conjectures: int = 120,
        *,
        existing_hashes: set[str] | None = None,
    ) -> list[dict[str, Any]]:
        """Generate, counterexample-filter, and record equational conjectures."""
        unary_defs = [d for d in defs if d.arity == 1]
        binary_defs = [d for d in defs if d.arity == 2]
        one = nat_numeral(1)

        # Ordered candidate list: (schema_name, num_vars, lhs, rhs, priority)
        # Tier 1: Linear-count unary & single-op laws (zero, succ, assoc, comm)
        # Tier 2: Pairwise laws (distributivity, succ_op), prioritizing definition-dependent pairs
        # Tier 3: Secondary laws (one-identity, swapped succ_op)
        candidates: list[tuple[str, int, Term, Term, float]] = []

        # 1. Unary laws
        for u in unary_defs:
            uc = const(u.name)
            candidates.append(("unary_zero", 0, app(uc, ZERO), ZERO, 0.95))
            candidates.append(("unary_succ_id", 1, app(uc, app(SUCC, bvar(0))), bvar(0), 0.90))
            candidates.append(
                (
                    "unary_succ_double",
                    1,
                    app(uc, app(SUCC, bvar(0))),
                    app(SUCC, app(SUCC, app(uc, bvar(0)))),
                    0.85,
                )
            )

        # 2. Binary right/left zero laws
        for d in binary_defs:
            op = const(d.name)
            x = bvar(0)
            candidates.append(("right_zero_id", 1, apps(op, x, ZERO), x, 0.98))
            candidates.append(("left_zero_id", 1, apps(op, ZERO, x), x, 0.96))
            candidates.append(("right_zero_absorb", 1, apps(op, x, ZERO), ZERO, 0.98))
            candidates.append(("left_zero_absorb", 1, apps(op, ZERO, x), ZERO, 0.96))

        # 3. Single-op successor recursion laws (depth 2: x=bvar(1), y=bvar(0))
        for d in binary_defs:
            op = const(d.name)
            x, y = bvar(1), bvar(0)
            candidates.append(("succ_right_succ", 2, apps(op, x, app(SUCC, y)), app(SUCC, apps(op, x, y)), 0.94))
            candidates.append(("succ_left_succ", 2, apps(op, app(SUCC, x), y), app(SUCC, apps(op, x, y)), 0.92))

        # 4. Associativity & commutativity for each binary op
        for d in binary_defs:
            op = const(d.name)
            x3, y3, z3 = bvar(2), bvar(1), bvar(0)
            x2, y2 = bvar(1), bvar(0)
            candidates.append(
                ("associativity", 3, apps(op, apps(op, x3, y3), z3), apps(op, x3, apps(op, y3, z3)), 0.88)
            )
            candidates.append(("commutativity", 2, apps(op, x2, y2), apps(op, y2, x2), 0.86))

        # 5. Pairwise laws: prioritize pairs (d1, d2) where d1's definition references d2
        def_consts = {d.name: extract_consts(d.value_ast) for d in binary_defs}
        dep_pairs: list[tuple[DiscoveredDef, DiscoveredDef]] = []
        other_pairs: list[tuple[DiscoveredDef, DiscoveredDef]] = []
        for d1 in binary_defs:
            for d2 in binary_defs:
                if d1.name == d2.name:
                    continue
                if d2.name in def_consts[d1.name]:
                    dep_pairs.append((d1, d2))
                else:
                    other_pairs.append((d1, d2))

        ordered_pairs = dep_pairs + other_pairs
        for d1, d2 in ordered_pairs:
            op1, op2 = const(d1.name), const(d2.name)
            x2, y2 = bvar(1), bvar(0)
            x3, y3, z3 = bvar(2), bvar(1), bvar(0)
            # Successor recursion laws relating op1 and op2
            candidates.append(
                ("succ_right_op", 2, apps(op1, x2, app(SUCC, y2)), apps(op2, apps(op1, x2, y2), x2), 0.91)
            )
            candidates.append(
                ("succ_left_op", 2, apps(op1, app(SUCC, x2), y2), apps(op2, apps(op1, x2, y2), y2), 0.89)
            )
            # Left-distributivity: op1 x (op2 y z) = op2 (op1 x y) (op1 x z)
            candidates.append(
                (
                    "left_distributivity",
                    3,
                    apps(op1, x3, apps(op2, y3, z3)),
                    apps(op2, apps(op1, x3, y3), apps(op1, x3, z3)),
                    0.85,
                )
            )
            # Right-distributivity: op1 (op2 x y) z = op2 (op1 x z) (op1 y z)
            candidates.append(
                (
                    "right_distributivity",
                    3,
                    apps(op1, apps(op2, x3, y3), z3),
                    apps(op2, apps(op1, x3, z3), apps(op1, y3, z3)),
                    0.85,
                )
            )

        # 6. Secondary laws: right/left one identity & swapped successor recursion
        for d in binary_defs:
            op = const(d.name)
            x = bvar(0)
            candidates.append(("right_one_id", 1, apps(op, x, one), x, 0.80))
            candidates.append(("left_one_id", 1, apps(op, one, x), x, 0.80))

        for d1, d2 in ordered_pairs:
            op1, op2 = const(d1.name), const(d2.name)
            x2, y2 = bvar(1), bvar(0)
            candidates.append(
                ("succ_left_op_swap", 2, apps(op1, app(SUCC, x2), y2), apps(op2, y2, apps(op1, x2, y2)), 0.78)
            )

        seen_hashes: set[str] = set(existing_hashes) if existing_hashes is not None else set()
        results: list[dict[str, Any]] = []

        for schema, num_vars, lhs, rhs, priority in candidates:
            if len(results) >= max_conjectures:
                break
            type_ast = forall_nats(num_vars, eq_nat(lhs, rhs))
            c_hash = ast_hash(type_ast)
            if c_hash in seen_hashes:
                continue
            seen_hashes.add(c_hash)

            # Fast counterexample filter
            is_refuted = self._has_counterexample(num_vars, lhs, rhs)
            status = "refuted" if is_refuted else "open"
            conj_id = self.db.record_conjecture(
                type_ast,
                status=status,
                priority_score=priority,
                step=self._next_step(),
            )
            results.append(
                {
                    "conj_id": conj_id,
                    "schema": schema,
                    "num_vars": num_vars,
                    "lhs": lhs,
                    "rhs": rhs,
                    "type_ast": type_ast,
                    "ast_hash": c_hash,
                    "status": status,
                    "priority_score": priority,
                }
            )

        return results


# ---------------------------------------------------------------------------
# ProofSearcher
# ---------------------------------------------------------------------------


def _build_eq_symm_decl() -> dict[str, Any]:
    """``∀ {α : Sort u} (a b : α), Eq α a b → Eq α b a`` proved via ``Eq.rec``."""
    u = "u"
    # Type: ∀ (α : Sort u) (a : α) (b : α) (_ : Eq.{u} α a b), Eq.{u} α b a
    ty = forall_(
        sort(u),
        forall_(
            bvar(0),
            forall_(
                bvar(1),
                forall_(
                    apps(const(EQ_NAME, [u]), bvar(2), bvar(1), bvar(0)),
                    apps(const(EQ_NAME, [u]), bvar(3), bvar(1), bvar(2)),
                    name="h",
                ),
                name="b",
            ),
            name="a",
        ),
        name="α",
    )
    # Inside 4 lambdas: α=3, a=2, b=1, h=0
    # motive = fun (x : α) (_ : Eq.{u} α a x) => Eq.{u} α x a
    motive = lam(
        bvar(3),
        lam(
            apps(const(EQ_NAME, [u]), bvar(4), bvar(3), bvar(0)),
            apps(const(EQ_NAME, [u]), bvar(5), bvar(1), bvar(4)),
            name="_",
        ),
        name="x",
    )
    refl_case = apps(const(EQ_REFL_NAME, [u]), bvar(3), bvar(2))
    body = apps(const(EQ_REC_NAME, [0, u]), bvar(3), bvar(2), motive, refl_case, bvar(1), bvar(0))
    val = lam(
        sort(u),
        lam(
            bvar(0),
            lam(
                bvar(1),
                lam(apps(const(EQ_NAME, [u]), bvar(2), bvar(1), bvar(0)), body, name="h"),
                name="b",
            ),
            name="a",
        ),
        name="α",
    )
    return prove_decl(EQ_SYMM_NAME, ty, val, level_params=[u])


def _build_eq_trans_decl() -> dict[str, Any]:
    """``∀ {α : Sort u} (a b c : α), Eq α a b → Eq α b c → Eq α a c`` proved via ``Eq.rec``."""
    u = "u"
    # Binders: α(5), a(4), b(3), c(2), h1(1), h2(0)
    ty = forall_(
        sort(u),
        forall_(
            bvar(0),
            forall_(
                bvar(1),
                forall_(
                    bvar(2),
                    forall_(
                        apps(const(EQ_NAME, [u]), bvar(3), bvar(2), bvar(1)),
                        forall_(
                            apps(const(EQ_NAME, [u]), bvar(4), bvar(2), bvar(1)),
                            apps(const(EQ_NAME, [u]), bvar(5), bvar(4), bvar(2)),
                            name="h2",
                        ),
                        name="h1",
                    ),
                    name="c",
                ),
                name="b",
            ),
            name="a",
        ),
        name="α",
    )
    # motive = fun (x : α) (_ : Eq α b x) => Eq α a x
    # At depth 6: α=5, a=4, b=3, c=2, h1=1, h2=0
    # Inside motive (depth 8): α=7, a=6, b=5, x=1, _=0
    motive = lam(
        bvar(5),
        lam(
            apps(const(EQ_NAME, [u]), bvar(6), bvar(4), bvar(0)),
            apps(const(EQ_NAME, [u]), bvar(7), bvar(6), bvar(1)),
            name="_",
        ),
        name="x",
    )
    body = apps(const(EQ_REC_NAME, [0, u]), bvar(5), bvar(3), motive, bvar(1), bvar(2), bvar(0))
    val = lam(
        sort(u),
        lam(
            bvar(0),
            lam(
                bvar(1),
                lam(
                    bvar(2),
                    lam(
                        apps(const(EQ_NAME, [u]), bvar(3), bvar(2), bvar(1)),
                        lam(
                            apps(const(EQ_NAME, [u]), bvar(4), bvar(2), bvar(1)),
                            body,
                            name="h2",
                        ),
                        name="h1",
                    ),
                    name="c",
                ),
                name="b",
            ),
            name="a",
        ),
        name="α",
    )
    return prove_decl(EQ_TRANS_NAME, ty, val, level_params=[u])


def _build_congr_arg_decl() -> dict[str, Any]:
    """``∀ (α : Sort u) (β : Sort v) (f : α → β) (a b : α), Eq α a b → Eq β (f a) (f b)``."""
    u, v = "u", "v"
    # Binders: α(5), β(4), f(3), a(2), b(1), h(0)
    ty = forall_(
        sort(u),
        forall_(
            sort(v),
            forall_(
                arrow(bvar(1), bvar(0)),
                forall_(
                    bvar(2),
                    forall_(
                        bvar(3),
                        forall_(
                            apps(const(EQ_NAME, [u]), bvar(4), bvar(1), bvar(0)),
                            apps(
                                const(EQ_NAME, [v]),
                                bvar(4),
                                app(bvar(3), bvar(2)),
                                app(bvar(3), bvar(1)),
                            ),
                            name="h",
                        ),
                        name="b",
                    ),
                    name="a",
                ),
                name="f",
            ),
            name="β",
        ),
        name="α",
    )
    # At depth 6: α=5, β=4, f=3, a=2, b=1, h=0
    # motive = fun (x : α) (_ : Eq α a x) => Eq.{v} β (f a) (f x)
    # Inside motive (depth 8): α=7, β=6, f=5, a=4, x=1, _=0
    motive = lam(
        bvar(5),
        lam(
            apps(const(EQ_NAME, [u]), bvar(6), bvar(3), bvar(0)),
            apps(
                const(EQ_NAME, [v]),
                bvar(6),
                app(bvar(5), bvar(4)),
                app(bvar(5), bvar(1)),
            ),
            name="_",
        ),
        name="x",
    )
    refl_case = apps(const(EQ_REFL_NAME, [v]), bvar(4), app(bvar(3), bvar(2)))
    body = apps(const(EQ_REC_NAME, [0, u]), bvar(5), bvar(2), motive, refl_case, bvar(1), bvar(0))
    val = lam(
        sort(u),
        lam(
            sort(v),
            lam(
                arrow(bvar(1), bvar(0)),
                lam(
                    bvar(2),
                    lam(
                        bvar(3),
                        lam(
                            apps(const(EQ_NAME, [u]), bvar(4), bvar(1), bvar(0)),
                            body,
                            name="h",
                        ),
                        name="b",
                    ),
                    name="a",
                ),
                name="f",
            ),
            name="β",
        ),
        name="α",
    )
    return prove_decl(CONGR_ARG_NAME, ty, val, level_params=[u, v])


def _build_congr_arg2_decl() -> dict[str, Any]:
    """``∀ α β γ (f : α → β → γ) a1 a2 b1 b2, Eq a1 a2 → Eq b1 b2 → Eq (f a1 b1) (f a2 b2)``."""
    u, v, w = "u", "v", "w"
    # Binders: α(9), β(8), γ(7), f(6), a1(5), a2(4), b1(3), b2(2), ha(1), hb(0)
    f_ty = arrow(bvar(2), arrow(bvar(1), bvar(0)))
    ty = forall_(
        sort(u),
        forall_(
            sort(v),
            forall_(
                sort(w),
                forall_(
                    f_ty,
                    forall_(
                        bvar(3),  # a1 : α
                        forall_(
                            bvar(4),  # a2 : α
                            forall_(
                                bvar(4),  # b1 : β
                                forall_(
                                    bvar(5),  # b2 : β
                                    forall_(
                                        apps(const(EQ_NAME, [u]), bvar(7), bvar(3), bvar(2)),  # ha
                                        forall_(
                                            apps(const(EQ_NAME, [v]), bvar(7), bvar(2), bvar(1)),  # hb
                                            apps(
                                                const(EQ_NAME, [w]),
                                                bvar(7),
                                                apps(bvar(6), bvar(5), bvar(3)),
                                                apps(bvar(6), bvar(4), bvar(2)),
                                            ),
                                            name="hb",
                                        ),
                                        name="ha",
                                    ),
                                    name="b2",
                                ),
                                name="b1",
                            ),
                            name="a2",
                        ),
                        name="a1",
                    ),
                    name="f",
                ),
                name="γ",
            ),
            name="β",
        ),
        name="α",
    )
    # At depth 10: α=9, β=8, γ=7, f=6, a1=5, a2=4, b1=3, b2=2, ha=1, hb=0
    # step1 : Eq γ (f a1 b1) (f a2 b1) := congr_arg α γ (fun x => f x b1) a1 a2 ha
    fn1 = lam(bvar(9), apps(bvar(7), bvar(0), bvar(4)), name="x")
    step1 = apps(const(CONGR_ARG_NAME, [u, w]), bvar(9), bvar(7), fn1, bvar(5), bvar(4), bvar(1))
    # step2 : Eq γ (f a2 b1) (f a2 b2) := congr_arg β γ (f a2) b1 b2 hb
    step2 = apps(const(CONGR_ARG_NAME, [v, w]), bvar(8), bvar(7), app(bvar(6), bvar(4)), bvar(3), bvar(2), bvar(0))
    body = apps(
        const(EQ_TRANS_NAME, [w]),
        bvar(7),
        apps(bvar(6), bvar(5), bvar(3)),
        apps(bvar(6), bvar(4), bvar(3)),
        apps(bvar(6), bvar(4), bvar(2)),
        step1,
        step2,
    )
    val = lam(
        sort(u),
        lam(
            sort(v),
            lam(
                sort(w),
                lam(
                    f_ty,
                    lam(
                        bvar(3),
                        lam(
                            bvar(4),
                            lam(
                                bvar(4),
                                lam(
                                    bvar(5),
                                    lam(
                                        apps(const(EQ_NAME, [u]), bvar(7), bvar(3), bvar(2)),
                                        lam(
                                            apps(const(EQ_NAME, [v]), bvar(7), bvar(2), bvar(1)),
                                            body,
                                            name="hb",
                                        ),
                                        name="ha",
                                    ),
                                    name="b2",
                                ),
                                name="b1",
                            ),
                            name="a2",
                        ),
                        name="a1",
                    ),
                    name="f",
                ),
                name="γ",
            ),
            name="β",
        ),
        name="α",
    )
    return prove_decl(CONGR_ARG2_NAME, ty, val, level_params=[u, v, w])


def _eq_symm_nat(a: Term, b: Term, proof: Term) -> Term:
    return apps(const(EQ_SYMM_NAME, [1]), NAT, a, b, proof)


def _eq_trans_nat(a: Term, b: Term, c: Term, p1: Term, p2: Term) -> Term:
    return apps(const(EQ_TRANS_NAME, [1]), NAT, a, b, c, p1, p2)


def _congr_arg_nat(fn: Term, a: Term, b: Term, proof: Term) -> Term:
    return apps(const(CONGR_ARG_NAME, [1, 1]), NAT, NAT, fn, a, b, proof)


def _match_pattern(pattern: Term, target: Term, num_vars: int, env: dict[int, Term]) -> bool:
    """Match ``pattern`` (with pattern variables ``bvar(0..num_vars-1)``) against ``target``."""
    ptag = pattern["tag"]
    if ptag == "bvar":
        idx = pattern["idx"]
        if 0 <= idx < num_vars:
            if idx in env:
                return _term_key(env[idx]) == _term_key(target)
            env[idx] = target
            return True
        return target["tag"] == "bvar" and target["idx"] == idx
    if ptag != target["tag"]:
        return False
    if ptag == "const":
        return pattern["name"] == target["name"] and pattern.get("levels", []) == target.get("levels", [])
    if ptag == "sort":
        return pattern["level"] == target["level"]
    if ptag == "app":
        return _match_pattern(pattern["fn"], target["fn"], num_vars, env) and _match_pattern(
            pattern["arg"], target["arg"], num_vars, env
        )
    return False


def _iter_nat_subterms(term: Term) -> list[tuple[tuple[str, ...], Term]]:
    """Return ``(path, subterm)`` for all subterms of type ``Nat`` in a Nat expression.

    In first-order Nat expressions built from ``const``/``bvar``/``app``, the root
    and every ``arg`` of an ``app`` have type ``Nat`` (whereas ``fn`` of a binary
    application ``app(op, x)`` has type ``Nat -> Nat``, not ``Nat``).
    """
    out: list[tuple[tuple[str, ...], Term]] = []

    def _walk(node: Term, path: tuple[str, ...], is_nat: bool) -> None:
        if is_nat:
            out.append((path, node))
        if node["tag"] == "app":
            _walk(node["fn"], path + ("fn",), False)
            _walk(node["arg"], path + ("arg",), True)

    _walk(term, (), True)
    return out


def _replace_at_path(term: Term, path: tuple[str, ...], replacement: Term) -> Term:
    """Replace the subterm at ``path`` inside ``term`` with ``replacement``."""
    if not path:
        return replacement
    step = path[0]
    if term["tag"] != "app":
        raise ValueError(f"Cannot descend {step!r} into {term['tag']!r}")
    if step == "fn":
        return {"tag": "app", "fn": _replace_at_path(term["fn"], path[1:], replacement), "arg": term["arg"]}
    if step == "arg":
        return {"tag": "app", "fn": term["fn"], "arg": _replace_at_path(term["arg"], path[1:], replacement)}
    raise ValueError(f"Unknown path step: {step!r}")


@dataclass(frozen=True)
class _RewriteRule:
    """Directed equational rewrite rule ``lhs -> rhs``."""

    lhs: Term
    rhs: Term
    num_vars: int  # 0 for exact local IH; >0 for quantified lemma
    lemma_name: str | None  # None for local IH
    reversed_: bool
    local_proof: Term | None = None


class ProofSearcher:
    """Pure Core Term AST proof search via definitional equality, induction, and rewriting."""

    def __init__(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        defs: Sequence[DiscoveredDef] = (),
        *,
        step_counter: list[int] | None = None,
        max_bfs_states: int = 250,
        max_bfs_depth: int = 4,
    ) -> None:
        self.client = client
        self.db = db
        self.defs_by_name: dict[str, DiscoveredDef] = {d.name: d for d in defs}
        self._step = step_counter if step_counter is not None else [0]
        self.max_bfs_states = max_bfs_states
        self.max_bfs_depth = max_bfs_depth
        self.lemmas: list[EquationalLemma] = []
        self._thm_idx = 0

    def _next_step(self) -> int:
        self._step[0] += 1
        return self._step[0]

    def _next_thm_name(self) -> str:
        self._thm_idx += 1
        return f"MG.T.{self._thm_idx:04d}"

    def register_def(self, d: DiscoveredDef) -> None:
        self.defs_by_name[d.name] = d

    def register_lemma(self, lemma: EquationalLemma) -> None:
        self.lemmas.append(lemma)

    def ensure_helpers(self) -> list[str]:
        """Build and commit ``MG.H.eq_symm``, ``eq_trans``, ``congr_arg``, ``congr_arg2`` if absent."""
        existing = set(self.client.list_constants().get("constants", []))
        helper_builders = [
            (EQ_SYMM_NAME, _build_eq_symm_decl),
            (EQ_TRANS_NAME, _build_eq_trans_decl),
            (CONGR_ARG_NAME, _build_congr_arg_decl),
            (CONGR_ARG2_NAME, _build_congr_arg2_decl),
        ]
        committed: list[str] = []
        for name, builder in helper_builders:
            if name in existing:
                continue
            decl = builder()
            res = self.client.check_decl(decl, commit=True)
            if not res.get("ok") or res.get("used_axioms"):
                raise RuntimeError(f"Failed to commit equational helper {name}: {res}")
            if self.db.get_declaration(name) is None:
                deps = [(c, "type_uses") for c in sorted(extract_consts(decl["type"]))]
                deps += [(c, "proof_uses") for c in sorted(extract_consts(decl["value"]))]
                self.db.record_declaration(
                    "prove",
                    name,
                    decl["type"],
                    value_ast=decl["value"],
                    level_params=decl["levelParams"],
                    used_axioms=res.get("used_axioms", []),
                    step_discovered=self._next_step(),
                    origin="foundation",
                    dependencies=deps,
                )
            committed.append(name)
        return committed

    # ------------------------------------------------------------------
    # Definitional reducer for open terms over discovered Nat.rec defs
    # ------------------------------------------------------------------

    def normalize_def(self, term: Term, *, fuel: int = 40) -> Term:
        """Apply iota/beta reductions for discovered ``Nat.rec`` definitions on open terms."""
        cur = term
        for _ in range(fuel):
            nxt, changed = self._reduce_once(cur)
            if not changed:
                return cur
            cur = nxt
        return cur

    def _reduce_once(self, term: Term) -> tuple[Term, bool]:
        if term["tag"] != "app":
            return term, False

        # First reduce arguments (innermost-ish)
        fn_red, c1 = self._reduce_once(term["fn"])
        if c1:
            return {"tag": "app", "fn": fn_red, "arg": term["arg"]}, True
        arg_red, c2 = self._reduce_once(term["arg"])
        if c2:
            return {"tag": "app", "fn": term["fn"], "arg": arg_red}, True

        # Check unary application: f a
        if term["fn"]["tag"] == "const":
            d = self.defs_by_name.get(term["fn"]["name"])
            if d is not None and d.arity == 1:
                a = term["arg"]
                if a["tag"] == "const" and a["name"] == ZERO_NAME:
                    return subst_bvars(d.base_ast, {0: ZERO}), True
                if a["tag"] == "app" and a["fn"]["tag"] == "const" and a["fn"]["name"] == SUCC_NAME:
                    n = a["arg"]
                    ih_term = app(const(d.name), n)
                    # step_ast is at depth [x, n, ih] -> ih=0, n=1, x=2
                    return subst_bvars(d.step_ast, {0: ih_term, 1: n, 2: a}), True

        # Check binary application: (f a) b
        if term["fn"]["tag"] == "app" and term["fn"]["fn"]["tag"] == "const":
            d = self.defs_by_name.get(term["fn"]["fn"]["name"])
            if d is not None and d.arity == 2:
                a = term["fn"]["arg"]
                b = term["arg"]
                if d.rec_arg == 1:
                    if b["tag"] == "const" and b["name"] == ZERO_NAME:
                        # base_ast is at depth [x, y] -> y=0, x=1
                        return subst_bvars(d.base_ast, {0: ZERO, 1: a}), True
                    if b["tag"] == "app" and b["fn"]["tag"] == "const" and b["fn"]["name"] == SUCC_NAME:
                        n = b["arg"]
                        ih_term = apps(const(d.name), a, n)
                        # step_ast is at depth [x, y, n, ih] -> ih=0, n=1, y=2, x=3
                        return subst_bvars(d.step_ast, {0: ih_term, 1: n, 2: b, 3: a}), True
                else:
                    if a["tag"] == "const" and a["name"] == ZERO_NAME:
                        return subst_bvars(d.base_ast, {0: b, 1: ZERO}), True
                    if a["tag"] == "app" and a["fn"]["tag"] == "const" and a["fn"]["name"] == SUCC_NAME:
                        n = a["arg"]
                        ih_term = apps(const(d.name), n, b)
                        return subst_bvars(d.step_ast, {0: ih_term, 1: n, 2: b, 3: a}), True

        return term, False

    # ------------------------------------------------------------------
    # Rewrite rule construction and bidirectional equational BFS
    # ------------------------------------------------------------------

    def _build_rules(self, ih: tuple[Term, Term, Term] | None) -> list[_RewriteRule]:
        rules: list[_RewriteRule] = []
        if ih is not None:
            ih_lhs, ih_rhs, ih_proof = ih
            ih_lhs_n = self.normalize_def(ih_lhs)
            ih_rhs_n = self.normalize_def(ih_rhs)
            if _term_key(ih_lhs_n) != _term_key(ih_rhs_n):
                if ih_lhs_n["tag"] != "bvar":
                    rules.append(_RewriteRule(ih_lhs_n, ih_rhs_n, 0, None, False, ih_proof))
                if ih_rhs_n["tag"] != "bvar":
                    rules.append(
                        _RewriteRule(
                            ih_rhs_n,
                            ih_lhs_n,
                            0,
                            None,
                            True,
                            _eq_symm_nat(ih_lhs_n, ih_rhs_n, ih_proof),
                        )
                    )

        for lem in self.lemmas:
            l_vars = extract_free_bvars(lem.lhs)
            r_vars = extract_free_bvars(lem.rhs)
            # Forward: lhs -> rhs (valid if lhs is not a bare var and all rhs vars appear in lhs)
            if lem.lhs["tag"] != "bvar" and r_vars.issubset(l_vars):
                rules.append(_RewriteRule(lem.lhs, lem.rhs, lem.num_vars, lem.name, False))
            # Backward: rhs -> lhs
            if lem.rhs["tag"] != "bvar" and l_vars.issubset(r_vars):
                rules.append(_RewriteRule(lem.rhs, lem.lhs, lem.num_vars, lem.name, True))

        return rules

    def _apply_rule_at_subterm(
        self,
        root: Term,
        path: tuple[str, ...],
        subterm: Term,
        rule: _RewriteRule,
    ) -> tuple[Term, Term] | None:
        """Apply ``rule`` to ``subterm`` at ``path`` in ``root``.

        Returns ``(new_root_normalized, proof_of_root_eq_new_root)`` or ``None``.
        """
        if rule.lemma_name is None:
            # Local IH: exact match
            if _term_key(subterm) != _term_key(rule.lhs):
                return None
            new_sub = rule.rhs
            assert rule.local_proof is not None
            sub_proof = rule.local_proof
        else:
            env: dict[int, Term] = {}
            if not _match_pattern(rule.lhs, subterm, rule.num_vars, env):
                return None
            # Verify all variables in rule.rhs were bound
            new_sub = subst_bvars(rule.rhs, env)
            # Build lemma application: args are [env[k-1], ..., env[0]]
            args = [env[rule.num_vars - 1 - i] for i in range(rule.num_vars)]
            lem_proof = apps(const(rule.lemma_name), *args)
            if rule.reversed_:
                sub_proof = _eq_symm_nat(new_sub, subterm, lem_proof)
            else:
                sub_proof = lem_proof

        if not path:
            new_root = self.normalize_def(new_sub)
            return new_root, sub_proof

        raw_new_root = _replace_at_path(root, path, new_sub)
        new_root = self.normalize_def(raw_new_root)
        # Lift sub_proof : subterm = new_sub to root = raw_new_root via single congr_arg
        ctx_body = _replace_at_path(shift_bvars(root, 1, 0), path, bvar(0))
        ctx_fn = lam(NAT, ctx_body, name="z")
        lifted_proof = _congr_arg_nat(ctx_fn, subterm, new_sub, sub_proof)
        return new_root, lifted_proof

    def _prove_eq_by_rewrite(
        self,
        lhs: Term,
        rhs: Term,
        *,
        ih: tuple[Term, Term, Term] | None = None,
    ) -> Term | None:
        """Prove ``Eq Nat lhs rhs`` using normalization + bidirectional equational BFS."""
        lhs_n = self.normalize_def(lhs)
        rhs_n = self.normalize_def(rhs)

        if _term_key(lhs_n) == _term_key(rhs_n):
            return eq_refl_nat(lhs_n)

        # Peel identical outer `succ` constructors to reduce search depth
        if (
            lhs_n["tag"] == "app"
            and rhs_n["tag"] == "app"
            and lhs_n["fn"]["tag"] == "const"
            and lhs_n["fn"]["name"] == SUCC_NAME
            and rhs_n["fn"]["tag"] == "const"
            and rhs_n["fn"]["name"] == SUCC_NAME
        ):
            inner = self._prove_eq_by_rewrite(lhs_n["arg"], rhs_n["arg"], ih=ih)
            if inner is not None:
                return _congr_arg_nat(SUCC, lhs_n["arg"], rhs_n["arg"], inner)

        rules = self._build_rules(ih)
        if not rules:
            return None

        max_size = max(ast_size(lhs_n), ast_size(rhs_n)) + 16

        # Bidirectional BFS:
        # fwd[key] = (term, proof of lhs_n = term | None if refl)
        # bwd[key] = (term, proof of term = rhs_n | None if refl)
        lhs_k = _term_key(lhs_n)
        rhs_k = _term_key(rhs_n)
        fwd: dict[str, tuple[Term, Term | None]] = {lhs_k: (lhs_n, None)}
        bwd: dict[str, tuple[Term, Term | None]] = {rhs_k: (rhs_n, None)}
        fwd_q: deque[tuple[str, int]] = deque([(lhs_k, 0)])
        bwd_q: deque[tuple[str, int]] = deque([(rhs_k, 0)])

        def _combine(mid: Term, p_fwd: Term | None, p_bwd: Term | None) -> Term:
            if p_fwd is None and p_bwd is None:
                return eq_refl_nat(lhs_n)
            if p_fwd is None:
                assert p_bwd is not None
                return p_bwd
            if p_bwd is None:
                return p_fwd
            return _eq_trans_nat(lhs_n, mid, rhs_n, p_fwd, p_bwd)

        while (fwd_q or bwd_q) and (len(fwd) + len(bwd) < 2 * self.max_bfs_states):
            # Expand the smaller active frontier
            expand_fwd = bool(fwd_q) and (not bwd_q or len(fwd_q) <= len(bwd_q))
            if expand_fwd:
                cur_k, depth = fwd_q.popleft()
                if depth >= self.max_bfs_depth:
                    continue
                cur_term, cur_proof = fwd[cur_k]
                for path, sub in _iter_nat_subterms(cur_term):
                    for rule in rules:
                        step = self._apply_rule_at_subterm(cur_term, path, sub, rule)
                        if step is None:
                            continue
                        nxt_term, step_proof = step
                        if ast_size(nxt_term) > max_size:
                            continue
                        nxt_k = _term_key(nxt_term)
                        if nxt_k in fwd:
                            continue
                        nxt_proof = (
                            step_proof
                            if cur_proof is None
                            else _eq_trans_nat(lhs_n, cur_term, nxt_term, cur_proof, step_proof)
                        )
                        if nxt_k in bwd:
                            return _combine(nxt_term, nxt_proof, bwd[nxt_k][1])
                        if len(fwd) < self.max_bfs_states:
                            fwd[nxt_k] = (nxt_term, nxt_proof)
                            fwd_q.append((nxt_k, depth + 1))
            else:
                cur_k, depth = bwd_q.popleft()
                if depth >= self.max_bfs_depth:
                    continue
                cur_term, cur_proof = bwd[cur_k]
                for path, sub in _iter_nat_subterms(cur_term):
                    for rule in rules:
                        step = self._apply_rule_at_subterm(cur_term, path, sub, rule)
                        if step is None:
                            continue
                        nxt_term, step_proof = step
                        if ast_size(nxt_term) > max_size:
                            continue
                        nxt_k = _term_key(nxt_term)
                        if nxt_k in bwd:
                            continue
                        # step_proof proves cur_term = nxt_term; reverse it to nxt_term = cur_term
                        rev_step = _eq_symm_nat(cur_term, nxt_term, step_proof)
                        nxt_proof = (
                            rev_step
                            if cur_proof is None
                            else _eq_trans_nat(nxt_term, cur_term, rhs_n, rev_step, cur_proof)
                        )
                        if nxt_k in fwd:
                            return _combine(nxt_term, fwd[nxt_k][1], nxt_proof)
                        if len(bwd) < self.max_bfs_states:
                            bwd[nxt_k] = (nxt_term, nxt_proof)
                            bwd_q.append((nxt_k, depth + 1))

        return None

    # ------------------------------------------------------------------
    # Top-level proof strategies (refl, rewrite, structural induction)
    # ------------------------------------------------------------------

    def _try_induction(self, num_vars: int, lhs: Term, rhs: Term, var_pos: int) -> Term | None:
        """Attempt structural induction (``MG.F2.Nat.rec.{0}``) on quantified variable ``var_pos``."""
        # Inside k lambdas, variable var_pos (0 = outermost) has de Bruijn index (k - 1 - var_pos)
        var_idx = num_vars - 1 - var_pos

        # 1. Base case: substitute bvar(var_idx) -> zero
        base_lhs = subst_bvar(lhs, var_idx, ZERO)
        base_rhs = subst_bvar(rhs, var_idx, ZERO)
        base_proof = self._prove_eq_by_rewrite(base_lhs, base_rhs, ih=None)
        if base_proof is None:
            return None

        # 2. Motive: fun (n_m : Nat) => Eq Nat lhs_m rhs_m
        lhs_m = subst_bvar(shift_bvars(lhs, 1, 0), var_idx + 1, bvar(0))
        rhs_m = subst_bvar(shift_bvars(rhs, 1, 0), var_idx + 1, bvar(0))
        motive = lam(NAT, eq_nat(lhs_m, rhs_m), name="n_m")

        # 3. Inductive step: fun (n : Nat) (ih : motive n) => step_proof
        # Inside `lam n`, `motive n` is `eq_nat(lhs_m, rhs_m)` (with n = bvar(0)).
        # Inside `lam n (lam ih ...)`, ih = bvar(0), n = bvar(1).
        ih_lhs = shift_bvars(lhs_m, 1, 0)
        ih_rhs = shift_bvars(rhs_m, 1, 0)
        step_lhs = subst_bvar(shift_bvars(lhs, 2, 0), var_idx + 2, app(SUCC, bvar(1)))
        step_rhs = subst_bvar(shift_bvars(rhs, 2, 0), var_idx + 2, app(SUCC, bvar(1)))

        step_body = self._prove_eq_by_rewrite(step_lhs, step_rhs, ih=(ih_lhs, ih_rhs, bvar(0)))
        if step_body is None:
            return None

        step_proof = lam(
            NAT,
            lam(eq_nat(lhs_m, rhs_m), step_body, name="ih"),
            name="n",
        )
        rec_app = apps(const(NAT_REC_NAME, [0]), motive, base_proof, step_proof, bvar(var_idx))
        return lam_nats(num_vars, rec_app)

    def search_proof(
        self,
        type_ast: Term,
        *,
        num_vars: int | None = None,
        lhs: Term | None = None,
        rhs: Term | None = None,
    ) -> Term | None:
        """Search for a pure Core Term AST proof of an equational ``Nat`` conjecture."""
        if num_vars is None or lhs is None or rhs is None:
            parsed = parse_nat_equality(type_ast)
            if parsed is None:
                return None
            num_vars, lhs, rhs = parsed

        # Strategy 1: Direct definitional equality (Eq.refl)
        lhs_n = self.normalize_def(lhs)
        rhs_n = self.normalize_def(rhs)
        if _term_key(lhs_n) == _term_key(rhs_n):
            return lam_nats(num_vars, eq_refl_nat(lhs_n))

        # Strategy 2: Direct equational rewriting (without induction)
        direct_rw = self._prove_eq_by_rewrite(lhs, rhs, ih=None)
        if direct_rw is not None:
            return lam_nats(num_vars, direct_rw)

        # Strategy 3: Structural induction on each quantified Nat variable (innermost first)
        for var_pos in range(num_vars - 1, -1, -1):
            proof = self._try_induction(num_vars, lhs, rhs, var_pos)
            if proof is not None:
                return proof

        return None

    def prove_conjectures(
        self,
        conjectures: Sequence[dict[str, Any]],
        *,
        max_passes: int = 3,
    ) -> list[dict[str, Any]]:
        """Attempt to prove all open conjectures, committing verified theorems to kernel & DB."""
        self.ensure_helpers()
        proved: list[dict[str, Any]] = []
        remaining = [c for c in conjectures if c.get("status") == "open"]

        for _pass in range(max_passes):
            if not remaining:
                break
            next_remaining: list[dict[str, Any]] = []
            proved_this_pass = 0

            for conj in remaining:
                type_ast = conj["type_ast"]
                num_vars = conj["num_vars"]
                lhs = conj["lhs"]
                rhs = conj["rhs"]

                proof_ast = self.search_proof(type_ast, num_vars=num_vars, lhs=lhs, rhs=rhs)
                if proof_ast is None:
                    next_remaining.append(conj)
                    continue

                thm_name = self._next_thm_name()
                decl = prove_decl(thm_name, type_ast, proof_ast)
                res = self.client.check_decl(decl, commit=True)
                if not res.get("ok") or res.get("used_axioms"):
                    next_remaining.append(conj)
                    continue

                step_num = self._next_step()
                deps = [(c, "type_uses") for c in sorted(extract_consts(type_ast))]
                deps += [(c, "proof_uses") for c in sorted(extract_consts(proof_ast))]

                decl_id = self.db.record_declaration(
                    "prove",
                    thm_name,
                    type_ast,
                    value_ast=proof_ast,
                    used_axioms=res.get("used_axioms", []),
                    step_discovered=step_num,
                    origin="search",
                    dependencies=deps,
                )
                self.db.update_conjecture_status(
                    conj["conj_id"],
                    "proved",
                    proved_by_decl_id=decl_id,
                    step=step_num,
                )
                conj["status"] = "proved"
                conj["proved_by_decl_id"] = decl_id
                conj["theorem_name"] = thm_name

                lemma = EquationalLemma(
                    name=thm_name,
                    num_vars=num_vars,
                    lhs=lhs,
                    rhs=rhs,
                    type_ast=type_ast,
                    decl_id=decl_id,
                )
                self.register_lemma(lemma)
                proved.append(
                    {
                        "name": thm_name,
                        "decl_id": decl_id,
                        "conj_id": conj["conj_id"],
                        "schema": conj.get("schema", ""),
                        "num_vars": num_vars,
                        "type_ast": type_ast,
                        "proof_ast": proof_ast,
                        "used_axioms": res.get("used_axioms", []),
                    }
                )
                proved_this_pass += 1

            remaining = next_remaining
            if proved_this_pass == 0:
                break

        return proved


# ---------------------------------------------------------------------------
# SearchEngine
# ---------------------------------------------------------------------------


def _max_numbered_index(names: Sequence[str], prefix: str) -> int:
    """Return the highest numeric suffix among names starting with ``prefix``."""
    max_idx = 0
    for name in names:
        if name.startswith(prefix):
            suffix = name[len(prefix) :]
            if suffix.isdigit():
                max_idx = max(max_idx, int(suffix))
    return max_idx


def _reconstruct_discovered_def(decl: Mapping[str, Any]) -> DiscoveredDef | None:
    """Reconstruct a ``DiscoveredDef`` from a ``KnowledgeDB`` declaration row."""
    name = str(decl["name"])
    if not name.startswith("MG.D."):
        return None
    type_ast = decl.get("type_ast")
    value_ast = decl.get("value_ast")
    if not isinstance(type_ast, Mapping) or not isinstance(value_ast, Mapping):
        return None

    type_key = _term_key(dict(type_ast))
    if type_key == _term_key(NAT_UNARY_TYPE):
        arity = 1
        if value_ast.get("tag") != "lam":
            return None
        body = value_ast["body"]
    elif type_key == _term_key(NAT_BINARY_TYPE):
        arity = 2
        if value_ast.get("tag") != "lam" or value_ast["body"].get("tag") != "lam":
            return None
        body = value_ast["body"]["body"]
    else:
        return None

    # Expect apps(const(NAT_REC_NAME, [1]), motive, base_ast, step_fn, rec_target)
    if body.get("tag") != "app":
        return None
    rec_target = body["arg"]
    cur = body["fn"]
    if cur.get("tag") != "app":
        return None
    step_fn = cur["arg"]
    cur = cur["fn"]
    if cur.get("tag") != "app":
        return None
    base_ast = cur["arg"]
    cur = cur["fn"]
    if cur.get("tag") != "app":
        return None
    head = cur["fn"]
    if head.get("tag") != "const" or head.get("name") != NAT_REC_NAME:
        return None

    if step_fn.get("tag") != "lam" or step_fn["body"].get("tag") != "lam":
        return None
    step_ast = step_fn["body"]["body"]

    if arity == 1:
        rec_arg = 0
    else:
        rec_arg = 1 if (rec_target.get("tag") == "bvar" and rec_target.get("idx") == 0) else 0

    return DiscoveredDef(
        name=name,
        arity=arity,
        type_ast=dict(type_ast),
        value_ast=dict(value_ast),
        decl_id=int(decl["decl_id"]),
        rec_arg=rec_arg,
        base_ast=base_ast,
        step_ast=step_ast,
    )


class SearchEngine:
    """Orchestrates deterministic Phase 2 definition, conjecture, and proof search."""

    def run_generation_step(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        generation: int = 0,
        seed: int = 42,
        max_total_defs: int = 12,
        new_defs_budget: int = 4,
        max_new_conjectures: int = 40,
        max_proof_attempts: int = 15,
        conjecture_scorer: Callable[[Term], float] | None = None,
        epsilon: float = 0.1,
        step_offset: int = 0,
        attempted_hashes: set[str] | None = None,
    ) -> dict[str, Any]:
        """Run one incremental, budget-limited discovery generation on Foundation-2."""
        gen_rng = random.Random(seed + generation * 1009)
        step_counter = [step_offset]

        # 1. Load existing definitions and theorems from DB
        existing_def_rows = db.list_declarations(kind="def")
        existing_defs: list[DiscoveredDef] = []
        for row in existing_def_rows:
            reconstructed = _reconstruct_discovered_def(row)
            if reconstructed is not None:
                existing_defs.append(reconstructed)

        existing_thm_rows = db.list_declarations(kind="theorem")
        max_def_idx = _max_numbered_index([str(r["name"]) for r in existing_def_rows], "MG.D.")
        max_thm_idx = _max_numbered_index([str(r["name"]) for r in existing_thm_rows], "MG.T.")

        # Ensure equational helpers (MG.H.*) are committed in kernel & DB
        helper_searcher = ProofSearcher(client, db, defs=existing_defs, step_counter=step_counter)
        helper_searcher.ensure_helpers()

        # 2. Synthesize up to new_defs_budget novel definitions (respecting max_total_defs)
        synthesizer = DefinitionSynthesizer(client, db, rng=gen_rng, step_counter=step_counter)
        synthesizer._def_idx = max_def_idx
        new_defs = synthesizer.synthesize_incremental(
            existing_defs,
            max_new_defs=new_defs_budget,
            max_total_defs=max_total_defs,
        )
        all_defs = existing_defs + new_defs

        # 3. Generate up to max_new_conjectures new equational conjectures (skipping existing hashes)
        existing_conj_hashes: set[str] = {
            str(r["ast_hash"])
            for r in db._conn.execute("SELECT ast_hash FROM conjectures").fetchall()
        }
        conj_gen = ConjectureGenerator(client, db, rng=gen_rng, step_counter=step_counter)
        new_conjectures = conj_gen.generate(
            all_defs,
            max_conjectures=max_new_conjectures,
            existing_hashes=existing_conj_hashes,
        )
        refuted_conjecture_asts: list[Term] = [
            c["type_ast"] for c in new_conjectures if c.get("status") == "refuted"
        ]

        # 4. Load all currently "open" conjectures from DB
        open_rows = db._conn.execute(
            "SELECT conj_id, type_ast_json, ast_hash, status, priority_score "
            "FROM conjectures WHERE status = 'open' ORDER BY conj_id ASC"
        ).fetchall()
        open_conjectures: list[dict[str, Any]] = []
        for row in open_rows:
            c_hash = str(row["ast_hash"])
            if attempted_hashes is not None and c_hash in attempted_hashes:
                continue
            type_ast = json.loads(row["type_ast_json"])
            parsed = parse_nat_equality(type_ast)
            if parsed is None:
                continue
            num_vars, lhs, rhs = parsed
            open_conjectures.append(
                {
                    "conj_id": int(row["conj_id"]),
                    "type_ast": type_ast,
                    "ast_hash": c_hash,
                    "status": "open",
                    "priority_score": float(row["priority_score"]),
                    "num_vars": num_vars,
                    "lhs": lhs,
                    "rhs": rhs,
                }
            )

        # 5. Rank and select up to max_proof_attempts open conjectures
        budget = max(0, int(max_proof_attempts))
        selected: list[dict[str, Any]] = []
        if budget > 0 and open_conjectures:
            if conjecture_scorer is not None:
                select_rng = random.Random(seed + generation * 1009)
                scored = [
                    (float(conjecture_scorer(c["type_ast"])), idx, c)
                    for idx, c in enumerate(open_conjectures)
                ]
                # Highest score first, deterministic tie-break by original order
                scored.sort(key=lambda item: (-item[0], item[1]))
                pool = list(scored)
                num_to_select = min(budget, len(pool))
                for _ in range(num_to_select):
                    if epsilon > 0.0 and select_rng.random() < epsilon:
                        pick_idx = select_rng.randrange(len(pool))
                        chosen = pool.pop(pick_idx)
                    else:
                        chosen = pool.pop(0)
                    selected.append(chosen[2])
            else:
                selected = open_conjectures[:budget]

        # 6. Run ProofSearcher on ONLY the selected conjectures using all proved lemmas in DB
        searcher = ProofSearcher(client, db, defs=all_defs, step_counter=step_counter)
        searcher._thm_idx = max_thm_idx
        for thm in existing_thm_rows:
            thm_name = str(thm["name"])
            if thm_name.startswith("MG.H."):
                continue
            parsed = parse_nat_equality(thm["type_ast"])
            if parsed is None:
                continue
            num_vars, lhs, rhs = parsed
            searcher.register_lemma(
                EquationalLemma(
                    name=thm_name,
                    num_vars=num_vars,
                    lhs=lhs,
                    rhs=rhs,
                    type_ast=thm["type_ast"],
                    decl_id=int(thm["decl_id"]),
                )
            )

        proved_theorems = searcher.prove_conjectures(selected, max_passes=3) if selected else []
        proof_attempts = len(selected)
        proof_hits = len(proved_theorems)
        hit_rate = float(proof_hits / proof_attempts) if proof_attempts > 0 else 0.0
        failed_conjecture_asts: list[Term] = [
            c["type_ast"] for c in selected if c.get("status") != "proved"
        ]

        open_remaining = int(
            db._conn.execute("SELECT COUNT(*) FROM conjectures WHERE status = 'open'").fetchone()[0]
        )

        return {
            "generation": generation,
            "new_defs": [
                {
                    "name": d.name,
                    "arity": d.arity,
                    "decl_id": d.decl_id,
                    "type_ast": d.type_ast,
                    "value_ast": d.value_ast,
                }
                for d in new_defs
            ],
            "proved_theorems": proved_theorems,
            "proof_attempts": proof_attempts,
            "proof_hits": proof_hits,
            "hit_rate": hit_rate,
            "refuted_conjecture_asts": refuted_conjecture_asts,
            "failed_conjecture_asts": failed_conjecture_asts,
            "open_remaining": open_remaining,
        }

    def run_search(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        seed: int = 42,
        max_defs: int = 8,
        max_conjectures: int = 120,
        max_proof_passes: int = 3,
    ) -> dict[str, Any]:
        """Run a complete deterministic non-learning search cycle on Foundation-2."""
        t0 = time.perf_counter()
        rng = random.Random(seed)
        step_counter = [0]

        synthesizer = DefinitionSynthesizer(client, db, rng=rng, step_counter=step_counter)
        discovered_defs = synthesizer.synthesize(max_defs=max_defs)

        conj_gen = ConjectureGenerator(client, db, rng=rng, step_counter=step_counter)
        conjectures = conj_gen.generate(discovered_defs, max_conjectures=max_conjectures)

        searcher = ProofSearcher(client, db, defs=discovered_defs, step_counter=step_counter)
        helpers_committed = searcher.ensure_helpers()
        proved_theorems = searcher.prove_conjectures(conjectures, max_passes=max_proof_passes)

        refuted_conjectures = [c for c in conjectures if c["status"] == "refuted"]
        open_conjectures = [c for c in conjectures if c["status"] == "open"]
        elapsed = time.perf_counter() - t0

        return {
            "seed": seed,
            "discovered_defs": [
                {
                    "name": d.name,
                    "arity": d.arity,
                    "decl_id": d.decl_id,
                    "type_ast": d.type_ast,
                    "value_ast": d.value_ast,
                }
                for d in discovered_defs
            ],
            "proved_theorems": proved_theorems,
            "refuted_conjectures": refuted_conjectures,
            "open_conjectures": open_conjectures,
            "stats": {
                "num_defs": len(discovered_defs),
                "num_conjectures": len(conjectures),
                "num_refuted": len(refuted_conjectures),
                "num_proved": len(proved_theorems),
                "num_open": len(open_conjectures),
                "helpers_committed": helpers_committed,
                "elapsed_sec": round(elapsed, 4),
            },
        }
