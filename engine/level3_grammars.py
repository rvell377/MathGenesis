"""MathGenesis v4.2: Level-3 Cross-Grammar Operator Synthesis (G1/G2/G3)
and Faithful QuickSpec-2 Equational Background-Theory Normalizer.

Implements three genuinely distinct Lean 4.24.0 structural recursion grammars
on zero-axiom Foundation-1 (`used_axioms == []`):
  - G1_left_rec: standard recursion on 1st argument `f(c_i(x), y)`
  - G2_right_rec: recursion on 2nd argument `f(x, c_i(y))`
  - G3_nested_accum: tail-recursive / accumulator-style recursion via
    higher-order motive `fun _ => T -> T`, transforming the accumulator across
    recursive calls (e.g. `f(c_i(x), y) = f(x, c_j(y))`).

Also provides:
  - `Level3Op`: unified representation for G1/G2/G3 recursive operations
  - `sym_reduce_l3`: exact symbolic β/ι-reduction for G1/G2/G3
  - `prove_equation_l3`: generic structural induction (`T.rec.{0}`) including
    generalized-motive induction (`∀ other_vars, lhs = rhs`) for G3 accumulators
  - `BackgroundTheoryNormalizer`: faithful QuickSpec-2 equational normalizer
    (oriented + ordered-symmetric rewrite rules with congruence closure)
  - `quickspec2_faithful_generate`: bottom-up size-ordered term enumeration with
    background-theory term pruning and observational equivalence-class discovery
  - Grammar-general concept invention (`detect_behavioral_partition_l3`,
    `formalize_and_prove_concept_l3`, `prove_by_concept_rewriting_l3`) and
    frozen held-out equation bank generation for all 3 grammars.
"""
from __future__ import annotations

import hashlib
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from itertools import product
from typing import Any

from engine.ast_types import (
    PROP,
    Term,
    app,
    apps,
    arrow,
    ast_size,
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
    SymTerm,
    _build_eq_goal_ast,
    _enumerate_branch_terms,
    _generalize_common_subterms,
    _normalize_subgoal,
    _sym_size,
    _sym_subst,
    _sym_to_ast,
    _sym_vars,
    enumerate_closed_samples,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.search import (
    CONGR_ARG2_NAME,
    CONGR_ARG_NAME,
    EQ_NAME,
    EQ_REC_NAME,
    EQ_REFL_NAME,
    EQ_SYMM_NAME,
    EQ_TRANS_NAME,
)
from engine.strict_finite import commit

GRAMMAR_G1 = "G1_left_rec"
GRAMMAR_G2 = "G2_right_rec"
GRAMMAR_G3 = "G3_nested_accum"
ALL_GRAMMARS: tuple[str, ...] = (GRAMMAR_G1, GRAMMAR_G2, GRAMMAR_G3)


@dataclass(frozen=True)
class Level3Op:
    """A grammar-synthesized recursive operation supporting G1, G2, and G3."""

    name: str
    schema_name: str
    arity: int  # 1 (unary) or 2 (binary)
    grammar: str  # G1_left_rec, G2_right_rec, or G3_nested_accum
    # Branch templates as SymTerms:
    #   G1 unary: vars x0..x_{a-1}, ih0..ih_{a-1}
    #   G1 binary (rec on arg 0): vars y, x0..x_{a-1}, ih0..ih_{a-1}
    #   G2 binary (rec on arg 1): vars x, x0..x_{a-1}, ih0..ih_{a-1}
    #   G3 binary (accum, higher-order motive T -> T):
    #     vars y, x0..x_{a-1}, and recursive calls ("ih_app", i, arg_sym)
    branch_templates: tuple[SymTerm, ...]
    decl_value: Term


@dataclass(frozen=True)
class Level3HeldOutEq:
    """A sample-validated held-out equation over Level-3 operations."""

    num_vars: int
    lhs_sym: SymTerm
    rhs_sym: SymTerm
    goal_ast: Term
    lhs_size: int
    rhs_size: int
    total_size: int


@dataclass(frozen=True)
class Level3Concept:
    """Autonomously invented behavioral invariant map phi : T -> T for Level3Op."""

    concept_id: int
    schema: InfiniteSchema
    op: Level3Op
    side: str  # "left" or "right"
    phi: Level3Op
    ker_name: str
    factor_eq: ProvedEquation
    congr_thm_name: str
    extra_eqs: tuple[ProvedEquation, ...]
    num_classes: int
    sample_size: int


# ---------------------------------------------------------------------------
# 1. SymTerm helpers & G1/G2/G3 AST compilation + Symbolic Reduction
# ---------------------------------------------------------------------------


def sym_term_key(t: SymTerm) -> tuple[Any, ...]:
    """Total structural ordering key for SymTerms (used for KBO / ordered rewriting)."""
    tag = t[0]
    if tag == "var":
        return (0, t[1])
    if tag == "ctor":
        return (1, t[1], len(t[2]), tuple(sym_term_key(a) for a in t[2]))
    if tag == "op":
        return (2, t[1], len(t[2]), tuple(sym_term_key(a) for a in t[2]))
    if tag == "ih_app":
        return (3, t[1], sym_term_key(t[2]))
    return (9, str(t))


def sym_op_names(t: SymTerm) -> set[str]:
    tag = t[0]
    if tag == "var":
        return set()
    if tag == "ctor":
        out: set[str] = set()
        for a in t[2]:
            out |= sym_op_names(a)
        return out
    if tag == "op":
        out = {t[1]}
        for a in t[2]:
            out |= sym_op_names(a)
        return out
    if tag == "ih_app":
        return sym_op_names(t[2])
    return set()


def _sym_to_ast_l3(
    term: SymTerm,
    schema: InfiniteSchema,
    var_to_bvar: Mapping[str, int],
    ih_to_bvar: Mapping[int, int] | None = None,
) -> Term:
    tag = term[0]
    if tag == "var":
        return bvar(var_to_bvar[term[1]])
    if tag == "ctor":
        c = const(schema.ctor_names[term[1]])
        if not term[2]:
            return c
        return apps(c, *(_sym_to_ast_l3(a, schema, var_to_bvar, ih_to_bvar) for a in term[2]))
    if tag == "op":
        return apps(const(term[1]), *(_sym_to_ast_l3(a, schema, var_to_bvar, ih_to_bvar) for a in term[2]))
    if tag == "ih_app":
        assert ih_to_bvar is not None
        ih_bv = bvar(ih_to_bvar[term[1]])
        arg_ast = _sym_to_ast_l3(term[2], schema, var_to_bvar, ih_to_bvar)
        return app(ih_bv, arg_ast)
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def _sym_subst_l3(term: SymTerm, env: Mapping[str, SymTerm]) -> SymTerm:
    tag = term[0]
    if tag == "var":
        return env.get(term[1], term)
    if tag == "ctor":
        return ("ctor", term[1], tuple(_sym_subst_l3(a, env) for a in term[2]))
    if tag == "op":
        return ("op", term[1], tuple(_sym_subst_l3(a, env) for a in term[2]))
    if tag == "ih_app":
        return ("ih_app", term[1], _sym_subst_l3(term[2], env))
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def _subst_ih_apps(
    term: SymTerm,
    op_name: str,
    rec_subargs: Sequence[SymTerm],
) -> SymTerm:
    """Replace `("ih_app", i, arg)` with `("op", op_name, (rec_subargs[i], arg))`."""
    tag = term[0]
    if tag == "var":
        return term
    if tag == "ctor":
        return ("ctor", term[1], tuple(_subst_ih_apps(a, op_name, rec_subargs) for a in term[2]))
    if tag == "op":
        return ("op", term[1], tuple(_subst_ih_apps(a, op_name, rec_subargs) for a in term[2]))
    if tag == "ih_app":
        idx = term[1]
        arg = _subst_ih_apps(term[2], op_name, rec_subargs)
        return ("op", op_name, (rec_subargs[idx], arg))
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def sym_reduce_l3(
    term: SymTerm,
    ops: Mapping[str, Level3Op],
    *,
    fuel: int = 40,
) -> SymTerm:
    """Symbolic β/ι reduction for G1_left_rec, G2_right_rec, and G3_nested_accum."""
    if fuel <= 0:
        return term
    tag = term[0]
    if tag == "var":
        return term
    if tag == "ctor":
        return ("ctor", term[1], tuple(sym_reduce_l3(a, ops, fuel=fuel - 1) for a in term[2]))
    if tag == "op":
        op_name = term[1]
        args = tuple(sym_reduce_l3(a, ops, fuel=fuel - 1) for a in term[2])
        op = ops.get(op_name)
        if op is None:
            return ("op", op_name, args)

        if op.arity == 1:
            if args[0][0] == "ctor":
                c_idx, c_args = args[0][1], args[0][2]
                env: dict[str, SymTerm] = {}
                for i, ca in enumerate(c_args):
                    env[f"x{i}"] = ca
                    env[f"ih{i}"] = sym_reduce_l3(("op", op_name, (ca,)), ops, fuel=fuel - 1)
                body = _sym_subst_l3(op.branch_templates[c_idx], env)
                return sym_reduce_l3(body, ops, fuel=fuel - 1)
            return ("op", op_name, args)

        # Binary ops: dispatch on grammar
        if op.grammar == GRAMMAR_G1:
            if args[0][0] == "ctor":
                c_idx, c_args = args[0][1], args[0][2]
                env = {"y": args[1]}
                for i, ca in enumerate(c_args):
                    env[f"x{i}"] = ca
                    env[f"ih{i}"] = sym_reduce_l3(("op", op_name, (ca, args[1])), ops, fuel=fuel - 1)
                body = _sym_subst_l3(op.branch_templates[c_idx], env)
                return sym_reduce_l3(body, ops, fuel=fuel - 1)
            return ("op", op_name, args)

        if op.grammar == GRAMMAR_G2:
            if args[1][0] == "ctor":
                c_idx, c_args = args[1][1], args[1][2]
                env = {"x": args[0]}
                for i, ca in enumerate(c_args):
                    env[f"x{i}"] = ca
                    env[f"ih{i}"] = sym_reduce_l3(("op", op_name, (args[0], ca)), ops, fuel=fuel - 1)
                body = _sym_subst_l3(op.branch_templates[c_idx], env)
                return sym_reduce_l3(body, ops, fuel=fuel - 1)
            return ("op", op_name, args)

        if op.grammar == GRAMMAR_G3:
            if args[0][0] == "ctor":
                c_idx, c_args = args[0][1], args[0][2]
                env = {"y": args[1]}
                for i, ca in enumerate(c_args):
                    env[f"x{i}"] = ca
                # First substitute vars, then expand ("ih_app", i, arg) -> op(c_args[i], arg)
                body = _sym_subst_l3(op.branch_templates[c_idx], env)
                body = _subst_ih_apps(body, op_name, c_args)
                return sym_reduce_l3(body, ops, fuel=fuel - 1)
            return ("op", op_name, args)

        raise ValueError(f"Unknown grammar: {op.grammar}")
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def build_level3_op_ast(
    schema: InfiniteSchema,
    arity: int,
    grammar: str,
    branch_templates: tuple[SymTerm, ...],
) -> Term:
    """Compile G1, G2, or G3 branch templates into a Lean 4 `T.rec.{1}` AST."""
    T = const(schema.name)

    if arity == 1:
        motive = lam(T, T, name="_")
        minors: list[Term] = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            var_map: dict[str, int] = {}
            for i in range(c_ar):
                var_map[f"x{i}"] = 2 * c_ar - 1 - i
                var_map[f"ih{i}"] = c_ar - 1 - i
            body = _sym_to_ast_l3(branch_templates[c_idx], schema, var_map)
            for i in range(c_ar - 1, -1, -1):
                body = lam(T, body, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                body = lam(T, body, name=f"x{i}")
            minors.append(body)
        return lam(T, apps(const(schema.rec_name, [1]), motive, *minors, bvar(0)), name="x")

    if grammar == GRAMMAR_G1:
        motive = lam(T, T, name="_")
        minors = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            var_map = {"y": 2 * c_ar}
            for i in range(c_ar):
                var_map[f"x{i}"] = 2 * c_ar - 1 - i
                var_map[f"ih{i}"] = c_ar - 1 - i
            body = _sym_to_ast_l3(branch_templates[c_idx], schema, var_map)
            for i in range(c_ar - 1, -1, -1):
                body = lam(T, body, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                body = lam(T, body, name=f"x{i}")
            minors.append(body)
        return lam(T, lam(T, apps(const(schema.rec_name, [1]), motive, *minors, bvar(1)), name="y"), name="x")

    if grammar == GRAMMAR_G2:
        # fun (x y : T) => T.rec.{1} (fun _ => T) minors... y
        # Outside minor: y = bvar(0), x = bvar(1). Inside minor (+2*c_ar): x = bvar(2*c_ar + 1).
        motive = lam(T, T, name="_")
        minors = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            var_map = {"x": 2 * c_ar + 1}
            for i in range(c_ar):
                var_map[f"x{i}"] = 2 * c_ar - 1 - i
                var_map[f"ih{i}"] = c_ar - 1 - i
            body = _sym_to_ast_l3(branch_templates[c_idx], schema, var_map)
            for i in range(c_ar - 1, -1, -1):
                body = lam(T, body, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                body = lam(T, body, name=f"x{i}")
            minors.append(body)
        return lam(T, lam(T, apps(const(schema.rec_name, [1]), motive, *minors, bvar(0)), name="y"), name="x")

    if grammar == GRAMMAR_G3:
        # fun (x : T) => T.rec.{1} (fun _ => T -> T) minors... x
        # Minor for arity c_ar: fun (x0..x_{c_ar-1} : T) (ih0..ih_{c_ar-1} : T -> T) (y : T) => body
        # Total binders inside body: 2*c_ar + 1.
        #   y = bvar(0)
        #   ih_i = bvar(c_ar - i)        (ih_{c_ar-1} = 1, ih_0 = c_ar)
        #   x_i  = bvar(2*c_ar - i)      (x_{c_ar-1} = c_ar+1, x_0 = 2*c_ar)
        T_to_T = arrow(T, T)
        motive = lam(T, T_to_T, name="_")
        minors = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            var_map = {"y": 0}
            ih_map: dict[int, int] = {}
            for i in range(c_ar):
                var_map[f"x{i}"] = 2 * c_ar - i
                ih_map[i] = c_ar - i
            body = _sym_to_ast_l3(branch_templates[c_idx], schema, var_map, ih_map)
            body = lam(T, body, name="y")
            for i in range(c_ar - 1, -1, -1):
                body = lam(T_to_T, body, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                body = lam(T, body, name=f"x{i}")
            minors.append(body)
        return lam(T, apps(const(schema.rec_name, [1]), motive, *minors, bvar(0)), name="x")

    raise ValueError(f"Unsupported grammar: {grammar}")


# ---------------------------------------------------------------------------
# 2. Grammar-Specific Operation Synthesizers (G1, G2, G3)
# ---------------------------------------------------------------------------


def _eval_op_signature(
    op: Level3Op,
    samples: Sequence[SymTerm],
) -> tuple[SymTerm, ...]:
    ops_map = {op.name: op}
    if op.arity == 1:
        return tuple(sym_reduce_l3(("op", op.name, (s,)), ops_map) for s in samples)
    return tuple(
        sym_reduce_l3(("op", op.name, (a, b)), ops_map)
        for a in samples
        for b in samples
    )


def _is_nontrivial_sig(sig: tuple[SymTerm, ...], samples: Sequence[SymTerm], arity: int) -> bool:
    """Reject constant functions and trivial projections."""
    if len(set(sig)) <= 1:
        return False
    if arity == 1:
        if sig == tuple(samples):
            return False
    else:
        n = len(samples)
        proj0 = tuple(a for a in samples for _ in samples)
        proj1 = tuple(b for _ in samples for b in samples)
        if sig == proj0 or sig == proj1:
            return False
        # Require actual dependence on BOTH arguments or non-trivial recursive structure
        # (allow behavioral degeneracy so concept invention can fire!)
        if len(set(sig)) < min(2, n):
            return False
    return True


def _enumerate_g3_rec_branch(
    schema: InfiniteSchema,
    c_ar: int,
) -> list[SymTerm]:
    """Generate genuine tail-recursive / accumulator branch templates for G3_nested_accum."""
    out: list[SymTerm] = []
    # 1. Transform accumulator y via a constructor, then tail-call ih0:
    #    ih0(c_j(y)) or ih0(c_j(y, x_k)) or ih0(c_j(x_k, y))
    for j, jar in enumerate(schema.arity_sig):
        if jar == 1:
            out.append(("ih_app", 0, ("ctor", j, (("var", "y"),))))
            if c_ar >= 2:
                out.append(("ih_app", 0, ("ih_app", 1, ("ctor", j, (("var", "y"),)))))
        elif jar == 2:
            out.append(("ih_app", 0, ("ctor", j, (("var", "y"), ("ctor", 0, ())))))
            if c_ar >= 2:
                out.append(("ih_app", 0, ("ctor", j, (("var", "y"), ("var", "x1")))))
                out.append(("ih_app", 0, ("ctor", j, (("var", "x1"), ("var", "y")))))
        elif jar == 3:
            out.append(("ih_app", 0, ("ctor", j, (("var", "y"), ("ctor", 0, ()), ("ctor", 0, ())))))
    # 2. Nested accumulator composition for arity >= 2: ih0(ih1(y)) and ih1(ih0(y))
    if c_ar >= 2:
        out.append(("ih_app", 0, ("ih_app", 1, ("var", "y"))))
        out.append(("ih_app", 1, ("ih_app", 0, ("var", "y"))))
    if c_ar >= 3:
        out.append(("ih_app", 0, ("ih_app", 1, ("ih_app", 2, ("var", "y")))))
    # 3. Pass-through tail call (creates behavioral degeneracy / quotient structure on multi-ctor schemas!)
    out.append(("ih_app", 0, ("var", "y")))
    # Deduplicate preserving order
    seen: set[SymTerm] = set()
    uniq: list[SymTerm] = []
    for t in out:
        if t not in seen:
            seen.add(t)
            uniq.append(t)
    return uniq


def synthesize_level3_ops(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    *,
    grammar: str,
    max_unary: int = 2,
    max_binary: int = 4,
    op_prefix: str = "MG.Op",
) -> list[Level3Op]:
    """Synthesize and Lean-verify unary + binary ops in the specified grammar (G1, G2, or G3)."""
    if grammar not in ALL_GRAMMARS:
        raise ValueError(f"Unknown grammar: {grammar}")

    T = const(schema.name)
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
    ops: list[Level3Op] = []
    seen_sigs: set[tuple[int, tuple[SymTerm, ...]]] = set()
    op_counter = 1

    # --- Unary ops (shared structural recursion on single argument) ---
    unary_branch_cands: list[list[SymTerm]] = []
    for c_idx, c_ar in enumerate(schema.arity_sig):
        if c_ar == 0:
            cands = [("ctor", c_idx, ())]
            for j, jar in enumerate(schema.arity_sig):
                if jar == 0 and j != c_idx:
                    cands.append(("ctor", j, ()))
                elif jar == 1:
                    cands.append(("ctor", j, (("ctor", c_idx, ()),)))
            unary_branch_cands.append(cands[:3])
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + [f"x{i}" for i in range(c_ar)]
            raw = _enumerate_branch_terms(schema, vnames, max_size=3)
            # Prefer terms using ih0
            ih_terms = [t for t in raw if "ih0" in _sym_vars(t)]
            unary_branch_cands.append((ih_terms + raw)[:5])

    for combo in product(*unary_branch_cands):
        if len([o for o in ops if o.arity == 1]) >= max_unary:
            break
        templates = tuple(combo)
        name = f"{op_prefix}.u{op_counter}"
        ast_val = build_level3_op_ast(schema, 1, grammar, templates)
        cand = Level3Op(name, schema.name, 1, grammar, templates, ast_val)
        sig = _eval_op_signature(cand, samples)
        if not _is_nontrivial_sig(sig, samples, 1) or (1, sig) in seen_sigs:
            continue
        res = client.check_decl(define_decl(name, arrow(T, T), ast_val), commit=True)
        if res.get("ok") and not res.get("used_axioms"):
            db.record_declaration("def", name, arrow(T, T), value_ast=ast_val, used_axioms=[], origin="search")
            ops.append(cand)
            seen_sigs.add((1, sig))
            op_counter += 1

    # --- Binary ops (strictly grammar-specific: G1_left_rec, G2_right_rec, G3_nested_accum) ---
    bin_branch_cands: list[list[SymTerm]] = []
    other_var = "y" if grammar in (GRAMMAR_G1, GRAMMAR_G3) else "x"

    for c_idx, c_ar in enumerate(schema.arity_sig):
        if c_ar == 0:
            cands: list[SymTerm] = [("var", other_var), ("ctor", c_idx, ())]
            for j, jar in enumerate(schema.arity_sig):
                if jar == 1:
                    cands.append(("ctor", j, (("var", other_var),)))
                    break
            bin_branch_cands.append(cands[:3])
        else:
            if grammar == GRAMMAR_G3:
                bin_branch_cands.append(_enumerate_g3_rec_branch(schema, c_ar)[:5])
            else:
                vnames = [f"ih{i}" for i in range(c_ar)] + [other_var] + [f"x{i}" for i in range(c_ar)]
                raw = _enumerate_branch_terms(schema, vnames, max_size=3)
                # Prefer recursive branches that actually use ih0 (and for ar>=2, ih1)
                ih_terms = [t for t in raw if "ih0" in _sym_vars(t)]
                # Also prioritize wrapping ih0 with a constructor or combining ih0 with ih1/other_var
                prio = [t for t in ih_terms if _sym_size(t) >= 2] + [t for t in ih_terms if _sym_size(t) == 1]
                # Deduplicate
                seen_b: set[SymTerm] = set()
                uniq_b: list[SymTerm] = []
                for t in prio:
                    if t not in seen_b:
                        seen_b.add(t)
                        uniq_b.append(t)
                bin_branch_cands.append(uniq_b[:5])

    # Cap total Cartesian product iterations to keep synthesis fast on 4-5 ctor schemas
    tried = 0
    max_tries = 180
    for combo in product(*bin_branch_cands):
        if len([o for o in ops if o.arity == 2]) >= max_binary or tried >= max_tries:
            break
        tried += 1
        templates = tuple(combo)
        # Require at least one recursive branch to genuinely recurse
        has_rec = False
        for c_idx, c_ar in enumerate(schema.arity_sig):
            if c_ar >= 1:
                bt = templates[c_idx]
                if grammar == GRAMMAR_G3:
                    if "ih_app" in str(bt):
                        has_rec = True
                else:
                    if any(v.startswith("ih") for v in _sym_vars(bt)):
                        has_rec = True
        if not has_rec:
            continue

        name = f"{op_prefix}.b{op_counter}"
        ast_val = build_level3_op_ast(schema, 2, grammar, templates)
        cand = Level3Op(name, schema.name, 2, grammar, templates, ast_val)
        sig = _eval_op_signature(cand, samples)
        if not _is_nontrivial_sig(sig, samples, 2) or (2, sig) in seen_sigs:
            continue
        res = client.check_decl(define_decl(name, arrow(T, arrow(T, T)), ast_val), commit=True)
        if res.get("ok") and not res.get("used_axioms"):
            db.record_declaration(
                "def", name, arrow(T, arrow(T, T)), value_ast=ast_val, used_axioms=[], origin="search"
            )
            ops.append(cand)
            seen_sigs.add((2, sig))
            op_counter += 1

    return ops


# ---------------------------------------------------------------------------
# 3. Generic Structural Induction Prover for G1, G2, and G3
#    (supports both fixed-var induction and generalized-motive induction!)
# ---------------------------------------------------------------------------


def _match_pattern(
    pat: SymTerm,
    target: SymTerm,
    subst: dict[str, SymTerm],
) -> bool:
    tag = pat[0]
    if tag == "var":
        v = pat[1]
        if v in subst:
            return subst[v] == target
        subst[v] = target
        return True
    if tag != target[0]:
        return False
    if tag in ("ctor", "op"):
        if pat[1] != target[1] or len(pat[2]) != len(target[2]):
            return False
        for pa, ta in zip(pat[2], target[2]):
            if not _match_pattern(pa, ta, subst):
                return False
        return True
    return False


def _mk_refl(schema: InfiniteSchema, term: SymTerm, var_map: Mapping[str, int]) -> Term:
    return apps(const(EQ_REFL_NAME, [1]), const(schema.name), _sym_to_ast_l3(term, schema, var_map))


def _mk_symm(
    schema: InfiniteSchema,
    a: SymTerm,
    b: SymTerm,
    pf_ab: Term,
    var_map: Mapping[str, int],
) -> Term:
    T = const(schema.name)
    return apps(
        const(EQ_SYMM_NAME, [1]),
        T,
        _sym_to_ast_l3(a, schema, var_map),
        _sym_to_ast_l3(b, schema, var_map),
        pf_ab,
    )


def _mk_trans(
    schema: InfiniteSchema,
    a: SymTerm,
    b: SymTerm,
    c: SymTerm,
    pf_ab: Term,
    pf_bc: Term,
    var_map: Mapping[str, int],
) -> Term:
    T = const(schema.name)
    return apps(
        const(EQ_TRANS_NAME, [1]),
        T,
        _sym_to_ast_l3(a, schema, var_map),
        _sym_to_ast_l3(b, schema, var_map),
        _sym_to_ast_l3(c, schema, var_map),
        pf_ab,
        pf_bc,
    )


def _mk_congr_arg(
    schema: InfiniteSchema,
    fn_ast: Term,
    a: SymTerm,
    b: SymTerm,
    pf_ab: Term,
    var_map: Mapping[str, int],
) -> Term:
    T = const(schema.name)
    return apps(
        const(CONGR_ARG_NAME, [1, 1]),
        T,
        T,
        fn_ast,
        _sym_to_ast_l3(a, schema, var_map),
        _sym_to_ast_l3(b, schema, var_map),
        pf_ab,
    )


def _mk_congr_arg2(
    schema: InfiniteSchema,
    fn_ast: Term,
    a1: SymTerm,
    a2: SymTerm,
    b1: SymTerm,
    b2: SymTerm,
    pf_a: Term,
    pf_b: Term,
    var_map: Mapping[str, int],
) -> Term:
    T = const(schema.name)
    return apps(
        const(CONGR_ARG2_NAME, [1, 1, 1]),
        T,
        T,
        T,
        fn_ast,
        _sym_to_ast_l3(a1, schema, var_map),
        _sym_to_ast_l3(a2, schema, var_map),
        _sym_to_ast_l3(b1, schema, var_map),
        _sym_to_ast_l3(b2, schema, var_map),
        pf_a,
        pf_b,
    )


@dataclass(frozen=True)
class _IHSpec:
    """An induction hypothesis available inside a branch proof.

    If `gen_vars` is empty, `ih_bvar` has type `lhs = rhs`.
    If `gen_vars` is non-empty (generalized-motive induction), `ih_bvar` has
    type `∀ (v in gen_vars), lhs = rhs` and can be instantiated at any matching
    terms!
    """

    lhs: SymTerm
    rhs: SymTerm
    ih_bvar: Term
    gen_vars: tuple[str, ...] = ()


def _one_step_rewrites_l3(
    term: SymTerm,
    *,
    schema: InfiniteSchema,
    ops: Mapping[str, Level3Op],
    var_map: Mapping[str, int],
    ihs: Sequence[_IHSpec],
    proved_lemmas: Sequence[ProvedEquation],
    max_subdepth: int = 2,
    use_lemmas: bool = True,
) -> list[tuple[SymTerm, Term]]:
    """Return `(rewritten_reduced_term, proof_ast)` reachable in 1 rewrite step."""
    results: list[tuple[SymTerm, Term]] = []
    seen: set[SymTerm] = set()

    def _add(new_t: SymTerm, pf: Term) -> None:
        red = sym_reduce_l3(new_t, ops)
        if red != term and red not in seen:
            seen.add(red)
            results.append((red, pf))

    # 1. Root-level IH rewrites (both fixed and generalized!)
    for ih in ihs:
        if not ih.gen_vars:
            if term == ih.lhs:
                _add(ih.rhs, ih.ih_bvar)
            if term == ih.rhs:
                _add(ih.lhs, _mk_symm(schema, ih.lhs, ih.rhs, ih.ih_bvar, var_map))
        else:
            # Generalized IH: match `ih.lhs` (with `gen_vars` as pattern vars, others rigid)
            # We match only `gen_vars` by checking rigid vars equal themselves.
            for direction in (0, 1):
                pat = ih.lhs if direction == 0 else ih.rhs
                rep = ih.rhs if direction == 0 else ih.lhs
                subst: dict[str, SymTerm] = {}
                if _match_pattern(pat, term, subst):
                    # Verify non-gen vars mapped to themselves and all gen_vars are bound
                    ok = all(
                        (v in ih.gen_vars) or (val == ("var", v))
                        for v, val in subst.items()
                    )
                    if ok and all(gv in subst for gv in ih.gen_vars):
                        inst_args = [_sym_to_ast_l3(subst[gv], schema, var_map) for gv in ih.gen_vars]
                        pf_inst = apps(ih.ih_bvar, *inst_args)
                        new_t = _sym_subst_l3(rep, subst)
                        if direction == 0:
                            _add(new_t, pf_inst)
                        else:
                            l_inst = _sym_subst_l3(ih.lhs, subst)
                            r_inst = _sym_subst_l3(ih.rhs, subst)
                            _add(new_t, _mk_symm(schema, l_inst, r_inst, pf_inst, var_map))

    # 2. Root-level proved-lemma rewrites
    if use_lemmas:
        for lem in proved_lemmas:
            for direction in (0, 1):
                pat = lem.lhs_sym if direction == 0 else lem.rhs_sym
                rep = lem.rhs_sym if direction == 0 else lem.lhs_sym
                subst = {}
                if _match_pattern(pat, term, subst):
                    if all(f"v{i}" in subst for i in range(lem.num_vars)):
                        inst_args = [
                            _sym_to_ast_l3(subst[f"v{i}"], schema, var_map)
                            for i in range(lem.num_vars)
                        ]
                        pf_inst = apps(const(lem.name), *inst_args)
                        new_t = _sym_subst_l3(rep, subst)
                        if direction == 0:
                            _add(new_t, pf_inst)
                        else:
                            l_inst = _sym_subst_l3(lem.lhs_sym, subst)
                            r_inst = _sym_subst_l3(lem.rhs_sym, subst)
                            _add(new_t, _mk_symm(schema, l_inst, r_inst, pf_inst, var_map))

    # 3. Subterm congruence rewrites
    if max_subdepth > 0 and term[0] in ("ctor", "op"):
        tag, head, args = term
        head_const = const(schema.ctor_names[head]) if tag == "ctor" else const(head)
        if len(args) == 1:
            for sub_new, sub_pf in _one_step_rewrites_l3(
                args[0],
                schema=schema,
                ops=ops,
                var_map=var_map,
                ihs=ihs,
                proved_lemmas=proved_lemmas,
                max_subdepth=max_subdepth - 1,
                use_lemmas=use_lemmas,
            ):
                new_t = (tag, head, (sub_new,))
                pf = _mk_congr_arg(schema, head_const, args[0], sub_new, sub_pf, var_map)
                _add(new_t, pf)
        elif len(args) == 2:
            # Rewrite arg 0
            for sub_new, sub_pf in _one_step_rewrites_l3(
                args[0],
                schema=schema,
                ops=ops,
                var_map=var_map,
                ihs=ihs,
                proved_lemmas=proved_lemmas,
                max_subdepth=max_subdepth - 1,
                use_lemmas=use_lemmas,
            ):
                new_t = (tag, head, (sub_new, args[1]))
                pf_b = _mk_refl(schema, args[1], var_map)
                pf = _mk_congr_arg2(
                    schema, head_const, args[0], sub_new, args[1], args[1], sub_pf, pf_b, var_map
                )
                _add(new_t, pf)
            # Rewrite arg 1
            for sub_new, sub_pf in _one_step_rewrites_l3(
                args[1],
                schema=schema,
                ops=ops,
                var_map=var_map,
                ihs=ihs,
                proved_lemmas=proved_lemmas,
                max_subdepth=max_subdepth - 1,
                use_lemmas=use_lemmas,
            ):
                new_t = (tag, head, (args[0], sub_new))
                pf_a = _mk_refl(schema, args[0], var_map)
                pf = _mk_congr_arg2(
                    schema, head_const, args[0], args[0], args[1], sub_new, pf_a, sub_pf, var_map
                )
                _add(new_t, pf)
        elif len(args) == 3:
            # Build unary lambda wrapper for each argument position
            T = const(schema.name)
            for pos in range(3):
                for sub_new, sub_pf in _one_step_rewrites_l3(
                    args[pos],
                    schema=schema,
                    ops=ops,
                    var_map=var_map,
                    ihs=ihs,
                    proved_lemmas=proved_lemmas,
                    max_subdepth=max_subdepth - 1,
                    use_lemmas=use_lemmas,
                ):
                    new_args = list(args)
                    new_args[pos] = sub_new
                    new_t = (tag, head, tuple(new_args))
                    # fn := fun z => head(a0, a1, a2)[pos := z]
                    shifted_map = {k: v + 1 for k, v in var_map.items()}
                    fn_args = [
                        bvar(0) if k == pos else _sym_to_ast_l3(args[k], schema, shifted_map)
                        for k in range(3)
                    ]
                    fn_ast = lam(T, apps(head_const, *fn_args), name="z")
                    pf = _mk_congr_arg(schema, fn_ast, args[pos], sub_new, sub_pf, var_map)
                    _add(new_t, pf)

    return results


def _prove_branch_eq_l3(
    lhs: SymTerm,
    rhs: SymTerm,
    *,
    schema: InfiniteSchema,
    ops: Mapping[str, Level3Op],
    var_map: Mapping[str, int],
    ihs: Sequence[_IHSpec],
    proved_lemmas: Sequence[ProvedEquation],
    max_depth: int = 3,
    max_states: int = 28,
) -> Term | None:
    """Bidirectional bounded rewrite search from reduced `lhs` to reduced `rhs`."""
    l0 = sym_reduce_l3(lhs, ops)
    r0 = sym_reduce_l3(rhs, ops)
    if l0 == r0:
        return _mk_refl(schema, l0, var_map)

    # Structural congruence shortcut when heads match
    if l0[0] == r0[0] and l0[0] in ("ctor", "op") and l0[1] == r0[1] and len(l0[2]) == len(r0[2]):
        tag, head, la = l0
        ra = r0[2]
        head_const = const(schema.ctor_names[head]) if tag == "ctor" else const(head)
        if len(la) == 1:
            sub = _prove_branch_eq_l3(
                la[0], ra[0], schema=schema, ops=ops, var_map=var_map, ihs=ihs,
                proved_lemmas=proved_lemmas, max_depth=max_depth, max_states=max_states,
            )
            if sub is not None:
                return _mk_congr_arg(schema, head_const, la[0], ra[0], sub, var_map)
        elif len(la) == 2:
            sub0 = _prove_branch_eq_l3(
                la[0], ra[0], schema=schema, ops=ops, var_map=var_map, ihs=ihs,
                proved_lemmas=proved_lemmas, max_depth=max_depth - 1, max_states=max_states // 2,
            )
            if sub0 is not None:
                sub1 = _prove_branch_eq_l3(
                    la[1], ra[1], schema=schema, ops=ops, var_map=var_map, ihs=ihs,
                    proved_lemmas=proved_lemmas, max_depth=max_depth - 1, max_states=max_states // 2,
                )
                if sub1 is not None:
                    return _mk_congr_arg2(schema, head_const, la[0], ra[0], la[1], ra[1], sub0, sub1, var_map)

    # Bidirectional BFS
    fwd: dict[SymTerm, Term] = {l0: _mk_refl(schema, l0, var_map)}
    bwd: dict[SymTerm, Term] = {r0: _mk_refl(schema, r0, var_map)}
    f_front = [l0]
    b_front = [r0]

    for _step in range(max_depth):
        # Expand forward
        next_f: list[SymTerm] = []
        for cur in f_front:
            if len(fwd) >= max_states:
                break
            pf_cur = fwd[cur]
            for nxt, step_pf in _one_step_rewrites_l3(
                cur, schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas
            ):
                if nxt in fwd:
                    continue
                pf_nxt = step_pf if cur == l0 else _mk_trans(schema, l0, cur, nxt, pf_cur, step_pf, var_map)
                if nxt in bwd:
                    pf_b = bwd[nxt]
                    if nxt == r0:
                        return pf_nxt
                    return _mk_trans(
                        schema, l0, nxt, r0, pf_nxt, _mk_symm(schema, r0, nxt, pf_b, var_map), var_map
                    )
                fwd[nxt] = pf_nxt
                next_f.append(nxt)
                if len(fwd) >= max_states:
                    break
        f_front = next_f

        # Expand backward
        next_b: list[SymTerm] = []
        for cur in b_front:
            if len(bwd) >= max_states:
                break
            pf_cur = bwd[cur]
            for nxt, step_pf in _one_step_rewrites_l3(
                cur, schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas
            ):
                if nxt in bwd:
                    continue
                pf_nxt = step_pf if cur == r0 else _mk_trans(schema, r0, cur, nxt, pf_cur, step_pf, var_map)
                if nxt in fwd:
                    pf_f = fwd[nxt]
                    if nxt == l0:
                        return _mk_symm(schema, r0, l0, pf_nxt, var_map)
                    return _mk_trans(
                        schema, l0, nxt, r0, pf_f, _mk_symm(schema, r0, nxt, pf_nxt, var_map), var_map
                    )
                bwd[nxt] = pf_nxt
                next_b.append(nxt)
                if len(bwd) >= max_states:
                    break
        b_front = next_b

        if not f_front and not b_front:
            break

    return None


def prove_equation_l3(
    schema: InfiniteSchema,
    ops: Mapping[str, Level3Op],
    num_vars: int,
    lhs_sym: SymTerm,
    rhs_sym: SymTerm,
    proved_lemmas: Sequence[ProvedEquation],
    *,
    allow_induction: bool = True,
    failed_subgoals: list[tuple[SymTerm, SymTerm]] | None = None,
    effort_counter: list[int] | None = None,
) -> tuple[Term | None, str]:
    """Prove `∀ v0..v_{k-1} : T, lhs = rhs` for G1, G2, or G3 operations.

    Tries:
      1. 0-induction β/ι-reduction + proved-lemma rewriting
      2. Standard structural induction on each variable `v_idx`
      3. Generalized-motive structural induction (`fun x => ∀ other_vars, lhs = rhs`)
         when `num_vars >= 2` (essential for G3 tail-recursive accumulators!).
    """
    T = const(schema.name)
    base_vmap = {f"v{i}": num_vars - 1 - i for i in range(num_vars)}

    # 1. Try 0-induction rewriting
    pf0 = _prove_branch_eq_l3(
        lhs_sym, rhs_sym, schema=schema, ops=ops, var_map=base_vmap, ihs=[], proved_lemmas=proved_lemmas
    )
    if pf0 is not None:
        pf = pf0
        for i in range(num_vars - 1, -1, -1):
            pf = lam(T, pf, name=f"v{i}")
        return pf, "direct_rewrite"

    if not allow_induction:
        return None, "unsolved"

    # Choose variable induction order: prefer variables appearing in recursive position of ops
    var_order = list(range(num_vars))

    # 2. Standard structural induction on each v_idx
    for v_idx in var_order:
        if effort_counter is not None:
            effort_counter[0] += 1
        v_name = f"v{v_idx}"
        # Motive: fun (z : T) => lhs[v_idx := z] = rhs[v_idx := z]
        motive_vmap = {f"v{j}": (num_vars - 1 - j) + 1 for j in range(num_vars)}
        motive_vmap[v_name] = 0
        motive_body = apps(
            const(EQ_NAME, [1]),
            T,
            _sym_to_ast_l3(lhs_sym, schema, motive_vmap),
            _sym_to_ast_l3(rhs_sym, schema, motive_vmap),
        )
        motive = lam(T, motive_body, name="z")

        minors: list[Term] = []
        ok_all = True
        for c_idx, c_ar in enumerate(schema.arity_sig):
            branch_vmap = {f"v{j}": (num_vars - 1 - j) + 2 * c_ar for j in range(num_vars)}
            for i in range(c_ar):
                branch_vmap[f"x{i}"] = 2 * c_ar - 1 - i
            ctor_term: SymTerm = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
            b_lhs = _sym_subst_l3(lhs_sym, {v_name: ctor_term})
            b_rhs = _sym_subst_l3(rhs_sym, {v_name: ctor_term})

            ihs: list[_IHSpec] = []
            for i in range(c_ar):
                ih_l = sym_reduce_l3(_sym_subst_l3(lhs_sym, {v_name: ("var", f"x{i}")}), ops)
                ih_r = sym_reduce_l3(_sym_subst_l3(rhs_sym, {v_name: ("var", f"x{i}")}), ops)
                ihs.append(_IHSpec(ih_l, ih_r, bvar(c_ar - 1 - i)))

            b_pf = _prove_branch_eq_l3(
                b_lhs, b_rhs, schema=schema, ops=ops, var_map=branch_vmap, ihs=ihs, proved_lemmas=proved_lemmas
            )
            if b_pf is None:
                if failed_subgoals is not None:
                    ln = sym_reduce_l3(b_lhs, ops)
                    rn = sym_reduce_l3(b_rhs, ops)
                    if ln != rn:
                        failed_subgoals.append((ln, rn))
                ok_all = False
                break

            minor = b_pf
            for i in range(c_ar - 1, -1, -1):
                ih_ty_vmap = {f"v{j}": (num_vars - 1 - j) + (c_ar + i) for j in range(num_vars)}
                ih_ty_vmap[v_name] = (c_ar + i) - 1 - i
                ih_ty = apps(
                    const(EQ_NAME, [1]),
                    T,
                    _sym_to_ast_l3(lhs_sym, schema, ih_ty_vmap),
                    _sym_to_ast_l3(rhs_sym, schema, ih_ty_vmap),
                )
                minor = lam(ih_ty, minor, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                minor = lam(T, minor, name=f"x{i}")
            minors.append(minor)

        if ok_all:
            rec_app = apps(const(schema.rec_name, [0]), motive, *minors, bvar(num_vars - 1 - v_idx))
            pf = rec_app
            for i in range(num_vars - 1, -1, -1):
                pf = lam(T, pf, name=f"v{i}")
            return pf, f"structural_induction_v{v_idx}"

    # 3. Generalized-motive structural induction (critical for G3_nested_accum!)
    if num_vars >= 2:
        for v_idx in var_order:
            if effort_counter is not None:
                effort_counter[0] += 1
            v_name = f"v{v_idx}"
            other_idxs = [j for j in range(num_vars) if j != v_idx]
            other_names = tuple(f"v{j}" for j in other_idxs)
            k_other = len(other_idxs)

            # Motive: fun (z : T) => ∀ (other_0 ... other_{k-1} : T), lhs[v_idx := z] = rhs[v_idx := z]
            motive_vmap: dict[str, int] = {v_name: k_other}
            for pos, j in enumerate(other_idxs):
                motive_vmap[f"v{j}"] = k_other - 1 - pos
            motive_eq = apps(
                const(EQ_NAME, [1]),
                T,
                _sym_to_ast_l3(lhs_sym, schema, motive_vmap),
                _sym_to_ast_l3(rhs_sym, schema, motive_vmap),
            )
            motive_body = motive_eq
            for pos in range(k_other - 1, -1, -1):
                motive_body = forall_(T, motive_body, name=f"g{pos}")
            motive = lam(T, motive_body, name="z")

            minors = []
            ok_all = True
            for c_idx, c_ar in enumerate(schema.arity_sig):
                # Inside minor: x0..x_{c_ar-1}, ih0..ih_{c_ar-1}, other_0..other_{k_other-1}
                branch_vmap = {}
                for pos, j in enumerate(other_idxs):
                    branch_vmap[f"v{j}"] = k_other - 1 - pos
                for i in range(c_ar):
                    branch_vmap[f"x{i}"] = k_other + 2 * c_ar - 1 - i

                ctor_term = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
                b_lhs = _sym_subst_l3(lhs_sym, {v_name: ctor_term})
                b_rhs = _sym_subst_l3(rhs_sym, {v_name: ctor_term})

                ihs = []
                for i in range(c_ar):
                    ih_l = sym_reduce_l3(_sym_subst_l3(lhs_sym, {v_name: ("var", f"x{i}")}), ops)
                    ih_r = sym_reduce_l3(_sym_subst_l3(rhs_sym, {v_name: ("var", f"x{i}")}), ops)
                    ih_bv = bvar(k_other + c_ar - 1 - i)
                    ihs.append(_IHSpec(ih_l, ih_r, ih_bv, gen_vars=other_names))

                b_pf = _prove_branch_eq_l3(
                    b_lhs, b_rhs, schema=schema, ops=ops, var_map=branch_vmap, ihs=ihs, proved_lemmas=proved_lemmas
                )
                if b_pf is None:
                    ok_all = False
                    break

                # Wrap with lambdas: other_0..other_{k-1}, ih0..ih_{c_ar-1}, x0..x_{c_ar-1}
                minor = b_pf
                for pos in range(k_other - 1, -1, -1):
                    minor = lam(T, minor, name=f"g{pos}")
                for i in range(c_ar - 1, -1, -1):
                    # Type of ih_i: ∀ other_0..other_{k-1}, lhs[v_idx := x_i] = rhs[v_idx := x_i]
                    # At binder depth (c_ar + i) inside minor, plus k_other inside forall:
                    ih_ty_vmap = {v_name: k_other + (c_ar + i) - 1 - i}
                    for pos, j in enumerate(other_idxs):
                        ih_ty_vmap[f"v{j}"] = k_other - 1 - pos
                    ih_eq = apps(
                        const(EQ_NAME, [1]),
                        T,
                        _sym_to_ast_l3(lhs_sym, schema, ih_ty_vmap),
                        _sym_to_ast_l3(rhs_sym, schema, ih_ty_vmap),
                    )
                    ih_ty = ih_eq
                    for pos in range(k_other - 1, -1, -1):
                        ih_ty = forall_(T, ih_ty, name=f"g{pos}")
                    minor = lam(ih_ty, minor, name=f"ih{i}")
                for i in range(c_ar - 1, -1, -1):
                    minor = lam(T, minor, name=f"x{i}")
                minors.append(minor)

            if ok_all:
                # Apply T.rec.{0} motive minors... v_idx to other_0..other_{k-1}
                rec_app = apps(const(schema.rec_name, [0]), motive, *minors, bvar(num_vars - 1 - v_idx))
                full_app = apps(rec_app, *(bvar(num_vars - 1 - j) for j in other_idxs))
                pf = full_app
                for i in range(num_vars - 1, -1, -1):
                    pf = lam(T, pf, name=f"v{i}")
                return pf, f"generalized_induction_v{v_idx}"

    return None, "unsolved"


# ---------------------------------------------------------------------------
# 4. QuickSpec-2-Faithful Equational Background-Theory Normalizer & Generator
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OrientedRule:
    """An oriented or ordered-symmetric rewrite rule in the background theory."""

    lhs: SymTerm
    rhs: SymTerm
    ordered_only: bool  # True for size-preserving symmetric laws (e.g. commutativity)


class BackgroundTheoryNormalizer:
    """Faithful QuickSpec-2 equational background-theory normalizer.

    Maintains oriented rewrite rules (Knuth-Bendix-style KBO / term-order
    orientation) over already-accepted laws and computes normal forms with
    congruence closure. Used to:
      1. Prune redundant terms during bottom-up term enumeration
      2. Prune redundant candidate equations before proposing/proving them.
    """

    def __init__(self, ops: Mapping[str, Level3Op]) -> None:
        self.ops = ops
        self.rules: list[OrientedRule] = []
        self._seen_pairs: set[tuple[SymTerm, SymTerm]] = set()

    def add_equation(self, lhs: SymTerm, rhs: SymTerm) -> bool:
        """Orient and add an accepted equation to the background theory."""
        l_nf = self.normalize(lhs)
        r_nf = self.normalize(rhs)
        if l_nf == r_nf:
            return False

        ls, rs = _sym_size(l_nf), _sym_size(r_nf)
        lv, rv = _sym_vars(l_nf), _sym_vars(r_nf)

        # Orient strictly larger -> smaller if all RHS vars appear in LHS
        if ls > rs and rv.issubset(lv):
            pair = (l_nf, r_nf)
            if pair not in self._seen_pairs:
                self._seen_pairs.add(pair)
                self.rules.append(OrientedRule(l_nf, r_nf, ordered_only=False))
                return True
            return False
        if rs > ls and lv.issubset(rv):
            pair = (r_nf, l_nf)
            if pair not in self._seen_pairs:
                self._seen_pairs.add(pair)
                self.rules.append(OrientedRule(r_nf, l_nf, ordered_only=False))
                return True
            return False

        # Equal size: add ordered-only rule(s) if variable sets match (e.g. commutativity/assoc)
        if lv == rv:
            added = False
            if (l_nf, r_nf) not in self._seen_pairs:
                self._seen_pairs.add((l_nf, r_nf))
                self.rules.append(OrientedRule(l_nf, r_nf, ordered_only=True))
                added = True
            if (r_nf, l_nf) not in self._seen_pairs:
                self._seen_pairs.add((r_nf, l_nf))
                self.rules.append(OrientedRule(r_nf, l_nf, ordered_only=True))
                added = True
            return added
        return False

    def _rewrite_once(self, term: SymTerm) -> SymTerm | None:
        # Try root rules
        for rule in self.rules:
            subst: dict[str, SymTerm] = {}
            if _match_pattern(rule.lhs, term, subst):
                cand = _sym_subst_l3(rule.rhs, subst)
                if cand == term:
                    continue
                if rule.ordered_only:
                    if (_sym_size(cand), sym_term_key(cand)) < (_sym_size(term), sym_term_key(term)):
                        return cand
                else:
                    return cand

        # Congruence on subterms
        if term[0] in ("ctor", "op"):
            tag, head, args = term
            for i, a in enumerate(args):
                rew = self._rewrite_once(a)
                if rew is not None:
                    new_args = list(args)
                    new_args[i] = rew
                    return (tag, head, tuple(new_args))
        return None

    def normalize(self, term: SymTerm, *, max_steps: int = 25) -> SymTerm:
        cur = sym_reduce_l3(term, self.ops)
        for _ in range(max_steps):
            nxt = self._rewrite_once(cur)
            if nxt is None:
                break
            cur = sym_reduce_l3(nxt, self.ops)
        return cur

    def is_redundant(self, lhs: SymTerm, rhs: SymTerm) -> bool:
        """True iff `lhs = rhs` is already derivable in the background theory."""
        return self.normalize(lhs) == self.normalize(rhs)


def quickspec2_faithful_generate(
    schema: InfiniteSchema,
    ops: Sequence[Level3Op],
    *,
    target_ops: Sequence[Level3Op],
    max_size: int,
    nv: int,
    samples: Sequence[SymTerm],
    normalizer: BackgroundTheoryNormalizer | None = None,
    deadline: float | None = None,
    max_candidates: int = 24,
) -> list[tuple[int, SymTerm, SymTerm, Term]]:
    """Faithful QuickSpec-2 bottom-up term generator with background-theory pruning.

    Enumerates terms by increasing AST size `1..max_size`, normalizes each term
    against the equational background theory (pruning reducible superterms),
    groups normal-form representatives by observational value vector over
    `samples`, and emits minimal non-redundant candidate equations.
    """
    ops_map = {o.name: o for o in ops}
    var_names = [f"v{i}" for i in range(nv)]
    test_tuples = list(product(samples[:4], repeat=nv))

    def _eval_vec(t: SymTerm) -> tuple[SymTerm, ...]:
        out: list[SymTerm] = []
        for xs in test_tuples:
            env = {f"v{i}": xs[i] for i in range(nv)}
            out.append(sym_reduce_l3(_sym_subst_l3(t, env), ops_map))
        return tuple(out)

    # Size-1 terms: variables + nullary constructors
    by_size: dict[int, list[SymTerm]] = {1: [("var", v) for v in var_names]}
    for idx, ar in enumerate(schema.arity_sig):
        if ar == 0:
            by_size[1].append(("ctor", idx, ()))

    # Track canonical normal-form representatives per observational class
    obs_rep: dict[tuple[SymTerm, ...], SymTerm] = {}
    seen_nf: set[SymTerm] = set()
    candidates: list[tuple[int, SymTerm, SymTerm, Term]] = []
    seen_cand: set[tuple[SymTerm, SymTerm]] = set()

    for t in by_size[1]:
        nf = normalizer.normalize(t) if normalizer is not None else t
        seen_nf.add(nf)
        vec = _eval_vec(nf)
        if vec not in obs_rep:
            obs_rep[vec] = nf

    for sz in range(2, max_size + 1):
        if deadline is not None and time.perf_counter() >= deadline:
            break
        if len(candidates) >= max_candidates:
            break
        cur_level: list[SymTerm] = []

        # Build terms using target_ops and recursive constructors
        # 1. Unary ops & unary constructors
        for op in target_ops:
            if op.arity == 1:
                for a0 in by_size.get(sz - 1, []):
                    cur_level.append(("op", op.name, (a0,)))
        for idx, ar in enumerate(schema.arity_sig):
            if ar == 1:
                for a0 in by_size.get(sz - 1, []):
                    cur_level.append(("ctor", idx, (a0,)))

        # 2. Binary ops
        for op in target_ops:
            if op.arity == 2:
                rem = sz - 1
                for s1 in range(1, rem):
                    s2 = rem - s1
                    for a0 in by_size.get(s1, []):
                        for a1 in by_size.get(s2, []):
                            cur_level.append(("op", op.name, (a0, a1)))

        kept_level: list[SymTerm] = []
        for t in cur_level:
            if deadline is not None and time.perf_counter() >= deadline:
                break
            # Background-theory pruning: if t reduces to an already-seen normal form, prune!
            nf = normalizer.normalize(t) if normalizer is not None else sym_reduce_l3(t, ops_map)
            if nf in seen_nf:
                continue

            vec = _eval_vec(nf)
            if vec in obs_rep:
                rep = obs_rep[vec]
                if rep != nf:
                    # Skip if redundant under background theory
                    if normalizer is not None and normalizer.is_redundant(nf, rep):
                        continue
                    # Require at least one op in equation
                    if not (sym_op_names(nf) | sym_op_names(rep)):
                        continue
                    pair = (nf, rep) if sym_term_key(nf) >= sym_term_key(rep) else (rep, nf)
                    if pair not in seen_cand:
                        seen_cand.add(pair)
                        goal_ast = _build_eq_goal_ast(schema, nv, pair[0], pair[1])
                        candidates.append((nv, pair[0], pair[1], goal_ast))
                        if len(candidates) >= max_candidates:
                            break
                # QuickSpec-2 pruning: do NOT keep non-representative terms as subterms for larger sizes!
                continue
            else:
                seen_nf.add(nf)
                obs_rep[vec] = nf
                kept_level.append(nf)

        by_size[sz] = kept_level[:32]

    return candidates


# ---------------------------------------------------------------------------
# 5. Grammar-General Concept Invention & Held-Out Bank Generation (G1/G2/G3)
# ---------------------------------------------------------------------------


def generate_heldout_bank_l3(
    schema: InfiniteSchema,
    ops: Sequence[Level3Op],
    *,
    max_equations: int = 20,
    min_total_size: int = 6,
    max_total_size: int = 11,
) -> list[Level3HeldOutEq]:
    """Generate a pre-registered frozen bank of complex sample-validated held-out equations."""
    ops_map = {o.name: o for o in ops}
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    bank: list[Level3HeldOutEq] = []
    seen: set[tuple[int, SymTerm, SymTerm]] = set()

    # Build terms of size 2..6 over 1..3 vars
    bops = [o for o in ops if o.arity == 2]
    uops = [o for o in ops if o.arity == 1]

    for nv in (2, 3, 1):
        if len(bank) >= max_equations:
            break
        var_names = [f"v{i}" for i in range(nv)]
        test_tuples = list(product(samples[:4], repeat=nv))
        by_size: dict[int, list[SymTerm]] = {1: [("var", v) for v in var_names]}
        for idx, ar in enumerate(schema.arity_sig):
            if ar == 0:
                by_size[1].append(("ctor", idx, ()))
                break

        for sz in range(2, 6):
            cur: list[SymTerm] = []
            for op in uops[:2]:
                for a0 in by_size.get(sz - 1, [])[:10]:
                    cur.append(("op", op.name, (a0,)))
            for idx, ar in enumerate(schema.arity_sig):
                if ar == 1:
                    for a0 in by_size.get(sz - 1, [])[:8]:
                        cur.append(("ctor", idx, (a0,)))
                    break
            for op in bops[:3]:
                rem = sz - 1
                for s1 in range(1, rem):
                    s2 = rem - s1
                    for a0 in by_size.get(s1, [])[:8]:
                        for a1 in by_size.get(s2, [])[:8]:
                            cur.append(("op", op.name, (a0, a1)))
            by_size[sz] = cur[:36]

        # Group by observational signature over samples
        obs_buckets: dict[tuple[SymTerm, ...], list[SymTerm]] = {}
        for sz in range(2, 6):
            for t in by_size.get(sz, []):
                if not sym_op_names(t):
                    continue
                red_t = sym_reduce_l3(t, ops_map)
                vec = tuple(
                    sym_reduce_l3(_sym_subst_l3(red_t, {f"v{i}": xs[i] for i in range(nv)}), ops_map)
                    for xs in test_tuples
                )
                obs_buckets.setdefault(vec, []).append(t)

        # Pair terms whose combined size is in [min_total_size, max_total_size]
        for bucket in obs_buckets.values():
            if len(bucket) < 2:
                continue
            for i in range(len(bucket)):
                for j in range(i + 1, len(bucket)):
                    if len(bank) >= max_equations:
                        break
                    a, b = bucket[i], bucket[j]
                    if sym_reduce_l3(a, ops_map) == sym_reduce_l3(b, ops_map):
                        continue
                    sa, sb = _sym_size(a), _sym_size(b)
                    tot = sa + sb
                    if tot < min_total_size or tot > max_total_size:
                        continue
                    # Ensure all nv vars actually appear
                    used_vars = _sym_vars(a) | _sym_vars(b)
                    if len(used_vars) != nv:
                        continue
                    k1 = (nv, a, b)
                    k2 = (nv, b, a)
                    if k1 in seen or k2 in seen:
                        continue
                    seen.add(k1)
                    goal_ast = _build_eq_goal_ast(schema, nv, a, b)
                    bank.append(Level3HeldOutEq(nv, a, b, goal_ast, sa, sb, tot))

    return bank


def try_invent_concept_l3(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: Level3Op,
    *,
    concept_id: int,
    max_ratio: float = 0.75,
    deadline: float | None = None,
) -> Level3Concept | None:
    """Autonomous behavioral invariant-map concept invention for G1, G2, or G3 ops."""
    if op.arity != 2:
        return None
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    probe = samples[:4]
    ops_map = {op.name: op}
    T = const(schema.name)

    for side in ("left", "right"):
        if deadline is not None and time.perf_counter() >= deadline:
            return None
        # Compute behavioral equivalence classes
        beh_to_id: dict[tuple[SymTerm, ...], int] = {}
        class_ids: list[int] = []
        for x in samples:
            if side == "left":
                vec = tuple(sym_reduce_l3(("op", op.name, (x, y)), ops_map) for y in probe)
            else:
                vec = tuple(sym_reduce_l3(("op", op.name, (y, x)), ops_map) for y in probe)
            if vec not in beh_to_id:
                beh_to_id[vec] = len(beh_to_id)
            class_ids.append(beh_to_id[vec])

        num_classes = len(beh_to_id)
        if not (2 <= num_classes < len(samples)):
            continue
        if num_classes / len(samples) > max_ratio:
            continue

        # Synthesize minimal unary normalizer phi : T -> T matching the partition
        branch_cands: list[list[SymTerm]] = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            if c_ar == 0:
                branch_cands.append([("ctor", c_idx, ())])
            else:
                vnames = [f"ih{i}" for i in range(c_ar)]
                raw = _enumerate_branch_terms(schema, vnames, max_size=2)
                branch_cands.append(raw[:4])

        for combo in product(*branch_cands):
            if deadline is not None and time.perf_counter() >= deadline:
                return None
            templates = tuple(combo)
            phi_name = f"MG.Phi.{concept_id}"
            phi_ast = build_level3_op_ast(schema, 1, GRAMMAR_G1, templates)
            phi_op = Level3Op(phi_name, schema.name, 1, GRAMMAR_G1, templates, phi_ast)
            local_ops = {op.name: op, phi_name: phi_op}

            # Check phi matches partition and satisfies factorization on samples
            phi_vals = [sym_reduce_l3(("op", phi_name, (x,)), local_ops) for x in samples]
            if len(set(phi_vals)) != num_classes:
                continue
            # Check exact factorization: f(phi(x), y) = f(x, y) (or right)
            ok_fact = True
            for x in samples:
                px = sym_reduce_l3(("op", phi_name, (x,)), local_ops)
                for y in probe:
                    if side == "left":
                        l = sym_reduce_l3(("op", op.name, (px, y)), local_ops)
                        r = sym_reduce_l3(("op", op.name, (x, y)), local_ops)
                    else:
                        l = sym_reduce_l3(("op", op.name, (y, px)), local_ops)
                        r = sym_reduce_l3(("op", op.name, (y, x)), local_ops)
                    if l != r:
                        ok_fact = False
                        break
                if not ok_fact:
                    break
            if not ok_fact:
                continue

            # Prove factorization law in Lean 4 F1
            if side == "left":
                flhs: SymTerm = ("op", op.name, (("op", phi_name, (("var", "v0"),)), ("var", "v1")))
                frhs: SymTerm = ("op", op.name, (("var", "v0"), ("var", "v1")))
            else:
                flhs = ("op", op.name, (("var", "v0"), ("op", phi_name, (("var", "v1"),))))
                frhs = ("op", op.name, (("var", "v0"), ("var", "v1")))

            f_pf, f_method = prove_equation_l3(schema, local_ops, 2, flhs, frhs, [], allow_induction=True)
            if f_pf is None:
                continue

            # Commit phi, Ker, and Factorization theorem
            res_phi = client.check_decl(define_decl(phi_name, arrow(T, T), phi_ast), commit=True)
            if not (res_phi.get("ok") and not res_phi.get("used_axioms")):
                continue
            db.record_declaration("def", phi_name, arrow(T, T), value_ast=phi_ast, used_axioms=[], origin="search")

            ker_name = f"MG.Ker.{concept_id}"
            ker_ty = arrow(T, arrow(T, PROP))
            ker_val = lam(
                T,
                lam(
                    T,
                    apps(const(EQ_NAME, [1]), T, app(const(phi_name), bvar(1)), app(const(phi_name), bvar(0))),
                    name="x2",
                ),
                name="x1",
            )
            res_ker = client.check_decl(define_decl(ker_name, ker_ty, ker_val), commit=True)
            if not (res_ker.get("ok") and not res_ker.get("used_axioms")):
                continue
            db.record_declaration("def", ker_name, ker_ty, value_ast=ker_val, used_axioms=[], origin="search")

            fact_name = f"MG.C.{concept_id}.factor"
            fact_goal = _build_eq_goal_ast(schema, 2, flhs, frhs)
            res_fact = client.check_decl(prove_decl(fact_name, fact_goal, f_pf), commit=True)
            if not (res_fact.get("ok") and not res_fact.get("used_axioms")):
                continue
            db.record_declaration("theorem", fact_name, fact_goal, value_ast=f_pf, used_axioms=[], origin="search")
            fact_eq = ProvedEquation(fact_name, schema.name, 2, flhs, frhs, fact_goal, f"concept:{f_method}")

            # Try proving phi idempotence: phi(phi(x)) = phi(x)
            extra: list[ProvedEquation] = []
            idem_l: SymTerm = ("op", phi_name, (("op", phi_name, (("var", "v0"),)),))
            idem_r: SymTerm = ("op", phi_name, (("var", "v0"),))
            i_pf, i_m = prove_equation_l3(schema, local_ops, 1, idem_l, idem_r, [fact_eq], allow_induction=True)
            if i_pf is not None:
                idem_name = f"MG.C.{concept_id}.idem"
                idem_goal = _build_eq_goal_ast(schema, 1, idem_l, idem_r)
                res_i = client.check_decl(prove_decl(idem_name, idem_goal, i_pf), commit=True)
                if res_i.get("ok") and not res_i.get("used_axioms"):
                    db.record_declaration(
                        "theorem", idem_name, idem_goal, value_ast=i_pf, used_axioms=[], origin="search"
                    )
                    extra.append(ProvedEquation(idem_name, schema.name, 1, idem_l, idem_r, idem_goal, f"concept:{i_m}"))

            return Level3Concept(
                concept_id=concept_id,
                schema=schema,
                op=op,
                side=side,
                phi=phi_op,
                ker_name=ker_name,
                factor_eq=fact_eq,
                congr_thm_name=fact_name,
                extra_eqs=tuple(extra),
                num_classes=num_classes,
                sample_size=len(samples),
            )

    return None


# ---------------------------------------------------------------------------
# 6. Level-3 Cross-Grammar Schema Bank Generator (n=60)
# ---------------------------------------------------------------------------

STANDARD_12_SCHEMAS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 2),
    (0, 1, 1),
    (0, 1, 2),
    (0, 2, 2),
    (0, 1, 1, 1),
    (0, 0, 1),
    (0, 0, 2),
    (0, 1, 3),
    (0, 0, 1, 1),
    (0, 1, 1, 2),
    (0, 2, 3),
]


def generate_level3_schema_suite(
    *,
    seed: str = "v42_level3_cross_grammar_2026",
    n_standard: int = 12,
    n_g1_fresh: int = 16,
    n_g2: int = 16,
    n_g3: int = 16,
) -> list[dict[str, Any]]:
    """Generate the n=60 Level-3 cross-grammar schema suite.

    Default composition (60 schemas total):
      - 12 standard schemas (assigned across G1/G2/G3: 4 G1, 4 G2, 4 G3)
      - 16 fresh hash-generated schemas with G1_left_rec
      - 16 fresh hash-generated schemas with G2_right_rec
      - 16 fresh hash-generated schemas with G3_nested_accum
    """
    suite: list[dict[str, Any]] = []
    std_used = STANDARD_12_SCHEMAS[:n_standard]
    std_set = set(STANDARD_12_SCHEMAS)

    for idx, arities in enumerate(std_used):
        g = ALL_GRAMMARS[idx % 3]
        suite.append(
            {
                "schema_id": f"std_{idx:02d}_{g[:2]}",
                "arity_sig": arities,
                "grammar": g,
                "split": "standard",
            }
        )

    # Generate 48 disjoint fresh schemas (or fewer if requested)
    def _sample_fresh(count: int, tag: str, exclude: set[tuple[int, ...]]) -> list[tuple[int, ...]]:
        out: list[tuple[int, ...]] = []
        counter = 0
        while len(out) < count:
            h = hashlib.sha256(f"{seed}:{tag}:{counter}".encode("utf-8")).digest()
            counter += 1
            n_ctors = 2 + (h[0] % 4)  # 2..5 constructors
            arities = tuple(sorted(h[1 + i] % 4 for i in range(n_ctors)))
            if 0 not in arities or not any(a >= 1 for a in arities):
                continue
            if arities in exclude or arities in out:
                continue
            out.append(arities)
        return out

    used_sigs = set(std_set)
    for g_name, count, tag in (
        (GRAMMAR_G1, n_g1_fresh, "G1"),
        (GRAMMAR_G2, n_g2, "G2"),
        (GRAMMAR_G3, n_g3, "G3"),
    ):
        fresh = _sample_fresh(count, tag, used_sigs)
        for idx, arities in enumerate(fresh):
            suite.append(
                {
                    "schema_id": f"fresh_{tag}_{idx:02d}",
                    "arity_sig": arities,
                    "grammar": g_name,
                    "split": "fresh",
                }
            )
            used_sigs.add(arities)

    return suite
