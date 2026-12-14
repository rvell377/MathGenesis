"""Strict Infinite Inductive Types, Grammar-Based Recursive Op Synthesis,
and Generic Structural Induction (``T.rec.{0}``) on Foundation-1.

Zero domain names ("Nat", "add", "reverse", "assoc", "monoid") and zero
law-specific proof templates are used:
  1. Infinite inductive schemas are specified purely by constructor arity
     signatures (e.g. ``(0, 1)``, ``(0, 2)``, ``(0, 1, 1)``).
  2. Recursive unary (``T -> T``) and binary (``T -> T -> T``) operations are
     synthesized by enumerating typed grammar terms for each ``T.rec.{1}`` branch.
  3. Candidate equations are proposed by small-term observational equivalence
     (QuickSpec-style) and NEVER promoted without a Lean-verified infinite proof.
  4. Proofs are constructed by generic structural induction (``T.rec.{0}``) +
     generic β/ι-reduction + ``congr_arg``/``congr_arg2`` + inductive hypotheses
     + bounded rewriting with previously proved lemmas, then verified by Lean F1.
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
    inductive_decl,
    lam,
    prove_decl,
    shift_bvars,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.search import CONGR_ARG2_NAME, CONGR_ARG_NAME, EQ_NAME, EQ_REFL_NAME, EQ_SYMM_NAME, EQ_TRANS_NAME
from engine.strict_finite import commit
from engine.structural_search import instantiate, terms


# --- Symbolic term representation for generic β/ι reduction & congruence ---
# Values are tuples:
#   ("var", name_str)
#   ("ctor", ctor_idx, (arg0, ...))
#   ("op", op_name, (arg0, ...))
SymTerm = tuple[Any, ...]


@dataclass(frozen=True)
class InfiniteSchema:
    """An infinite inductive type declared in Lean F1 purely by constructor arities."""

    name: str
    arity_sig: tuple[int, ...]
    ctor_names: tuple[str, ...]
    rec_name: str


@dataclass(frozen=True)
class RecursiveOp:
    """A grammar-synthesized recursive operation via ``T.rec.{1}``."""

    name: str
    schema_name: str
    arity: int  # 1 (unary) or 2 (binary, recursing on arg 0)
    # Branch bodies as SymTerm templates with variables:
    #   unary arity-a branch: "x0".."x{a-1}", "ih0".."ih{a-1}"
    #   binary arity-a branch: "y", "x0".."x{a-1}", "ih0".."ih{a-1}"
    branch_templates: tuple[SymTerm, ...]
    decl_value: Term


@dataclass(frozen=True)
class ProvedEquation:
    """A Lean-verified universal equation ``∀ x0..x_{k-1} : T, lhs = rhs``."""

    name: str
    schema_name: str
    num_vars: int
    lhs_sym: SymTerm
    rhs_sym: SymTerm
    goal_ast: Term
    method: str


def declare_infinite_schema(
    client: KernelClient,
    db: KnowledgeDB,
    *,
    name: str,
    arity_sig: tuple[int, ...],
) -> InfiniteSchema:
    """Declare an infinite inductive type from constructor arity signature."""
    if 0 not in arity_sig or not any(a >= 1 for a in arity_sig):
        raise ValueError("Infinite schema must have at least one base (0) and one recursive (>=1) constructor")
    T = const(name)
    ctors: list[tuple[str, Term]] = []
    ctor_names: list[str] = []
    for idx, ar in enumerate(arity_sig):
        cname = f"{name}.c{idx}"
        ctor_names.append(cname)
        ty: Term = T
        for _ in range(ar):
            ty = arrow(T, ty)
        ctors.append((cname, ty))
    commit(client, db, inductive_decl(name, TYPE0, ctors), origin="search")
    return InfiniteSchema(
        name=name,
        arity_sig=arity_sig,
        ctor_names=tuple(ctor_names),
        rec_name=f"{name}.rec",
    )


def enumerate_closed_samples(schema: InfiniteSchema, *, max_depth: int = 2, max_samples: int = 8) -> list[SymTerm]:
    """Generate small closed ground values of ``schema`` for observational filtering."""
    by_depth: list[list[SymTerm]] = []
    d0: list[SymTerm] = [("ctor", i, ()) for i, a in enumerate(schema.arity_sig) if a == 0]
    by_depth.append(d0)
    all_vals: list[SymTerm] = list(d0)

    for _ in range(1, max_depth + 1):
        prev = list(all_vals)
        cur: list[SymTerm] = []
        for idx, ar in enumerate(schema.arity_sig):
            if ar == 0:
                continue
            for args in product(prev, repeat=ar):
                val: SymTerm = ("ctor", idx, args)
                if val not in all_vals and val not in cur:
                    cur.append(val)
                    if len(all_vals) + len(cur) >= max_samples:
                        break
            if len(all_vals) + len(cur) >= max_samples:
                break
        by_depth.append(cur)
        all_vals.extend(cur)
        if len(all_vals) >= max_samples:
            break
    return all_vals[:max_samples]


def _sym_subst(term: SymTerm, env: dict[str, SymTerm]) -> SymTerm:
    tag = term[0]
    if tag == "var":
        return env.get(term[1], term)
    if tag == "ctor":
        return ("ctor", term[1], tuple(_sym_subst(a, env) for a in term[2]))
    if tag == "op":
        return ("op", term[1], tuple(_sym_subst(a, env) for a in term[2]))
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def _sym_reduce(
    term: SymTerm,
    ops: dict[str, RecursiveOp],
    *,
    fuel: int = 64,
    _budget: list[int] | None = None,
) -> SymTerm:
    """Generic β/ι normalizer for symbolic terms using only each op's ``T.rec`` branches."""
    if _budget is None:
        _budget = [4096]
    if fuel <= 0 or _budget[0] <= 0:
        return term
    _budget[0] -= 1
    tag = term[0]
    if tag == "var":
        return term
    if tag == "ctor":
        return ("ctor", term[1], tuple(_sym_reduce(a, ops, fuel=fuel - 1, _budget=_budget) for a in term[2]))
    if tag == "op":
        op_name = term[1]
        args = tuple(_sym_reduce(a, ops, fuel=fuel - 1, _budget=_budget) for a in term[2])
        op = ops.get(op_name)
        if op is None:
            return ("op", op_name, args)
        # Every RecursiveOp recurses on args[0]
        head = args[0]
        if head[0] == "ctor":
            c_idx = head[1]
            c_args = head[2]
            env: dict[str, SymTerm] = {}
            if op.arity == 2:
                env["y"] = args[1]
            for i, ca in enumerate(c_args):
                env[f"x{i}"] = ca
                ih_call: SymTerm = ("op", op_name, (ca,) if op.arity == 1 else (ca, args[1]))
                env[f"ih{i}"] = _sym_reduce(ih_call, ops, fuel=fuel - 1, _budget=_budget)
            body = _sym_subst(op.branch_templates[c_idx], env)
            return _sym_reduce(body, ops, fuel=fuel - 1, _budget=_budget)
        return ("op", op_name, args)
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def _sym_to_ast(term: SymTerm, schema: InfiniteSchema, var_to_bvar: dict[str, int]) -> Term:
    tag = term[0]
    if tag == "var":
        return bvar(var_to_bvar[term[1]])
    if tag == "ctor":
        c = const(schema.ctor_names[term[1]])
        if not term[2]:
            return c
        return apps(c, *(_sym_to_ast(a, schema, var_to_bvar) for a in term[2]))
    if tag == "op":
        return apps(const(term[1]), *(_sym_to_ast(a, schema, var_to_bvar) for a in term[2]))
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def _ast_to_sym(term: Term, schema: InfiniteSchema, bvar_names: list[str], op_names: set[str]) -> SymTerm:
    """Convert a closed-under-bvar Core AST term over ctors & ops into SymTerm."""
    tag = term["tag"]
    if tag == "bvar":
        idx = term["idx"]
        return ("var", bvar_names[len(bvar_names) - 1 - idx])
    if tag == "const":
        nm = term["name"]
        if nm in schema.ctor_names:
            return ("ctor", schema.ctor_names.index(nm), ())
        raise ValueError(f"Unexpected nullary const: {nm}")
    if tag == "app":
        args: list[Term] = []
        cur = term
        while cur["tag"] == "app":
            args.append(cur["arg"])
            cur = cur["fn"]
        args.reverse()
        assert cur["tag"] == "const"
        nm = cur["name"]
        sym_args = tuple(_ast_to_sym(a, schema, bvar_names, op_names) for a in args)
        if nm in schema.ctor_names:
            return ("ctor", schema.ctor_names.index(nm), sym_args)
        if nm in op_names:
            return ("op", nm, sym_args)
        raise ValueError(f"Unexpected applied const: {nm}")
    raise ValueError(f"Unsupported AST tag in equation term: {tag}")


def _enumerate_branch_terms(schema: InfiniteSchema, var_names: list[str], *, max_size: int = 3) -> list[SymTerm]:
    """Generic typed grammar enumeration of constructor/variable terms for a recursor branch."""
    by_size: dict[int, list[SymTerm]] = {1: [("var", v) for v in var_names]}
    for idx, ar in enumerate(schema.arity_sig):
        if ar == 0:
            by_size[1].append(("ctor", idx, ()))
    seen: set[SymTerm] = set(by_size[1])
    out: list[SymTerm] = list(by_size[1])

    for sz in range(2, max_size + 1):
        cur: list[SymTerm] = []
        for idx, ar in enumerate(schema.arity_sig):
            if ar == 0:
                continue
            rem = sz - 1
            if ar == 1:
                for a0 in by_size.get(rem, []):
                    t: SymTerm = ("ctor", idx, (a0,))
                    if t not in seen:
                        seen.add(t)
                        cur.append(t)
            elif ar == 2:
                for s1 in range(1, rem):
                    s2 = rem - s1
                    for a0 in by_size.get(s1, []):
                        for a1 in by_size.get(s2, []):
                            t = ("ctor", idx, (a0, a1))
                            if t not in seen:
                                seen.add(t)
                                cur.append(t)
        by_size[sz] = cur
        out.extend(cur)
    return out


def _build_recursor_op_ast(schema: InfiniteSchema, arity: int, branch_templates: tuple[SymTerm, ...]) -> Term:
    """Compile ``branch_templates`` into a Lean ``T.rec.{1}`` definition AST."""
    T = const(schema.name)
    motive = lam(T, T, name="_")
    minors: list[Term] = []

    for c_idx, c_ar in enumerate(schema.arity_sig):
        # Outer binders before this minor:
        #   arity=1: x_target (1 binder)
        #   arity=2: x_target (outer), y (inner) -> y is at depth offset 0 outside minor
        # Inside minor of arity c_ar:
        #   binders added in order: x0, ..., x_{c_ar-1}, ih0, ..., ih_{c_ar-1} (total 2*c_ar)
        var_map: dict[str, int] = {}
        for i in range(c_ar):
            var_map[f"x{i}"] = 2 * c_ar - 1 - i
            var_map[f"ih{i}"] = c_ar - 1 - i
        if arity == 2:
            var_map["y"] = 2 * c_ar  # immediately outside the minor's 2*c_ar binders

        body = _sym_to_ast(branch_templates[c_idx], schema, var_map)
        for i in range(c_ar - 1, -1, -1):
            body = lam(T, body, name=f"ih{i}")
        for i in range(c_ar - 1, -1, -1):
            body = lam(T, body, name=f"x{i}")
        minors.append(body)

    if arity == 1:
        return lam(T, apps(const(schema.rec_name, [1]), motive, *minors, bvar(0)), name="x")
    # arity == 2: fun (x y : T) => T.rec.{1} (fun _ => T) minors... x
    return lam(T, lam(T, apps(const(schema.rec_name, [1]), motive, *minors, bvar(1)), name="y"), name="x")


def synthesize_grammar_ops(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    *,
    max_unary: int = 4,
    max_binary: int = 4,
    start_op_id: int = 1,
) -> list[RecursiveOp]:
    """Synthesize non-trivial, observationally distinct recursive ops purely from typed grammar."""
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    T = const(schema.name)
    discovered: list[RecursiveOp] = []
    seen_unary_sigs: set[tuple[SymTerm, ...]] = {tuple(samples)}  # exclude identity
    seen_binary_sigs: set[tuple[SymTerm, ...]] = {
        tuple(x for x in samples for _ in samples),  # exclude proj1
        tuple(y for _ in samples for y in samples),  # exclude proj2
    }
    next_id = start_op_id

    # --- 1. Unary recursive ops: T -> T ---
    unary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = _enumerate_branch_terms(schema, [], max_size=2)
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            # Prefer genuinely recursive branches (referencing at least one ih)
            rec_opts = [t for t in opts if any(f"ih{i}" in str(t) for i in range(c_ar))]
            opts = rec_opts[:12]
        unary_branch_opts.append(opts[:8])

    u_count = 0
    for combo in product(*unary_branch_opts):
        if u_count >= max_unary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 1, combo, const(tmp_name))
        sig = tuple(_sym_reduce(("op", tmp_name, (s,)), {tmp_name: tmp_op}) for s in samples)
        if len(set(sig)) <= 1 or sig in seen_unary_sigs:
            continue
        val_ast = _build_recursor_op_ast(schema, 1, combo)
        ty = arrow(T, T)
        res = client.check_decl(define_decl(tmp_name, ty, val_ast), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            continue
        db.record_declaration("def", tmp_name, ty, value_ast=val_ast, used_axioms=[], origin="search")
        seen_unary_sigs.add(sig)
        discovered.append(RecursiveOp(tmp_name, schema.name, 1, combo, val_ast))
        next_id += 1
        u_count += 1

    # --- 2. Binary recursive ops: T -> T -> T ---
    binary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            # Base case: y or base constructor
            opts = [("var", "y")] + _enumerate_branch_terms(schema, [], max_size=1)
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + ["y"] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            # Keep recursive branches that actually use at least one ih
            opts = [t for t in opts if any(f"ih{i}" in str(t) for i in range(c_ar))][:16]
        binary_branch_opts.append(opts[:10])

    b_count = 0
    for combo in product(*binary_branch_opts):
        if b_count >= max_binary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 2, combo, const(tmp_name))
        sig = tuple(_sym_reduce(("op", tmp_name, (x, y)), {tmp_name: tmp_op}) for x in samples for y in samples)
        # Must depend on both arguments
        dep_x = any(
            sig[i * len(samples) + j] != sig[0 * len(samples) + j]
            for i in range(1, len(samples))
            for j in range(len(samples))
        )
        dep_y = any(
            sig[i * len(samples) + j] != sig[i * len(samples) + 0]
            for i in range(len(samples))
            for j in range(1, len(samples))
        )
        if not (dep_x and dep_y) or sig in seen_binary_sigs:
            continue
        val_ast = _build_recursor_op_ast(schema, 2, combo)
        ty = arrow(T, arrow(T, T))
        res = client.check_decl(define_decl(tmp_name, ty, val_ast), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            continue
        db.record_declaration("def", tmp_name, ty, value_ast=val_ast, used_axioms=[], origin="search")
        seen_binary_sigs.add(sig)
        discovered.append(RecursiveOp(tmp_name, schema.name, 2, combo, val_ast))
        next_id += 1
        b_count += 1

    return discovered


def _sym_vars(term: SymTerm) -> set[str]:
    tag = term[0]
    if tag == "var":
        return {term[1]}
    out: set[str] = set()
    for a in term[2]:
        out.update(_sym_vars(a))
    return out


def _build_eq_goal_ast(schema: InfiniteSchema, num_vars: int, lhs_sym: SymTerm, rhs_sym: SymTerm) -> Term:
    T = const(schema.name)
    var_map = {f"v{i}": num_vars - 1 - i for i in range(num_vars)}
    lhs_ast = _sym_to_ast(lhs_sym, schema, var_map)
    rhs_ast = _sym_to_ast(rhs_sym, schema, var_map)
    goal: Term = apps(const(EQ_NAME, [1]), T, lhs_ast, rhs_ast)
    for i in range(num_vars - 1, -1, -1):
        goal = forall_(T, goal, name=f"v{i}")
    return goal


def propose_equations_by_testing(
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    *,
    max_vars: int = 3,
    max_term_size: int = 5,
    max_terms_per_op: int = 60,
    max_candidates_per_op: int = 12,
) -> list[tuple[int, SymTerm, SymTerm, Term]]:
    """Propose candidate equations via small-sample testing (NEVER promoted without Lean proof)."""
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
    ops_map = {o.name: o for o in ops}
    base_ctors = [(const(schema.ctor_names[i]), 0) for i, a in enumerate(schema.arity_sig) if a == 0]
    proposals: list[tuple[int, SymTerm, SymTerm, Term]] = []
    seen_pairs: set[tuple[int, SymTerm, SymTerm]] = set()

    for op in ops:
        op_props = 0
        for nv in range(1, max_vars + 1):
            if op.arity == 1 and nv > 2:
                continue
            v_terms = [bvar(i) for i in range(nv)]
            bvar_names = [f"v{i}" for i in range(nv)]
            sym_list = base_ctors + [(const(op.name), op.arity)]
            cand_asts = terms(v_terms, sym_list, max_size=max_term_size, max_terms=max_terms_per_op)

            assigns = list(product(samples, repeat=nv))
            buckets: dict[tuple[SymTerm, ...], SymTerm] = {}
            for ast_t in cand_asts:
                sym_t = _ast_to_sym(ast_t, schema, bvar_names, {op.name})
                # Drop unused-variable inflation
                if len(_sym_vars(sym_t)) < nv and nv > 1:
                    continue
                sig = tuple(
                    _sym_reduce(_sym_subst(sym_t, {f"v{i}": xs[i] for i in range(nv)}), ops_map)
                    for xs in assigns
                )
                if sig not in buckets:
                    buckets[sig] = sym_t
                    continue
                rep = buckets[sig]
                if sym_t == rep:
                    continue
                # Ensure all nv variables appear in at least one side
                if len(_sym_vars(sym_t) | _sym_vars(rep)) < nv:
                    continue
                key = (nv, sym_t, rep)
                if key in seen_pairs:
                    continue
                seen_pairs.add(key)
                goal_ast = _build_eq_goal_ast(schema, nv, sym_t, rep)
                proposals.append((nv, sym_t, rep, goal_ast))
                op_props += 1
                if op_props >= max_candidates_per_op:
                    break
            if op_props >= max_candidates_per_op:
                break
    return proposals


def _match_pattern(pat: SymTerm, target: SymTerm, subst: dict[str, SymTerm]) -> bool:
    """First-order pattern matching of ``pat`` against ``target``."""
    if pat[0] == "var":
        v = pat[1]
        if v in subst:
            return subst[v] == target
        subst[v] = target
        return True
    if pat[0] != target[0] or pat[1] != target[1] or len(pat[2]) != len(target[2]):
        return False
    return all(_match_pattern(pa, ta, subst) for pa, ta in zip(pat[2], target[2]))


def _sym_size(term: SymTerm) -> int:
    if term[0] == "var":
        return 1
    return 1 + sum(_sym_size(a) for a in term[2])


def _generalize_common_subterms(lhs: SymTerm, rhs: SymTerm) -> list[tuple[SymTerm, SymTerm]]:
    """Boyer-Moore / IsaPlanner-style common non-variable subterm generalization.

    For any non-variable subterm ``sub`` (size >= 2) appearing on BOTH sides of
    ``(lhs, rhs)``, produces a generalized candidate ``(lhs[sub := g], rhs[sub := g])``.
    """
    def _collect_nonvar(t: SymTerm, out: set[SymTerm]) -> None:
        if t[0] == "var":
            return
        if _sym_size(t) >= 2:
            out.add(t)
        for a in t[2]:
            _collect_nonvar(a, out)

    def _replace(t: SymTerm, target: SymTerm, rep: SymTerm) -> SymTerm:
        if t == target:
            return rep
        if t[0] == "var":
            return t
        return (t[0], t[1], tuple(_replace(a, target, rep) for a in t[2]))

    ls: set[SymTerm] = set()
    rs: set[SymTerm] = set()
    _collect_nonvar(lhs, ls)
    _collect_nonvar(rhs, rs)
    common = sorted(ls & rs, key=_sym_size, reverse=True)
    out: list[tuple[SymTerm, SymTerm]] = []
    for sub in common[:3]:
        if sub == lhs or sub == rhs:
            continue
        rep: SymTerm = ("var", "_gen0")
        gl = _replace(lhs, sub, rep)
        gr = _replace(rhs, sub, rep)
        if gl != gr:
            out.append((gl, gr))
    return out


def _normalize_subgoal(lhs: SymTerm, rhs: SymTerm) -> tuple[int, SymTerm, SymTerm]:
    """Rename variables appearing in (lhs, rhs) deterministically to v0, v1, ..."""
    order: list[str] = []

    def _collect(t: SymTerm) -> None:
        if t[0] == "var":
            if t[1] not in order:
                order.append(t[1])
            return
        for a in t[2]:
            _collect(a)

    _collect(lhs)
    _collect(rhs)
    env: dict[str, SymTerm] = {old: ("var", f"v{i}") for i, old in enumerate(order)}
    return len(order), _sym_subst(lhs, env), _sym_subst(rhs, env)


def _one_step_subterm_rewrites(
    term: SymTerm,
    *,
    schema: InfiniteSchema,
    ops: dict[str, RecursiveOp],
    var_map: dict[str, int],
    ihs: list[tuple[SymTerm, SymTerm, Term]],
    proved_lemmas: list[ProvedEquation],
    max_subdepth: int = 2,
    use_lemmas: bool = True,
) -> list[tuple[SymTerm, Term]]:
    """Return single-step rewrites ``(new_term, proof_of_term_eq_new_term)`` at root or subterms."""
    T = const(schema.name)
    out: list[tuple[SymTerm, Term]] = []
    seen_targets: set[SymTerm] = {term}

    def _to_ast(t: SymTerm) -> Term:
        return _sym_to_ast(t, schema, var_map)

    def _refl(t: SymTerm) -> Term:
        return apps(const(EQ_REFL_NAME, [1]), T, _to_ast(t))

    def _symm(a: SymTerm, b: SymTerm, h: Term) -> Term:
        return apps(const(EQ_SYMM_NAME, [1]), T, _to_ast(a), _to_ast(b), h)

    # 1. Root rewrites via IH
    for ih_l, ih_r, ih_pf in ihs:
        if term == ih_l and ih_r not in seen_targets:
            seen_targets.add(ih_r)
            out.append((ih_r, ih_pf))
        if term == ih_r and ih_l not in seen_targets:
            seen_targets.add(ih_l)
            out.append((ih_l, _symm(ih_l, ih_r, ih_pf)))

    # 2. Root rewrites via proved lemmas
    if use_lemmas:
        for lem in proved_lemmas:
            if lem.schema_name != schema.name:
                continue
            for forward in (True, False):
                pat_l = lem.lhs_sym if forward else lem.rhs_sym
                pat_r = lem.rhs_sym if forward else lem.lhs_sym
                sub: dict[str, SymTerm] = {}
                if _match_pattern(pat_l, term, sub) and all(f"v{i}" in sub for i in range(lem.num_vars)):
                    mid = _sym_reduce(_sym_subst(pat_r, sub), ops)
                    if mid in seen_targets:
                        continue
                    arg_asts = [_to_ast(sub[f"v{i}"]) for i in range(lem.num_vars)]
                    pf_step = apps(const(lem.name), *arg_asts)
                    if not forward:
                        pf_step = _symm(_sym_subst(lem.lhs_sym, sub), _sym_subst(lem.rhs_sym, sub), pf_step)
                    seen_targets.add(mid)
                    out.append((mid, pf_step))

    # 3. Subterm rewrites via congr_arg / congr_arg2
    if max_subdepth > 0 and term[0] in ("ctor", "op"):
        head_ast = const(schema.ctor_names[term[1]]) if term[0] == "ctor" else const(term[1])
        args = term[2]
        if len(args) == 1:
            for new_a0, pf0 in _one_step_subterm_rewrites(
                args[0],
                schema=schema, ops=ops, var_map=var_map, ihs=ihs,
                proved_lemmas=proved_lemmas, max_subdepth=max_subdepth - 1, use_lemmas=use_lemmas,
            ):
                new_t = _sym_reduce((term[0], term[1], (new_a0,)), ops)
                if new_t in seen_targets:
                    continue
                seen_targets.add(new_t)
                pf = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, head_ast, _to_ast(args[0]), _to_ast(new_a0), pf0)
                out.append((new_t, pf))
        elif len(args) == 2:
            for new_a0, pf0 in _one_step_subterm_rewrites(
                args[0],
                schema=schema, ops=ops, var_map=var_map, ihs=ihs,
                proved_lemmas=proved_lemmas, max_subdepth=max_subdepth - 1, use_lemmas=use_lemmas,
            ):
                new_t = _sym_reduce((term[0], term[1], (new_a0, args[1])), ops)
                if new_t in seen_targets:
                    continue
                seen_targets.add(new_t)
                pf = apps(
                    const(CONGR_ARG2_NAME, [1, 1, 1]),
                    T, T, T, head_ast,
                    _to_ast(args[0]), _to_ast(new_a0), _to_ast(args[1]), _to_ast(args[1]),
                    pf0, _refl(args[1]),
                )
                out.append((new_t, pf))
            for new_a1, pf1 in _one_step_subterm_rewrites(
                args[1],
                schema=schema, ops=ops, var_map=var_map, ihs=ihs,
                proved_lemmas=proved_lemmas, max_subdepth=max_subdepth - 1, use_lemmas=use_lemmas,
            ):
                new_t = _sym_reduce((term[0], term[1], (args[0], new_a1)), ops)
                if new_t in seen_targets:
                    continue
                seen_targets.add(new_t)
                pf = apps(
                    const(CONGR_ARG2_NAME, [1, 1, 1]),
                    T, T, T, head_ast,
                    _to_ast(args[0]), _to_ast(args[0]), _to_ast(args[1]), _to_ast(new_a1),
                    _refl(args[0]), pf1,
                )
                out.append((new_t, pf))

    return out


def _prove_branch_eq(
    lhs: SymTerm,
    rhs: SymTerm,
    *,
    schema: InfiniteSchema,
    ops: dict[str, RecursiveOp],
    var_map: dict[str, int],
    ihs: list[tuple[SymTerm, SymTerm, Term]],
    proved_lemmas: list[ProvedEquation],
    depth: int = 0,
) -> Term | None:
    """Construct a pure Core Term AST proof of ``Eq T lhs rhs`` inside an induction branch."""
    T = const(schema.name)
    lhs_n = _sym_reduce(lhs, ops)
    rhs_n = _sym_reduce(rhs, ops)

    def _to_ast(t: SymTerm) -> Term:
        return _sym_to_ast(t, schema, var_map)

    def _refl(t: SymTerm) -> Term:
        return apps(const(EQ_REFL_NAME, [1]), T, _to_ast(t))

    def _symm(a: SymTerm, b: SymTerm, h: Term) -> Term:
        return apps(const(EQ_SYMM_NAME, [1]), T, _to_ast(a), _to_ast(b), h)

    def _trans(a: SymTerm, b: SymTerm, c: SymTerm, h1: Term, h2: Term) -> Term:
        return apps(const(EQ_TRANS_NAME, [1]), T, _to_ast(a), _to_ast(b), _to_ast(c), h1, h2)

    # 1. Definitional equality
    if lhs_n == rhs_n:
        return _refl(lhs_n)

    # 2. Direct inductive hypothesis match (forward or symmetric)
    for ih_l, ih_r, ih_pf in ihs:
        if lhs_n == ih_l and rhs_n == ih_r:
            return ih_pf
        if lhs_n == ih_r and rhs_n == ih_l:
            return _symm(ih_l, ih_r, ih_pf)

    # 3. Direct proved lemma match (forward or symmetric)
    for lem in proved_lemmas:
        if lem.schema_name != schema.name:
            continue
        for forward in (True, False):
            pat_l = lem.lhs_sym if forward else lem.rhs_sym
            pat_r = lem.rhs_sym if forward else lem.lhs_sym
            sub: dict[str, SymTerm] = {}
            if _match_pattern(pat_l, lhs_n, sub) and _match_pattern(pat_r, rhs_n, sub):
                if all(f"v{i}" in sub for i in range(lem.num_vars)):
                    arg_asts = [_to_ast(sub[f"v{i}"]) for i in range(lem.num_vars)]
                    pf = apps(const(lem.name), *arg_asts)
                    if not forward:
                        pf = _symm(_sym_subst(lem.lhs_sym, sub), _sym_subst(lem.rhs_sym, sub), pf)
                    return pf

    if depth >= 3:
        return None

    # 4. Structural congruence (same outer constructor or operator)
    if lhs_n[0] == rhs_n[0] and lhs_n[1] == rhs_n[1] and lhs_n[0] in ("ctor", "op"):
        head_ast = const(schema.ctor_names[lhs_n[1]]) if lhs_n[0] == "ctor" else const(lhs_n[1])
        la = lhs_n[2]
        ra = rhs_n[2]
        if len(la) == 1:
            sub_pf = _prove_branch_eq(
                la[0], ra[0],
                schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas, depth=depth + 1,
            )
            if sub_pf is not None:
                return apps(const(CONGR_ARG_NAME, [1, 1]), T, T, head_ast, _to_ast(la[0]), _to_ast(ra[0]), sub_pf)
        elif len(la) == 2:
            pf0 = _prove_branch_eq(
                la[0], ra[0],
                schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas, depth=depth + 1,
            )
            pf1 = _prove_branch_eq(
                la[1], ra[1],
                schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas, depth=depth + 1,
            )
            if pf0 is not None and pf1 is not None:
                return apps(
                    const(CONGR_ARG2_NAME, [1, 1, 1]),
                    T, T, T, head_ast,
                    _to_ast(la[0]), _to_ast(ra[0]), _to_ast(la[1]), _to_ast(ra[1]),
                    pf0, pf1,
                )

    # 5. Root & subterm rewriting (IH + proved lemmas) + transitivity
    if depth <= 1:
        # Try rewriting lhs_n (root or subterm)
        for mid, pf_step in _one_step_subterm_rewrites(
            lhs_n,
            schema=schema, ops=ops, var_map=var_map, ihs=ihs,
            proved_lemmas=proved_lemmas, max_subdepth=2 if depth == 0 else 1,
        )[:16]:
            rest = _prove_branch_eq(
                mid, rhs_n,
                schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas, depth=depth + 1,
            )
            if rest is not None:
                return _trans(lhs_n, mid, rhs_n, pf_step, rest)

        # Also try rewriting rhs_n once if lhs_n rewrites did not connect
        for mid_r, pf_r in _one_step_subterm_rewrites(
            rhs_n,
            schema=schema, ops=ops, var_map=var_map, ihs=ihs,
            proved_lemmas=proved_lemmas, max_subdepth=1,
        )[:10]:
            rest = _prove_branch_eq(
                lhs_n, mid_r,
                schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas, depth=depth + 1,
            )
            if rest is not None:
                return _trans(lhs_n, mid_r, rhs_n, rest, _symm(rhs_n, mid_r, pf_r))

    return None


def extract_ind_var_features(lhs: SymTerm, rhs: SymTerm, v_name: str, num_vars: int) -> list[float]:
    """Domain-free syntactic features of induction candidate variable ``v_name`` in ``lhs = rhs``."""
    def _stats(t: SymTerm, depth: int = 0) -> tuple[int, int, int, int]:
        # returns (total_occ, arg0_occ, deep_occ, op_root_arg0)
        if t[0] == "var":
            return (1, 0, 1 if depth >= 2 else 0, 0) if t[1] == v_name else (0, 0, 0, 0)
        tot = a0 = deep = root0 = 0
        for idx, a in enumerate(t[2]):
            ct, ca, cd, cr = _stats(a, depth + 1)
            tot += ct
            a0 += ca
            deep += cd
            root0 += cr
            if idx == 0 and a == ("var", v_name):
                a0 += 1
                if depth == 0 and t[0] == "op":
                    root0 += 1
        return tot, a0, deep, root0

    lt, la0, ld, lr0 = _stats(lhs)
    rt, ra0, rd, rr0 = _stats(rhs)
    sz = float(max(1, _sym_size(lhs) + _sym_size(rhs)))
    nv = float(max(1, num_vars))
    return [
        lt / sz,
        rt / sz,
        la0 / max(1.0, float(lt)),
        ra0 / max(1.0, float(rt)),
        float(lr0),
        float(rr0),
        (ld + rd) / sz,
        1.0 / nv,
    ]


class InductionVarGuide:
    """Exogenous-signal-only neural guide for choosing structural induction variables (R3)."""

    def __init__(self, seed: int = 42) -> None:
        from models.pure_mlp import PurePythonPolicyMLP

        self.model = PurePythonPolicyMLP(in_dim=8, hidden_dim=24, seed=seed)
        self.rx: list[list[float]] = []
        self.ry: list[float] = []
        self._trained = False
        self._seed = seed

    def order_vars(self, lhs: SymTerm, rhs: SymTerm, num_vars: int) -> list[int]:
        if not self._trained or num_vars <= 1:
            return list(range(num_vars))
        feats = [extract_ind_var_features(lhs, rhs, f"v{i}", num_vars) for i in range(num_vars)]
        scores = self.model.score_features(feats)
        return sorted(range(num_vars), key=lambda i: scores[i], reverse=True)

    def record_outcome(self, lhs: SymTerm, rhs: SymTerm, v_idx: int, num_vars: int, success: bool) -> None:
        self.rx.append(extract_ind_var_features(lhs, rhs, f"v{v_idx}", num_vars))
        self.ry.append(1.0 if success else 0.0)

    def train_step(self, *, epochs: int = 12, lr: float = 0.05) -> None:
        if len(self.rx) >= 4 and len(set(self.ry)) >= 2:
            self.model.train(self.rx, self.ry, epochs=epochs, lr=lr, seed=self._seed + len(self.rx))
            self._trained = True


def prove_equation_by_induction(
    schema: InfiniteSchema,
    ops: dict[str, RecursiveOp],
    num_vars: int,
    lhs_sym: SymTerm,
    rhs_sym: SymTerm,
    proved_lemmas: list[ProvedEquation],
    *,
    allow_induction: bool = True,
    failed_subgoals: list[tuple[SymTerm, SymTerm]] | None = None,
    var_guide: InductionVarGuide | None = None,
    train_guide: bool = False,
    effort_counter: list[int] | None = None,
) -> tuple[Term | None, str]:
    """Attempt to prove ``∀ v0..v_{k-1} : T, lhs = rhs`` via generic structural induction ``T.rec.{0}``."""
    T = const(schema.name)

    # 0. Try 0-step definitional / lemma proof without induction
    base_vmap = {f"v{i}": num_vars - 1 - i for i in range(num_vars)}
    direct_pf = _prove_branch_eq(
        lhs_sym, rhs_sym,
        schema=schema, ops=ops, var_map=base_vmap, ihs=[], proved_lemmas=proved_lemmas,
    )
    if direct_pf is not None:
        pf = direct_pf
        for i in range(num_vars - 1, -1, -1):
            pf = lam(T, pf, name=f"v{i}")
        return pf, "direct_defeq_or_lemma"

    if not allow_induction:
        return None, "no_induction"

    # 1. Try structural induction on each variable v_idx (guided by var_guide if provided)
    var_order = var_guide.order_vars(lhs_sym, rhs_sym, num_vars) if var_guide is not None else list(range(num_vars))
    for v_idx in var_order:
        if effort_counter is not None:
            effort_counter[0] += 1
        v_name = f"v{v_idx}"
        motive_vmap = {f"v{i}": (num_vars - 1 - i) + 1 for i in range(num_vars)}
        motive_vmap[v_name] = 0
        motive_body = apps(
            const(EQ_NAME, [1]),
            T,
            _sym_to_ast(lhs_sym, schema, motive_vmap),
            _sym_to_ast(rhs_sym, schema, motive_vmap),
        )
        motive = lam(T, motive_body, name="z")

        minors: list[Term] = []
        ok_all = True
        for c_idx, c_ar in enumerate(schema.arity_sig):
            shift = 2 * c_ar
            branch_vmap = {f"v{i}": (num_vars - 1 - i) + shift for i in range(num_vars)}
            for i in range(c_ar):
                branch_vmap[f"x{i}"] = 2 * c_ar - 1 - i
            ctor_term: SymTerm = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
            b_lhs = _sym_subst(lhs_sym, {v_name: ctor_term})
            b_rhs = _sym_subst(rhs_sym, {v_name: ctor_term})

            ihs: list[tuple[SymTerm, SymTerm, Term]] = []
            for i in range(c_ar):
                ih_l = _sym_reduce(_sym_subst(lhs_sym, {v_name: ("var", f"x{i}")}), ops)
                ih_r = _sym_reduce(_sym_subst(rhs_sym, {v_name: ("var", f"x{i}")}), ops)
                ih_bvar = bvar(c_ar - 1 - i)
                ihs.append((ih_l, ih_r, ih_bvar))

            b_pf = _prove_branch_eq(
                b_lhs, b_rhs,
                schema=schema, ops=ops, var_map=branch_vmap, ihs=ihs, proved_lemmas=proved_lemmas,
            )
            if b_pf is None:
                if failed_subgoals is not None:
                    ln = _sym_reduce(b_lhs, ops)
                    rn = _sym_reduce(b_rhs, ops)
                    if ln != rn:
                        failed_subgoals.append((ln, rn))
                    # Also record residual after applying IH once (classic HipSpec/IsaPlanner fertilization!)
                    for mid, _ in _one_step_subterm_rewrites(
                        ln,
                        schema=schema, ops=ops, var_map=branch_vmap, ihs=ihs,
                        proved_lemmas=[], max_subdepth=2, use_lemmas=False,
                    ):
                        if mid != rn:
                            failed_subgoals.append((mid, rn))
                ok_all = False
                break

            minor = b_pf
            for i in range(c_ar - 1, -1, -1):
                ih_ty_vmap = {f"v{j}": (num_vars - 1 - j) + (c_ar + i) for j in range(num_vars)}
                ih_ty_vmap[v_name] = (c_ar + i) - 1 - i
                ih_ty = apps(
                    const(EQ_NAME, [1]),
                    T,
                    _sym_to_ast(lhs_sym, schema, ih_ty_vmap),
                    _sym_to_ast(rhs_sym, schema, ih_ty_vmap),
                )
                minor = lam(ih_ty, minor, name=f"ih{i}")
            for i in range(c_ar - 1, -1, -1):
                minor = lam(T, minor, name=f"x{i}")
            minors.append(minor)

        if ok_all:
            if var_guide is not None and train_guide:
                var_guide.record_outcome(lhs_sym, rhs_sym, v_idx, num_vars, True)
            rec_app = apps(const(schema.rec_name, [0]), motive, *minors, bvar(num_vars - 1 - v_idx))
            pf = rec_app
            for i in range(num_vars - 1, -1, -1):
                pf = lam(T, pf, name=f"v{i}")
            return pf, f"structural_induction_v{v_idx}"
        elif var_guide is not None and train_guide:
            var_guide.record_outcome(lhs_sym, rhs_sym, v_idx, num_vars, False)

    return None, "unsolved"


def discover_infinite_theorems(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    *,
    max_rounds: int = 3,
    start_thm_id: int = 1,
    allow_induction: bool = True,
    allow_lemma_reuse: bool = True,
    allow_auto_lemmas: bool = True,
    allow_generalization: bool = True,
    max_auto_lemmas: int = 12,
    var_guide: InductionVarGuide | None = None,
    train_guide: bool = False,
    effort_counter: list[int] | None = None,
) -> tuple[list[ProvedEquation], int]:
    """Multi-round structural induction discovery with impasse-driven auto-lemma invention."""
    ops_map = {o.name: o for o in ops}
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)
    proposals = propose_equations_by_testing(schema, ops)
    proved: list[ProvedEquation] = []
    proved_keys: set[tuple[int, SymTerm, SymTerm]] = set()
    tried_auto_keys: set[tuple[int, SymTerm, SymTerm]] = set()
    next_id = start_thm_id
    auto_lemma_id = 1
    rounds = max_rounds if allow_lemma_reuse else 1

    for _round in range(rounds):
        new_in_round = 0
        failed_subgoals: list[tuple[SymTerm, SymTerm]] = []
        for nv, lhs_sym, rhs_sym, goal_ast in proposals:
            key = (nv, lhs_sym, rhs_sym)
            if key in proved_keys:
                continue
            lemma_pool = proved if allow_lemma_reuse else []
            pf, method = prove_equation_by_induction(
                schema,
                ops_map,
                nv,
                lhs_sym,
                rhs_sym,
                lemma_pool,
                allow_induction=allow_induction,
                failed_subgoals=failed_subgoals if (allow_induction and allow_lemma_reuse and allow_auto_lemmas) else None,
                var_guide=var_guide,
                train_guide=train_guide,
                effort_counter=effort_counter,
            )
            if pf is None:
                continue
            thm_name = f"MG.VT.{next_id:04d}"
            res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="search")
                proved.append(ProvedEquation(thm_name, schema.name, nv, lhs_sym, rhs_sym, goal_ast, method))
                proved_keys.add(key)
                next_id += 1
                new_in_round += 1

        # Impasse-driven automatic lemma invention (+ common-subterm generalization!)
        auto_added = 0
        if allow_induction and allow_lemma_reuse and allow_auto_lemmas and failed_subgoals:
            expanded_subgoals: list[tuple[SymTerm, SymTerm]] = []
            for raw_l, raw_r in failed_subgoals:
                expanded_subgoals.append((raw_l, raw_r))
                if allow_generalization:
                    expanded_subgoals.extend(_generalize_common_subterms(raw_l, raw_r))

            for raw_l, raw_r in expanded_subgoals:
                if auto_lemma_id > max_auto_lemmas:
                    break
                lnv, nl, nr = _normalize_subgoal(raw_l, raw_r)
                if lnv == 0 or lnv > 3 or nl == nr:
                    continue
                if _sym_size(nl) + _sym_size(nr) > 9:
                    continue
                akey = (lnv, nl, nr)
                if akey in proved_keys or akey in tried_auto_keys:
                    continue
                tried_auto_keys.add(akey)
                # Fast small-sample counterexample filter before attempting induction
                is_false = False
                for xs in product(samples[:4], repeat=lnv):
                    env = {f"v{i}": xs[i] for i in range(lnv)}
                    if _sym_reduce(_sym_subst(nl, env), ops_map) != _sym_reduce(_sym_subst(nr, env), ops_map):
                        is_false = True
                        break
                if is_false:
                    continue
                lem_pf, _ = prove_equation_by_induction(
                    schema, ops_map, lnv, nl, nr, proved, allow_induction=True
                )
                if lem_pf is None:
                    continue
                lem_goal = _build_eq_goal_ast(schema, lnv, nl, nr)
                lem_name = f"MG.VLem.{schema.name.split('.')[-1]}_{auto_lemma_id:04d}"
                res = client.check_decl(prove_decl(lem_name, lem_goal, lem_pf), commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    db.record_declaration("theorem", lem_name, lem_goal, value_ast=lem_pf, used_axioms=[], origin="abstraction")
                    proved.append(ProvedEquation(lem_name, schema.name, lnv, nl, nr, lem_goal, "auto_subgoal_lemma"))
                    proved_keys.add(akey)
                    auto_lemma_id += 1
                    auto_added += 1

        if new_in_round == 0 and auto_added == 0:
            break

    return proved, len(proposals)


def discover_existential_theorems(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    proved_eqs: list[ProvedEquation],
    *,
    start_ex_id: int = 1,
) -> list[dict[str, Any]]:
    """Derive strict constructive existential theorems (``MG.F1.Exists.intro``)
    from proved universal equations without any domain-specific law names.

    Specifically: for any 1-variable proved equation ``∀ v0 : T, lhs = rhs``
    containing a nullary base constructor ``c_k``, abstracting ``c_k`` into an
    existential witness yields ``∃ (w : T), ∀ (x : T), lhs[c_k := w] = rhs[c_k := w]``
    (e.g. autonomous discovery of right/left identity existence).
    """
    T = const(schema.name)
    EXISTS = "MG.F1.Exists"
    EXISTS_INTRO = "MG.F1.Exists.intro"
    base_ctors = [i for i, a in enumerate(schema.arity_sig) if a == 0]
    results: list[dict[str, Any]] = []
    seen_goals: set[str] = set()
    next_id = start_ex_id

    def _replace_ctor_with_var(t: SymTerm, target_cidx: int, vname: str) -> tuple[SymTerm, bool]:
        if t[0] == "var":
            return t, False
        if t[0] == "ctor" and t[1] == target_cidx and not t[2]:
            return ("var", vname), True
        new_args = []
        changed = False
        for a in t[2]:
            na, ch = _replace_ctor_with_var(a, target_cidx, vname)
            new_args.append(na)
            changed = changed or ch
        return (t[0], t[1], tuple(new_args)), changed

    for eq in proved_eqs:
        if eq.schema_name != schema.name or eq.num_vars != 1:
            continue
        for c_idx in base_ctors:
            nl, ch_l = _replace_ctor_with_var(eq.lhs_sym, c_idx, "w")
            nr, ch_r = _replace_ctor_with_var(eq.rhs_sym, c_idx, "w")
            if not (ch_l or ch_r):
                continue
            # Predicate: fun (w : T) => ∀ (v0 : T), Eq T nl nr
            # Inside forall v0: v0 is bvar(0), w is bvar(1)
            pred_body = forall_(
                T,
                apps(
                    const(EQ_NAME, [1]),
                    T,
                    _sym_to_ast(nl, schema, {"w": 1, "v0": 0}),
                    _sym_to_ast(nr, schema, {"w": 1, "v0": 0}),
                ),
                name="x",
            )
            pred = lam(T, pred_body, name="w")
            ex_goal = apps(const(EXISTS, [1]), T, pred)
            gsig = str(ex_goal)
            if gsig in seen_goals:
                continue
            witness = const(schema.ctor_names[c_idx])
            # Exists.intro.{1} T pred witness eq_thm
            ex_pf = apps(const(EXISTS_INTRO, [1]), T, pred, witness, const(eq.name))
            ex_name = f"MG.VEx.{next_id:04d}"
            res = client.check_decl(prove_decl(ex_name, ex_goal, ex_pf), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration("theorem", ex_name, ex_goal, value_ast=ex_pf, used_axioms=[], origin="abstraction")
                seen_goals.add(gsig)
                results.append({
                    "name": ex_name,
                    "schema": schema.name,
                    "from_eq": eq.name,
                    "witness": schema.ctor_names[c_idx],
                })
                next_id += 1

    return results


# ---------------------------------------------------------------------------
# Multi-Op Interaction Discovery (Item 2b-1: Distributivity / Self-Homomorphism)
# ---------------------------------------------------------------------------


def _ops_in_sym(term: SymTerm) -> set[str]:
    if term[0] == "var":
        return set()
    out: set[str] = {term[1]} if term[0] == "op" else set()
    for a in term[2]:
        out.update(_ops_in_sym(a))
    return out


def discover_multi_op_theorems(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    existing_proved: list[ProvedEquation],
    *,
    max_pairs: int = 8,
    max_candidates_per_pair: int = 10,
    start_thm_id: int = 1,
) -> tuple[list[ProvedEquation], int]:
    """Discover equations involving TWO distinct recursive ops simultaneously
    (e.g. distributivity, absorption, unary-over-binary homomorphisms) with zero templates."""
    if len(ops) < 2:
        return [], 0

    ops_map = {o.name: o for o in ops}
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=4)
    proved_pool = list(existing_proved)
    proved_keys = {(t.num_vars, t.lhs_sym, t.rhs_sym) for t in existing_proved}
    new_proved: list[ProvedEquation] = []
    total_proposals = 0
    next_id = start_thm_id

    pairs: list[tuple[RecursiveOp, RecursiveOp]] = []
    for i in range(len(ops)):
        for j in range(i + 1, len(ops)):
            pairs.append((ops[i], ops[j]))
    pairs = pairs[:max_pairs]

    for op1, op2 in pairs:
        proposals: list[tuple[int, SymTerm, SymTerm, Term]] = []
        seen_pair_keys: set[tuple[int, SymTerm, SymTerm]] = set()
        for nv in (1, 2):
            v_terms = [bvar(i) for i in range(nv)]
            bvar_names = [f"v{i}" for i in range(nv)]
            sym_list = [(const(op1.name), op1.arity), (const(op2.name), op2.arity)]
            cand_asts = terms(v_terms, sym_list, max_size=5, max_terms=80)
            assigns = list(product(samples, repeat=nv))
            buckets: dict[tuple[SymTerm, ...], list[SymTerm]] = {}
            for ast_t in cand_asts:
                sym_t = _ast_to_sym(ast_t, schema, bvar_names, {op1.name, op2.name})
                if len(_sym_vars(sym_t)) < nv and nv > 1:
                    continue
                sig = tuple(
                    _sym_reduce(_sym_subst(sym_t, {f"v{i}": xs[i] for i in range(nv)}), ops_map)
                    for xs in assigns
                )
                prev_list = buckets.setdefault(sig, [])
                for rep in prev_list:
                    if sym_t == rep:
                        continue
                    used_ops = _ops_in_sym(sym_t) | _ops_in_sym(rep)
                    if op1.name not in used_ops or op2.name not in used_ops:
                        continue
                    key = (nv, sym_t, rep)
                    if key in proved_keys or key in seen_pair_keys:
                        continue
                    seen_pair_keys.add(key)
                    proposals.append((nv, sym_t, rep, _build_eq_goal_ast(schema, nv, sym_t, rep)))
                    if len(proposals) >= max_candidates_per_pair:
                        break
                if len(proposals) >= max_candidates_per_pair:
                    break
                prev_list.append(sym_t)
            if len(proposals) >= max_candidates_per_pair:
                break

        total_proposals += len(proposals)
        for nv, lhs_sym, rhs_sym, goal_ast in proposals:
            pf, method = prove_equation_by_induction(
                schema, ops_map, nv, lhs_sym, rhs_sym, proved_pool, allow_induction=True
            )
            if pf is None:
                continue
            thm_name = f"MG.VMOp.{next_id:04d}"
            res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="search")
                eq = ProvedEquation(thm_name, schema.name, nv, lhs_sym, rhs_sym, goal_ast, f"multi_op:{method}")
                proved_pool.append(eq)
                new_proved.append(eq)
                proved_keys.add((nv, lhs_sym, rhs_sym))
                next_id += 1

    return new_proved, total_proposals


# ---------------------------------------------------------------------------
# Cross-Type Structure-Preserving Maps / Homomorphisms (Item 2b-2)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CrossTypeMap:
    """A grammar-synthesized recursive map ``h : T1 -> T2`` via ``T1.rec.{1}``."""

    name: str
    src_schema: str
    dst_schema: str
    branch_templates: tuple[SymTerm, ...]  # Terms over T2 ctors/ops using ih0..ih{a-1}


def _eval_cross_map(
    val_src: SymTerm,
    cmap: CrossTypeMap,
    ops_dst: dict[str, RecursiveOp],
) -> SymTerm:
    """Evaluate ``h(val_src)`` on a closed ground term ``val_src : T1``."""
    assert val_src[0] == "ctor"
    c_idx = val_src[1]
    c_args = val_src[2]
    env: dict[str, SymTerm] = {}
    for i, ca in enumerate(c_args):
        env[f"ih{i}"] = _eval_cross_map(ca, cmap, ops_dst)
    return _sym_reduce(_sym_subst(cmap.branch_templates[c_idx], env), ops_dst)


def _sym_to_ast_with_custom(
    term: SymTerm,
    schema_dst: InfiniteSchema,
    var_to_ast: dict[str, Term],
) -> Term:
    tag = term[0]
    if tag == "var":
        return var_to_ast[term[1]]
    if tag == "ctor":
        c = const(schema_dst.ctor_names[term[1]])
        if not term[2]:
            return c
        return apps(c, *(_sym_to_ast_with_custom(a, schema_dst, var_to_ast) for a in term[2]))
    if tag == "op":
        return apps(const(term[1]), *(_sym_to_ast_with_custom(a, schema_dst, var_to_ast) for a in term[2]))
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def _reduce_hom_expr(
    expr: SymTerm,
    cmap: CrossTypeMap,
    op_src: RecursiveOp,
    ops_dst: dict[str, RecursiveOp],
) -> SymTerm:
    """Reduce ``h(t_src)`` symbolically where ``t_src`` is built from ctors of T1 and vars x0.., y."""
    # Symbolic evaluation of h applied to a T1 term
    tag = expr[0]
    if tag == "var":
        return ("var", f"h_{expr[1]}")
    if tag == "ctor":
        c_idx = expr[1]
        c_args = expr[2]
        env = {f"ih{i}": _reduce_hom_expr(a, cmap, op_src, ops_dst) for i, a in enumerate(c_args)}
        return _sym_reduce(_sym_subst(cmap.branch_templates[c_idx], env), ops_dst)
    if tag == "op" and expr[1] == op_src.name:
        # Unreduced op_src(x_i, ...) under h: represent as symbolic variable "hop_x_i"
        arg0 = expr[2][0]
        if arg0[0] == "var":
            return ("var", f"hop_{arg0[1]}")
        # Otherwise reduce op_src first!
        red_src = _sym_reduce(expr, {op_src.name: op_src})
        if red_src != expr:
            return _reduce_hom_expr(red_src, cmap, op_src, ops_dst)
    raise ValueError(f"Cannot symbolically map expr under {cmap.name}: {expr}")


def _prove_branch_eq_custom(
    lhs: SymTerm,
    rhs: SymTerm,
    *,
    schema_dst: InfiniteSchema,
    ops_dst: dict[str, RecursiveOp],
    var_to_ast: dict[str, Term],
    ihs: list[tuple[SymTerm, SymTerm, Term]],
    proved_lemmas_dst: list[ProvedEquation],
    depth: int = 0,
) -> Term | None:
    """Prove ``Eq T2 lhs rhs`` where symbolic leaves map to arbitrary T2 AST terms (e.g. ``h y``)."""
    T2 = const(schema_dst.name)
    lhs_n = _sym_reduce(lhs, ops_dst)
    rhs_n = _sym_reduce(rhs, ops_dst)

    def _to_ast(t: SymTerm) -> Term:
        return _sym_to_ast_with_custom(t, schema_dst, var_to_ast)

    def _refl(t: SymTerm) -> Term:
        return apps(const(EQ_REFL_NAME, [1]), T2, _to_ast(t))

    def _symm(a: SymTerm, b: SymTerm, h: Term) -> Term:
        return apps(const(EQ_SYMM_NAME, [1]), T2, _to_ast(a), _to_ast(b), h)

    def _trans(a: SymTerm, b: SymTerm, c: SymTerm, h1: Term, h2: Term) -> Term:
        return apps(const(EQ_TRANS_NAME, [1]), T2, _to_ast(a), _to_ast(b), _to_ast(c), h1, h2)

    if lhs_n == rhs_n:
        return _refl(lhs_n)

    for ih_l, ih_r, ih_pf in ihs:
        if lhs_n == ih_l and rhs_n == ih_r:
            return ih_pf
        if lhs_n == ih_r and rhs_n == ih_l:
            return _symm(ih_l, ih_r, ih_pf)

    for lem in proved_lemmas_dst:
        if lem.schema_name != schema_dst.name:
            continue
        for forward in (True, False):
            pat_l = lem.lhs_sym if forward else lem.rhs_sym
            pat_r = lem.rhs_sym if forward else lem.lhs_sym
            sub: dict[str, SymTerm] = {}
            if _match_pattern(pat_l, lhs_n, sub) and _match_pattern(pat_r, rhs_n, sub):
                if all(f"v{i}" in sub for i in range(lem.num_vars)):
                    arg_asts = [_to_ast(sub[f"v{i}"]) for i in range(lem.num_vars)]
                    pf = apps(const(lem.name), *arg_asts)
                    if not forward:
                        pf = _symm(_sym_subst(lem.lhs_sym, sub), _sym_subst(lem.rhs_sym, sub), pf)
                    return pf

    if depth >= 3:
        return None

    if lhs_n[0] == rhs_n[0] and lhs_n[1] == rhs_n[1] and lhs_n[0] in ("ctor", "op"):
        head_ast = const(schema_dst.ctor_names[lhs_n[1]]) if lhs_n[0] == "ctor" else const(lhs_n[1])
        la, ra = lhs_n[2], rhs_n[2]
        if len(la) == 1:
            p0 = _prove_branch_eq_custom(
                la[0], ra[0],
                schema_dst=schema_dst, ops_dst=ops_dst, var_to_ast=var_to_ast,
                ihs=ihs, proved_lemmas_dst=proved_lemmas_dst, depth=depth + 1,
            )
            if p0 is not None:
                return apps(const(CONGR_ARG_NAME, [1, 1]), T2, T2, head_ast, _to_ast(la[0]), _to_ast(ra[0]), p0)
        elif len(la) == 2:
            p0 = _prove_branch_eq_custom(
                la[0], ra[0],
                schema_dst=schema_dst, ops_dst=ops_dst, var_to_ast=var_to_ast,
                ihs=ihs, proved_lemmas_dst=proved_lemmas_dst, depth=depth + 1,
            )
            p1 = _prove_branch_eq_custom(
                la[1], ra[1],
                schema_dst=schema_dst, ops_dst=ops_dst, var_to_ast=var_to_ast,
                ihs=ihs, proved_lemmas_dst=proved_lemmas_dst, depth=depth + 1,
            )
            if p0 is not None and p1 is not None:
                return apps(
                    const(CONGR_ARG2_NAME, [1, 1, 1]),
                    T2, T2, T2, head_ast,
                    _to_ast(la[0]), _to_ast(ra[0]), _to_ast(la[1]), _to_ast(ra[1]),
                    p0, p1,
                )

    # Single-step rewrite via proved_lemmas_dst at root
    if depth <= 1:
        for lem in proved_lemmas_dst:
            if lem.schema_name != schema_dst.name:
                continue
            for forward in (True, False):
                pat_l = lem.lhs_sym if forward else lem.rhs_sym
                pat_r = lem.rhs_sym if forward else lem.lhs_sym
                sub = {}
                if _match_pattern(pat_l, lhs_n, sub) and all(f"v{i}" in sub for i in range(lem.num_vars)):
                    mid = _sym_reduce(_sym_subst(pat_r, sub), ops_dst)
                    if mid == lhs_n:
                        continue
                    arg_asts = [_to_ast(sub[f"v{i}"]) for i in range(lem.num_vars)]
                    pf_step = apps(const(lem.name), *arg_asts)
                    if not forward:
                        pf_step = _symm(_sym_subst(lem.lhs_sym, sub), _sym_subst(lem.rhs_sym, sub), pf_step)
                    rest = _prove_branch_eq_custom(
                        mid, rhs_n,
                        schema_dst=schema_dst, ops_dst=ops_dst, var_to_ast=var_to_ast,
                        ihs=ihs, proved_lemmas_dst=proved_lemmas_dst, depth=depth + 1,
                    )
                    if rest is not None:
                        return _trans(lhs_n, mid, rhs_n, pf_step, rest)
    return None


def discover_cross_type_homomorphisms(
    client: KernelClient,
    db: KnowledgeDB,
    schema_src: InfiniteSchema,
    ops_src: list[RecursiveOp],
    schema_dst: InfiniteSchema,
    ops_dst: list[RecursiveOp],
    lemmas_dst: list[ProvedEquation],
    *,
    max_maps: int = 4,
    start_map_id: int = 1,
    start_hom_id: int = 1,
) -> tuple[list[CrossTypeMap], list[dict[str, Any]]]:
    """Synthesize recursive maps ``h : T1 -> T2`` and prove structure-preserving
    homomorphism theorems ``h(op1 x y) = op2 (h x) (h y)`` via ``T1.rec.{0}``."""
    T1 = const(schema_src.name)
    T2 = const(schema_dst.name)
    ops_dst_map = {o.name: o for o in ops_dst}
    samples_src = enumerate_closed_samples(schema_src, max_depth=2, max_samples=6)

    # 1. Synthesize non-constant recursive maps h : T1 -> T2 via T1.rec.{1}
    branch_opts: list[list[SymTerm]] = []
    dst_b2 = [o for o in ops_dst if o.arity == 2]
    for c_ar in schema_src.arity_sig:
        if c_ar == 0:
            opts = _enumerate_branch_terms(schema_dst, [], max_size=2)[:4]
        else:
            ih_vars = [f"ih{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema_dst, ih_vars, max_size=c_ar + 1)
            # Also include binary op combinations of ih0, ih1 on T2 (e.g. tree size/sum!)
            if c_ar == 2:
                for b_op in dst_b2[:2]:
                    opts.append(("op", b_op.name, (("var", "ih0"), ("var", "ih1"))))
                    for d_idx, d_ar in enumerate(schema_dst.arity_sig):
                        if d_ar == 1:
                            opts.append(("ctor", d_idx, (("op", b_op.name, (("var", "ih0"), ("var", "ih1"))),)))
            # Keep recursive branches using all ih_i
            opts = [t for t in opts if all(f"ih{i}" in str(t) for i in range(c_ar))][:6]
        branch_opts.append(opts)

    maps: list[CrossTypeMap] = []
    seen_sigs: set[tuple[SymTerm, ...]] = set()
    mid = start_map_id
    for combo in product(*branch_opts):
        if len(maps) >= max_maps:
            break
        m_name = f"MG.Map.{mid:04d}"
        tmp_map = CrossTypeMap(m_name, schema_src.name, schema_dst.name, combo)
        sig = tuple(_eval_cross_map(s, tmp_map, ops_dst_map) for s in samples_src)
        if len(set(sig)) <= 1 or sig in seen_sigs:
            continue
        # Compile to Lean T1.rec.{1} (fun _ => T2) minors... x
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
        db.record_declaration("def", m_name, ty, value_ast=val_ast, used_axioms=[], origin="abstraction")
        seen_sigs.add(sig)
        maps.append(tmp_map)
        mid += 1

    # 2. Propose & prove homomorphism theorems: ∀ x y : T1, h (op1 x y) = op2 (h x) (h y)
    hom_theorems: list[dict[str, Any]] = []
    hid = start_hom_id
    for cmap in maps:
        h_c = const(cmap.name)
        for op1 in ops_src:
            for op2 in ops_dst:
                if op1.arity != op2.arity:
                    continue
                # Fast observational test on samples_src
                ok_obs = True
                if op1.arity == 1:
                    for x in samples_src:
                        lhs_v = _eval_cross_map(_sym_reduce(("op", op1.name, (x,)), {op1.name: op1}), cmap, ops_dst_map)
                        rhs_v = _sym_reduce(("op", op2.name, (_eval_cross_map(x, cmap, ops_dst_map),)), ops_dst_map)
                        if lhs_v != rhs_v:
                            ok_obs = False
                            break
                else:
                    for x in samples_src[:4]:
                        for y in samples_src[:4]:
                            lhs_v = _eval_cross_map(_sym_reduce(("op", op1.name, (x, y)), {op1.name: op1}), cmap, ops_dst_map)
                            rhs_v = _sym_reduce(
                                ("op", op2.name, (_eval_cross_map(x, cmap, ops_dst_map), _eval_cross_map(y, cmap, ops_dst_map))),
                                ops_dst_map,
                            )
                            if lhs_v != rhs_v:
                                ok_obs = False
                                break
                        if not ok_obs:
                            break
                if not ok_obs:
                    continue

                # Prove via T1.rec.{0} on x : T1!
                if op1.arity == 1:
                    # Goal: ∀ x : T1, Eq T2 (h (op1 x)) (op2 (h x))
                    goal = forall_(
                        T1,
                        apps(const(EQ_NAME, [1]), T2, app(h_c, app(const(op1.name), bvar(0))), app(const(op2.name), app(h_c, bvar(0)))),
                        name="x",
                    )
                    motive = lam(
                        T1,
                        apps(const(EQ_NAME, [1]), T2, app(h_c, app(const(op1.name), bvar(0))), app(const(op2.name), app(h_c, bvar(0)))),
                        name="z",
                    )
                    minors_pf: list[Term] = []
                    ok_all = True
                    for c_idx, c_ar in enumerate(schema_src.arity_sig):
                        ctor_t: SymTerm = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
                        b_lhs = _reduce_hom_expr(("op", op1.name, (ctor_t,)), cmap, op1, ops_dst_map)
                        b_rhs = _sym_reduce(("op", op2.name, (_reduce_hom_expr(ctor_t, cmap, op1, ops_dst_map),)), ops_dst_map)
                        var_to_ast: dict[str, Term] = {}
                        ihs: list[tuple[SymTerm, SymTerm, Term]] = []
                        for i in range(c_ar):
                            x_bv = bvar(2 * c_ar - 1 - i)
                            var_to_ast[f"h_x{i}"] = app(h_c, x_bv)
                            var_to_ast[f"hop_x{i}"] = app(h_c, app(const(op1.name), x_bv))
                            ihs.append((("var", f"hop_x{i}"), ("op", op2.name, (("var", f"h_x{i}"),)), bvar(c_ar - 1 - i)))
                        b_pf = _prove_branch_eq_custom(
                            b_lhs, b_rhs,
                            schema_dst=schema_dst, ops_dst=ops_dst_map, var_to_ast=var_to_ast,
                            ihs=ihs, proved_lemmas_dst=lemmas_dst,
                        )
                        if b_pf is None:
                            ok_all = False
                            break
                        minor = b_pf
                        for i in range(c_ar - 1, -1, -1):
                            xi_bv = bvar(c_ar - 1)
                            ih_ty = apps(const(EQ_NAME, [1]), T2, app(h_c, app(const(op1.name), xi_bv)), app(const(op2.name), app(h_c, xi_bv)))
                            minor = lam(ih_ty, minor, name=f"ih{i}")
                        for i in range(c_ar - 1, -1, -1):
                            minor = lam(T1, minor, name=f"x{i}")
                        minors_pf.append(minor)
                    if not ok_all:
                        continue
                    pf = lam(T1, apps(const(schema_src.rec_name, [0]), motive, *minors_pf, bvar(0)), name="x")
                else:
                    # Goal: ∀ (x y : T1), Eq T2 (h (op1 x y)) (op2 (h x) (h y))
                    goal = forall_(
                        T1,
                        forall_(
                            T1,
                            apps(
                                const(EQ_NAME, [1]), T2,
                                app(h_c, apps(const(op1.name), bvar(1), bvar(0))),
                                apps(const(op2.name), app(h_c, bvar(1)), app(h_c, bvar(0))),
                            ),
                            name="y",
                        ),
                        name="x",
                    )
                    # Inside (x : T1) (y : T1): y = bvar(0), x = bvar(1); inside motive (z : T1): z = bvar(0), y = bvar(1)
                    motive = lam(
                        T1,
                        apps(
                            const(EQ_NAME, [1]), T2,
                            app(h_c, apps(const(op1.name), bvar(0), bvar(1))),
                            apps(const(op2.name), app(h_c, bvar(0)), app(h_c, bvar(1))),
                        ),
                        name="z",
                    )
                    minors_pf = []
                    ok_all = True
                    for c_idx, c_ar in enumerate(schema_src.arity_sig):
                        ctor_t = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
                        b_lhs = _reduce_hom_expr(("op", op1.name, (ctor_t, ("var", "y"))), cmap, op1, ops_dst_map)
                        b_rhs = _sym_reduce(
                            ("op", op2.name, (_reduce_hom_expr(ctor_t, cmap, op1, ops_dst_map), ("var", "h_y"))),
                            ops_dst_map,
                        )
                        y_bv = bvar(2 * c_ar)
                        var_to_ast = {"h_y": app(h_c, y_bv)}
                        ihs = []
                        for i in range(c_ar):
                            x_bv = bvar(2 * c_ar - 1 - i)
                            var_to_ast[f"h_x{i}"] = app(h_c, x_bv)
                            var_to_ast[f"hop_x{i}"] = app(h_c, apps(const(op1.name), x_bv, y_bv))
                            ihs.append(
                                (("var", f"hop_x{i}"), ("op", op2.name, (("var", f"h_x{i}"), ("var", "h_y"))), bvar(c_ar - 1 - i))
                            )
                        b_pf = _prove_branch_eq_custom(
                            b_lhs, b_rhs,
                            schema_dst=schema_dst, ops_dst=ops_dst_map, var_to_ast=var_to_ast,
                            ihs=ihs, proved_lemmas_dst=lemmas_dst,
                        )
                        if b_pf is None:
                            ok_all = False
                            break
                        minor = b_pf
                        for i in range(c_ar - 1, -1, -1):
                            xi_bv = bvar(c_ar - 1)
                            y_at_ih = bvar(c_ar + i)
                            ih_ty = apps(
                                const(EQ_NAME, [1]), T2,
                                app(h_c, apps(const(op1.name), xi_bv, y_at_ih)),
                                apps(const(op2.name), app(h_c, xi_bv), app(h_c, y_at_ih)),
                            )
                            minor = lam(ih_ty, minor, name=f"ih{i}")
                        for i in range(c_ar - 1, -1, -1):
                            minor = lam(T1, minor, name=f"x{i}")
                        minors_pf.append(minor)
                    if not ok_all:
                        continue
                    pf = lam(T1, lam(T1, apps(const(schema_src.rec_name, [0]), motive, *minors_pf, bvar(1)), name="y"), name="x")

                h_thm_name = f"MG.VHom.{hid:04d}"
                res = client.check_decl(prove_decl(h_thm_name, goal, pf), commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    db.record_declaration("theorem", h_thm_name, goal, value_ast=pf, used_axioms=[], origin="abstraction")
                    hom_theorems.append({
                        "name": h_thm_name,
                        "map": cmap.name,
                        "src_type": schema_src.name,
                        "dst_type": schema_dst.name,
                        "op_src": op1.name,
                        "op_dst": op2.name,
                        "arity": op1.arity,
                    })
                    hid += 1

    return maps, hom_theorems
