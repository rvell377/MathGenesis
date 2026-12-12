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


def _sym_reduce(term: SymTerm, ops: dict[str, RecursiveOp], *, fuel: int = 64) -> SymTerm:
    """Generic β/ι normalizer for symbolic terms using only each op's ``T.rec`` branches."""
    if fuel <= 0:
        return term
    tag = term[0]
    if tag == "var":
        return term
    if tag == "ctor":
        return ("ctor", term[1], tuple(_sym_reduce(a, ops, fuel=fuel - 1) for a in term[2]))
    if tag == "op":
        op_name = term[1]
        args = tuple(_sym_reduce(a, ops, fuel=fuel - 1) for a in term[2])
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
                env[f"ih{i}"] = _sym_reduce(ih_call, ops, fuel=fuel - 1)
            body = _sym_subst(op.branch_templates[c_idx], env)
            return _sym_reduce(body, ops, fuel=fuel - 1)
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

    if depth >= 4:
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

    # 5. Single-step rewrite with IH or proved lemma + transitivity
    if depth <= 2:
        # Try rewriting lhs_n via IH
        for ih_l, ih_r, ih_pf in ihs:
            for a, b, pf_ab in ((ih_l, ih_r, ih_pf), (ih_r, ih_l, _symm(ih_l, ih_r, ih_pf))):
                if lhs_n == a:
                    rest = _prove_branch_eq(
                        b, rhs_n,
                        schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas, depth=depth + 1,
                    )
                    if rest is not None:
                        return _trans(lhs_n, b, rhs_n, pf_ab, rest)
        # Try rewriting lhs_n via a proved lemma
        for lem in proved_lemmas:
            if lem.schema_name != schema.name:
                continue
            for forward in (True, False):
                pat_l = lem.lhs_sym if forward else lem.rhs_sym
                pat_r = lem.rhs_sym if forward else lem.lhs_sym
                sub = {}
                if _match_pattern(pat_l, lhs_n, sub) and all(f"v{i}" in sub for i in range(lem.num_vars)):
                    mid = _sym_reduce(_sym_subst(pat_r, sub), ops)
                    if mid == lhs_n:
                        continue
                    arg_asts = [_to_ast(sub[f"v{i}"]) for i in range(lem.num_vars)]
                    pf_step = apps(const(lem.name), *arg_asts)
                    if not forward:
                        pf_step = _symm(_sym_subst(lem.lhs_sym, sub), _sym_subst(lem.rhs_sym, sub), pf_step)
                    rest = _prove_branch_eq(
                        mid, rhs_n,
                        schema=schema, ops=ops, var_map=var_map, ihs=ihs, proved_lemmas=proved_lemmas, depth=depth + 1,
                    )
                    if rest is not None:
                        return _trans(lhs_n, mid, rhs_n, pf_step, rest)

    return None


def prove_equation_by_induction(
    schema: InfiniteSchema,
    ops: dict[str, RecursiveOp],
    num_vars: int,
    lhs_sym: SymTerm,
    rhs_sym: SymTerm,
    proved_lemmas: list[ProvedEquation],
    *,
    allow_induction: bool = True,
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

    # 1. Try structural induction on each variable v_idx
    for v_idx in range(num_vars):
        v_name = f"v{v_idx}"
        # Outer binders: all variables v0..v_{num_vars-1}
        # Motive: fun (z : T) => Eq T lhs[v_idx := z] rhs[v_idx := z]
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
            # Inside minor: binders are x0..x_{c_ar-1}, ih0..ih_{c_ar-1} (2*c_ar inner binders)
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
                ok_all = False
                break

            # Wrap minor with lambdas: x0..x_{c_ar-1}, ih0..ih_{c_ar-1}
            minor = b_pf
            for i in range(c_ar - 1, -1, -1):
                # Type of ih_i at depth (c_ar + i): x0..x_{c_ar-1} are at offsets i+c_ar-1..i
                ih_ty_vmap = {f"v{j}": (num_vars - 1 - j) + (c_ar + i) for j in range(num_vars)}
                ih_ty_vmap[v_name] = (c_ar + i) - 1 - i  # points to x_i!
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
            rec_app = apps(const(schema.rec_name, [0]), motive, *minors, bvar(num_vars - 1 - v_idx))
            pf = rec_app
            for i in range(num_vars - 1, -1, -1):
                pf = lam(T, pf, name=f"v{i}")
            return pf, f"structural_induction_v{v_idx}"

    return None, "unsolved"


def discover_infinite_theorems(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: list[RecursiveOp],
    *,
    max_rounds: int = 2,
    start_thm_id: int = 1,
    allow_induction: bool = True,
    allow_lemma_reuse: bool = True,
) -> tuple[list[ProvedEquation], int]:
    """Multi-round structural induction discovery: lemmas proved in round 1 aid round 2."""
    ops_map = {o.name: o for o in ops}
    proposals = propose_equations_by_testing(schema, ops)
    proved: list[ProvedEquation] = []
    proved_keys: set[tuple[int, SymTerm, SymTerm]] = set()
    next_id = start_thm_id
    rounds = max_rounds if allow_lemma_reuse else 1

    for _round in range(rounds):
        new_in_round = 0
        for nv, lhs_sym, rhs_sym, goal_ast in proposals:
            key = (nv, lhs_sym, rhs_sym)
            if key in proved_keys:
                continue
            lemma_pool = proved if allow_lemma_reuse else []
            pf, method = prove_equation_by_induction(
                schema, ops_map, nv, lhs_sym, rhs_sym, lemma_pool, allow_induction=allow_induction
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
        if new_in_round == 0:
            break

    return proved, len(proposals)
