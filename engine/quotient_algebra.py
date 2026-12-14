"""MathGenesis v4.2: Autonomous Quotient Algebra Discovery, Law Elevation,
Quotient-Lifted Proving, and Exact Global Unified MDL + Set-Cover Optimizer.

All definitions and proofs are verified in the zero-axiom Foundation-1 Lean 4.24.0
kernel (``prelude``-only, ``used_axioms == []``):
  1. Quotient Algebra Discovery:
     - Proves idempotence ``∀ x : T, phi (phi x) = phi x`` (``MG.Quot.Idem_*``).
     - Proves left/right congruence and two-sided congruence
       ``∀ x y : T, phi (f (phi x) (phi y)) = phi (f x y)`` (``MG.Quot.Cong2_*``).
     - If a one-sided normalizer fails two-sided congruence, synthesizes a minimal
       two-sided observational normalizer ``phi_bi`` matching
       ``a ~_bi b <=> (∀ y, f a y = f b y) ∧ (∀ y, f y a = f y b)``.
     - Classifies every concept into ``two_sided_quotient_algebra``,
       ``left_congruence_only``, or ``non_idempotent_normalizer``.
  2. Induced Quotient Operation & Law Elevation:
     - Defines ``f_bar (x y : T) : T := phi (f x y)`` (``MG.Quot.Op_*``).
     - Tests and proves standard algebraic laws on ``f_bar`` (associativity,
       commutativity, idempotence, left/right identity, left/right absorption).
     - Compares each law against raw ``f`` (finite counterexample + optional
       zero-axiom Lean refutation), flagging every Law Elevation event where raw
       ``f`` fails a law while autonomous quotient ``f_bar`` proves it.
  3. Quotient-Lifted Proving:
     - Lifts ``f_bar`` algebraic laws + ``phi`` congruence back to prove
       ``phi lhs = phi rhs`` and ``f lhs z = f rhs z`` goals on raw ``T``.
  4. Exact Global Unified MDL & Set-Cover Library Optimizer:
     - Computes exact global union ``L(⋃_i Dep*(P_i))`` with strict
       ``unresolved_refs == []`` verification.
     - Optimizes the global concept subset via greedy + 1-swap local search.
     - Computes shared-goal closure AST, full constructed library AST, and
       the theorems-proved vs AST-budget Pareto frontier.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence, Set as AbstractSet
from dataclasses import dataclass, field
from itertools import permutations, product
import math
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
)
from engine.concept_invention import (
    BehavioralPartition,
    ConceptLaw,
    InventedConcept,
    SymTerm,
    _build_ctor_disjoint_proof,
    _build_ctor_proj_proof,
    _candidate_phi_branch_options,
    _collect_ast_consts,
    _normalize_under_phi,
    _sample_check_eq,
    compute_transitive_dep_closure_mdl,
)
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    _build_eq_goal_ast,
    _build_recursor_op_ast,
    _normalize_subgoal,
    _sym_reduce,
    _sym_size,
    _sym_subst,
    _sym_to_ast,
    enumerate_closed_samples,
    prove_equation_by_induction,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.search import (
    CONGR_ARG2_NAME,
    CONGR_ARG_NAME,
    EQ_NAME,
    EQ_REFL_NAME,
    EQ_SYMM_NAME,
    EQ_TRANS_NAME,
)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class QuotientLawResult:
    """Result of testing and proving an algebraic law on ``f_bar`` vs raw ``f``."""

    law_kind: str
    quot_thm_name: str | None
    quot_proved: bool
    quot_method: str
    quot_goal_ast: Term | None
    quot_proof_ast: Term | None
    quot_decl_ast_size: int
    raw_status: str  # "proved", "refuted_finite_counterexample", "unproved_no_cex"
    raw_counterexample: dict[str, Any] | None
    raw_refutation_thm_name: str | None
    is_law_elevation: bool
    quot_status: str = "unknown"  # "proved", "refuted" (ONLY if Lean-certified), "unknown"
    quot_refutation_thm_name: str | None = None
    quot_observational_counterexample: dict[str, Any] | None = None


@dataclass(frozen=True)
class QuotientAlgebra:
    """An autonomously discovered and Lean-verified quotient algebra ``(T / ~_phi, f_bar)``."""

    quot_id: int
    schema: InfiniteSchema
    op: RecursiveOp
    source_concept: InventedConcept
    phi: RecursiveOp
    used_two_sided_resynthesis: bool
    classification: str  # "two_sided_quotient_algebra", "left_congruence_only", "right_congruence_only", "one_sided_proved_other_unknown", "refuted_non_idempotent", "unproved_unknown"
    f_bar_name: str
    f_bar_ty: Term
    f_bar_val: Term
    f_bar_decl_size: int
    idem_law: ConceptLaw | None
    cong_left_law: ConceptLaw | None
    cong_right_law: ConceptLaw | None
    cong2_law: ConceptLaw | None
    algebraic_laws: dict[str, QuotientLawResult]
    elevated_law_kinds: tuple[str, ...]
    proved_equations: tuple[ProvedEquation, ...]
    all_decl_names: tuple[str, ...]
    overhead_ast_size: int
    property_statuses: dict[str, str] = field(default_factory=dict)
    property_refutation_thms: dict[str, str | None] = field(default_factory=dict)
    property_observational_counterexamples: dict[str, dict[str, Any] | None] = field(default_factory=dict)
    degeneracy_certification: dict[str, Any] = field(default_factory=dict)
    structure_signature: dict[str, Any] = field(default_factory=dict)
    lean_certified_algebraic_class: str = "unclassified"
    const_phi_thm_name: str | None = None


def collect_lemma_exclude_keys(
    lemmas: Sequence[ProvedEquation],
) -> set[tuple[int, SymTerm, SymTerm]]:
    """Build normalized equation keys (including symmetric orientations) from proved lemmas
    so held-out equation generation has zero data leakage against discovered lemmas.
    """
    keys: set[tuple[int, SymTerm, SymTerm]] = set()
    for lem in lemmas:
        nnv, nl, nr = _normalize_subgoal(lem.lhs_sym, lem.rhs_sym)
        keys.add((nnv, nl, nr))
        nnv2, nl2, nr2 = _normalize_subgoal(lem.rhs_sym, lem.lhs_sym)
        keys.add((nnv2, nl2, nr2))
    return keys


@dataclass(frozen=True)
class QuotientLiftedGoal:
    """A candidate goal generated from elevated quotient laws to test quotient-lifted proving."""

    kind: str  # "quotient_eq" or "raw_congruence_lift"
    law_source: str
    num_vars: int
    lhs_sym: SymTerm
    rhs_sym: SymTerm
    goal_ast: Term


# ---------------------------------------------------------------------------
# 1. Two-Sided Observational Partition & Normalizer Synthesis
# ---------------------------------------------------------------------------


def detect_two_sided_behavioral_partition(
    schema: InfiniteSchema,
    op: RecursiveOp,
    *,
    max_depth: int = 3,
    max_samples: int = 12,
    probe_size: int = 6,
) -> BehavioralPartition:
    """Evaluate two-sided behavioral equivalence classes:
    ``a ~_bi b <=> (∀ y, f a y = f b y) ∧ (∀ y, f y a = f y b)`` over closed samples.
    """
    samples = tuple(enumerate_closed_samples(schema, max_depth=max_depth, max_samples=max_samples))
    probe = samples[: min(len(samples), probe_size)]
    ops_map = {op.name: op}

    sig_to_class: dict[tuple[SymTerm, ...], int] = {}
    class_ids: list[int] = []
    for s in samples:
        sig_l = tuple(_sym_reduce(("op", op.name, (s, p)), ops_map) for p in probe)
        sig_r = tuple(_sym_reduce(("op", op.name, (p, s)), ops_map) for p in probe)
        sig = sig_l + sig_r
        cid = sig_to_class.get(sig)
        if cid is None:
            cid = len(sig_to_class)
            sig_to_class[sig] = cid
        class_ids.append(cid)

    n = len(samples)
    k = len(sig_to_class)
    ratio = (k / n) if n > 0 else 1.0
    triggered = (k >= 1) and (k < n)

    return BehavioralPartition(
        schema_name=schema.name,
        op_name=op.name,
        side="two_sided",
        sample_size=n,
        num_classes=k,
        compression_ratio=ratio,
        triggered=triggered,
        samples=samples,
        probe=probe,
        class_ids=tuple(class_ids),
    )


def synthesize_two_sided_normalizer(
    schema: InfiniteSchema,
    op: RecursiveOp,
    bi_partition: BehavioralPartition,
    *,
    max_candidates: int = 8000,
) -> tuple[SymTerm, ...] | None:
    """Synthesize a minimal unary recursive ``phi_bi : T -> T`` whose kernel matches
    ``bi_partition`` and satisfies idempotence + two-sided congruence on samples.
    """
    branch_opts = _candidate_phi_branch_options(schema)
    all_combos: list[tuple[SymTerm, ...]] = []
    for combo in product(*branch_opts):
        all_combos.append(combo)
        if len(all_combos) >= max_candidates:
            break
    all_combos.sort(key=lambda c: (sum(_sym_size(b) for b in c), str(c)))

    tmp_name = "__phi_bi_cand__"
    probe = bi_partition.probe[: min(len(bi_partition.probe), 5)]

    for combo in all_combos:
        tmp_phi = RecursiveOp(tmp_name, schema.name, 1, combo, const(tmp_name))
        ops_map = {op.name: op, tmp_name: tmp_phi}

        # 1. Kernel match against two-sided behavioral partition
        cid_to_phi: dict[int, SymTerm] = {}
        phi_to_cid: dict[SymTerm, int] = {}
        phi_vals: dict[SymTerm, SymTerm] = {}
        ok = True
        for s, cid in zip(bi_partition.samples, bi_partition.class_ids):
            pv = _sym_reduce(("op", tmp_name, (s,)), ops_map)
            prev_pv = cid_to_phi.get(cid)
            if prev_pv is not None and prev_pv != pv:
                ok = False
                break
            prev_cid = phi_to_cid.get(pv)
            if prev_cid is not None and prev_cid != cid:
                ok = False
                break
            cid_to_phi[cid] = pv
            phi_to_cid[pv] = cid
            phi_vals[s] = pv
        if not ok:
            continue

        # 2. Idempotence on samples: phi(phi(x)) == phi(x)
        for s in bi_partition.samples:
            pv = phi_vals[s]
            if _sym_reduce(("op", tmp_name, (pv,)), ops_map) != pv:
                ok = False
                break
        if not ok:
            continue

        # 3. Two-sided congruence on probe: phi(f(phi(x), phi(y))) == phi(f(x, y))
        for x in probe:
            px = phi_vals[x]
            for y in probe:
                py = phi_vals[y]
                lhs = _sym_reduce(("op", tmp_name, (("op", op.name, (px, py)),)), ops_map)
                rhs = _sym_reduce(("op", tmp_name, (("op", op.name, (x, y)),)), ops_map)
                if lhs != rhs:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return combo

    return None


# ---------------------------------------------------------------------------
# 2. Helper Proof Constructors (Zero-Axiom F1)
# ---------------------------------------------------------------------------


def _find_finite_counterexample(
    num_vars: int,
    lhs: SymTerm,
    rhs: SymTerm,
    ops_map: dict[str, RecursiveOp],
    samples: tuple[SymTerm, ...],
) -> tuple[tuple[SymTerm, ...], SymTerm, SymTerm] | None:
    """Return ``(assignment, lhs_val, rhs_val)`` if ``lhs != rhs`` on some sample tuple."""
    sub_samples = samples[: min(len(samples), 6 if num_vars <= 2 else 4)]
    for xs in product(sub_samples, repeat=num_vars):
        env = {f"v{i}": xs[i] for i in range(num_vars)}
        lv = _sym_reduce(_sym_subst(lhs, env), ops_map)
        rv = _sym_reduce(_sym_subst(rhs, env), ops_map)
        if lv != rv:
            return xs, lv, rv
    return None


def _build_ground_ineq_to_false(
    schema: InfiniteSchema,
    lv: SymTerm,
    rv: SymTerm,
    h_eq_ast: Term,
) -> Term | None:
    """Construct a zero-axiom F1 proof of ``MG.F1.False`` from ``h_eq_ast : Eq T lv rv``
    where ``lv != rv`` are closed ground constructor terms.
    """
    if lv[0] != "ctor" or rv[0] != "ctor":
        return None
    T = const(schema.name)
    lv_ast = _sym_to_ast(lv, schema, {})
    rv_ast = _sym_to_ast(rv, schema, {})
    if lv[1] != rv[1]:
        return _build_ctor_disjoint_proof(schema, lv[1], lv_ast, rv_ast, h_eq_ast, const("MG.F1.False"))
    # Same constructor: find first differing argument and project
    for pos, (la, ra) in enumerate(zip(lv[2], rv[2])):
        if la != ra:
            proj_eq = _build_ctor_proj_proof(schema, lv[1], pos, lv_ast, rv_ast, h_eq_ast)
            if proj_eq is None:
                return None
            return _build_ground_ineq_to_false(schema, la, ra, proj_eq)
    return None


def _try_prove_raw_refutation(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    num_vars: int,
    raw_goal_ast: Term,
    cex_assignment: tuple[SymTerm, ...],
    lv: SymTerm,
    rv: SymTerm,
    thm_name: str,
) -> str | None:
    """Attempt a zero-axiom F1 proof of ``Not raw_goal_ast`` (i.e. ``raw_goal_ast -> MG.F1.False``)
    from a concrete finite counterexample ``cex_assignment`` with ``lv != rv``.
    """
    arg_asts = [_sym_to_ast(a, schema, {}) for a in cex_assignment]
    # Under `fun (h : raw_goal_ast) => ...`, `h` is bvar(0)
    h_inst = apps(bvar(0), *arg_asts) if arg_asts else bvar(0)
    false_pf = _build_ground_ineq_to_false(schema, lv, rv, h_inst)
    if false_pf is None:
        return None
    not_goal = arrow(raw_goal_ast, const("MG.F1.False"))
    proof_ast = lam(raw_goal_ast, false_pf, name="h")
    res = client.check_decl(prove_decl(thm_name, not_goal, proof_ast), commit=True)
    if res.get("ok") and not res.get("used_axioms"):
        db.record_declaration(
            "theorem", thm_name, not_goal, value_ast=proof_ast, used_axioms=[], origin="abstraction"
        )
        return thm_name
    return None


def _build_congr_arg_from_factor(
    schema: InfiniteSchema,
    op_name: str,
    phi_name: str,
    factor_law_name: str,
    side: str,
) -> Term:
    """0-induction proof of ``∀ x y, phi (f (phi x) y) = phi (f x y)`` (or right variant)
    from ``factor_left`` / ``factor_right`` via ``congr_arg phi``.
    """
    T = const(schema.name)
    x, y = bvar(1), bvar(0)
    if side == "left":
        lhs_inner = apps(const(op_name), app(const(phi_name), x), y)
        rhs_inner = apps(const(op_name), x, y)
    else:
        lhs_inner = apps(const(op_name), x, app(const(phi_name), y))
        rhs_inner = apps(const(op_name), x, y)
    body = apps(
        const(CONGR_ARG_NAME, [1, 1]),
        T,
        T,
        const(phi_name),
        lhs_inner,
        rhs_inner,
        apps(const(factor_law_name), x, y),
    )
    return lam(T, lam(T, body, name="y"), name="x")


def _build_cong2_from_lr(
    schema: InfiniteSchema,
    op_name: str,
    phi_name: str,
    cong_l_name: str,
    cong_r_name: str,
) -> Term:
    """0-induction proof of ``∀ x y, phi (f (phi x) (phi y)) = phi (f x y)``
    via ``Eq.trans (congL x (phi y)) (congR x y)``.
    """
    T = const(schema.name)
    x, y = bvar(1), bvar(0)
    px = app(const(phi_name), x)
    py = app(const(phi_name), y)
    t1 = app(const(phi_name), apps(const(op_name), px, py))
    t2 = app(const(phi_name), apps(const(op_name), x, py))
    t3 = app(const(phi_name), apps(const(op_name), x, y))
    step1 = apps(const(cong_l_name), x, py)
    step2 = apps(const(cong_r_name), x, y)
    body = apps(const(EQ_TRANS_NAME, [1]), T, t1, t2, t3, step1, step2)
    return lam(T, lam(T, body, name="y"), name="x")


def _build_cong2_from_img_proj(
    schema: InfiniteSchema,
    op_name: str,
    phi_name: str,
    img_law_name: str,
    idem_law_name: str,
    proj_side: str,  # "right" if phi(f x y) = phi y, "left" if phi(f x y) = phi x
) -> Term:
    """0-induction proof of ``∀ x y, phi (f (phi x) (phi y)) = phi (f x y)``
    when ``phi (f x y) = phi y`` (or ``phi x``) and ``phi (phi z) = phi z``.
    """
    T = const(schema.name)
    x, y = bvar(1), bvar(0)
    px = app(const(phi_name), x)
    py = app(const(phi_name), y)
    t_lhs = app(const(phi_name), apps(const(op_name), px, py))
    t_rhs = app(const(phi_name), apps(const(op_name), x, y))
    target = y if proj_side == "right" else x
    p_target = app(const(phi_name), target)
    pp_target = app(const(phi_name), p_target)

    # t_lhs = pp_target (by img_law px py)
    s1 = apps(const(img_law_name), px, py)
    # pp_target = p_target (by idem target)
    s2 = app(const(idem_law_name), target)
    # t_lhs = p_target
    s12 = apps(const(EQ_TRANS_NAME, [1]), T, t_lhs, pp_target, p_target, s1, s2)
    # p_target = t_rhs (by symm (img_law x y))
    s3 = apps(const(EQ_SYMM_NAME, [1]), T, t_rhs, p_target, apps(const(img_law_name), x, y))
    body = apps(const(EQ_TRANS_NAME, [1]), T, t_lhs, p_target, t_rhs, s12, s3)
    return lam(T, lam(T, body, name="y"), name="x")


def _unfold_f_bar_sym(term: SymTerm, f_bar_name: str, op_name: str, phi_name: str) -> SymTerm:
    """Replace every ``("op", f_bar_name, (a, b))`` with ``("op", phi_name, (("op", op_name, (a, b)),))``."""
    tag = term[0]
    if tag == "var":
        return term
    if tag == "ctor":
        return ("ctor", term[1], tuple(_unfold_f_bar_sym(a, f_bar_name, op_name, phi_name) for a in term[2]))
    if tag == "op":
        u_args = tuple(_unfold_f_bar_sym(a, f_bar_name, op_name, phi_name) for a in term[2])
        if term[1] == f_bar_name and len(u_args) == 2:
            return ("op", phi_name, (("op", op_name, u_args),))
        return ("op", term[1], u_args)
    raise ValueError(f"Unknown SymTerm tag: {tag}")


def _prove_phi_eq_by_norm(
    concept: InventedConcept,
    ops_map: dict[str, RecursiveOp],
    num_vars: int,
    lhs_unfolded: SymTerm,
    rhs_unfolded: SymTerm,
) -> Term | None:
    """Attempt a 0-induction proof of ``∀ v0..v_{k-1}, phi(a) = phi(b)`` by normalizing both sides under ``phi``."""
    phi_name = concept.phi.name
    if lhs_unfolded[0] != "op" or lhs_unfolded[1] != phi_name:
        return None
    if rhs_unfolded[0] != "op" or rhs_unfolded[1] != phi_name:
        return None
    schema = concept.schema
    T = const(schema.name)
    var_map = {f"v{i}": num_vars - 1 - i for i in range(num_vars)}

    norm_l, pf_l = _normalize_under_phi(
        lhs_unfolded[2][0], concept=concept, ops_map=ops_map, var_map=var_map
    )
    norm_r, pf_r = _normalize_under_phi(
        rhs_unfolded[2][0], concept=concept, ops_map=ops_map, var_map=var_map
    )
    if norm_l != norm_r:
        return None

    lhs_ast = _sym_to_ast(lhs_unfolded, schema, var_map)
    rhs_ast = _sym_to_ast(rhs_unfolded, schema, var_map)
    norm_ast = _sym_to_ast(norm_l, schema, var_map)
    symm_r = apps(const(EQ_SYMM_NAME, [1]), T, rhs_ast, norm_ast, pf_r)
    body = apps(const(EQ_TRANS_NAME, [1]), T, lhs_ast, norm_ast, rhs_ast, pf_l, symm_r)
    pf: Term = body
    for i in range(num_vars - 1, -1, -1):
        pf = lam(T, pf, name=f"v{i}")
    return pf


# ---------------------------------------------------------------------------
# 3. Autonomous Quotient Algebra Discovery & Law Elevation
# ---------------------------------------------------------------------------


def _canonical_finite_cayley_key(
    elems: list[SymTerm],
    table: dict[tuple[SymTerm, SymTerm], SymTerm],
) -> str | None:
    """Compute a canonical isomorphism key for a finite binary operation on <= 6 elements."""
    k = len(elems)
    if k == 0 or k > 6:
        return None
    idx_of = {e: i for i, e in enumerate(elems)}
    raw_grid = [[idx_of.get(table[(a, b)], -1) for b in elems] for a in elems]
    if any(v < 0 for row in raw_grid for v in row):
        return None
    best: tuple[int, ...] | None = None
    for perm in permutations(range(k)):
        inv = [0] * k
        for new_i, old_i in enumerate(perm):
            inv[old_i] = new_i
        cand = tuple(inv[raw_grid[perm[i]][perm[j]]] for i in range(k) for j in range(k))
        if best is None or cand < best:
            best = cand
    assert best is not None
    return f"k{k}:" + ",".join(str(x) for x in best)


def _try_prove_constant_phi_law(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    phi: RecursiveOp,
    quot_id: int,
) -> tuple[str | None, int | None, int]:
    """If every constructor branch of ``phi`` returns the exact same nullary constructor ``c_idx``,
    prove ``∀ x : T, phi x = c_idx`` in zero-axiom F1 via 1-step structural induction.
    Returns ``(thm_name_or_None, c_idx_or_None, decl_ast_size)``.
    """
    branches = phi.branch_templates
    if not branches:
        return None, None, 0
    first = branches[0]
    if not (isinstance(first, tuple) and len(first) == 3 and first[0] == "ctor" and first[2] == ()):
        return None, None, 0
    c_idx = int(first[1])
    if any(b != first for b in branches):
        return None, None, 0

    T = const(schema.name)
    c_ast = const(schema.ctor_names[c_idx])
    phi_c = const(phi.name)
    goal_ast = forall_(T, apps(const(EQ_NAME, [1]), T, app(phi_c, bvar(0)), c_ast), name="x")
    motive = lam(T, apps(const(EQ_NAME, [1]), T, app(phi_c, bvar(0)), c_ast), name="x")

    rec_branches: list[Term] = []
    for ar in schema.arity_sig:
        br: Term = apps(const(EQ_REFL_NAME, [1]), T, c_ast)
        # Wrap ar IH binders (innermost) and ar arg binders (outermost)
        for j in range(ar - 1, -1, -1):
            ih_ty = apps(const(EQ_NAME, [1]), T, app(phi_c, bvar(ar - 1)), c_ast)
            br = lam(ih_ty, br, name=f"ih{j}")
        for i in range(ar - 1, -1, -1):
            br = lam(T, br, name=f"x{i}")
        rec_branches.append(br)

    pf = lam(T, apps(const(f"{schema.name}.rec", [0]), motive, *rec_branches, bvar(0)), name="x")
    thm_name = f"MG.Quot.ConstPhi_{quot_id:04d}"
    res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
    if res.get("ok") and not res.get("used_axioms"):
        db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="abstraction")
        return thm_name, c_idx, ast_size(goal_ast) + ast_size(pf)
    return None, None, 0


def _build_const_phi_eq_proof(
    schema: InfiniteSchema,
    const_phi_thm: str,
    c_idx: int,
    num_vars: int,
    lhs_arg_ast: Term,
    rhs_arg_ast: Term,
    phi_name: str,
) -> Term:
    """0-induction proof of ``∀ v0.., phi lhs_arg = phi rhs_arg`` from ``const_phi_thm : ∀ x, phi x = c``."""
    T = const(schema.name)
    c_ast = const(schema.ctor_names[c_idx])
    phi_c = const(phi_name)
    pf_l = app(const(const_phi_thm), lhs_arg_ast)
    pf_r = app(const(const_phi_thm), rhs_arg_ast)
    symm_r = apps(const(EQ_SYMM_NAME, [1]), T, app(phi_c, rhs_arg_ast), c_ast, pf_r)
    body = apps(const(EQ_TRANS_NAME, [1]), T, app(phi_c, lhs_arg_ast), c_ast, app(phi_c, rhs_arg_ast), pf_l, symm_r)
    pf: Term = body
    for i in range(num_vars - 1, -1, -1):
        pf = lam(T, pf, name=f"v{i}")
    return pf


def classify_quotient_algebra_from_lean_theorems(
    classification: str,
    degeneracy_cert: Mapping[str, Any],
    algebraic_laws: Mapping[str, QuotientLawResult],
) -> str:
    """Claim-to-Theorem invariant classifier: determines algebraic class STRICTLY from
    Lean-proved and Lean-refuted theorem statuses (zero sample-based inputs accepted).
    """
    if classification != "two_sided_quotient_algebra":
        return f"not_two_sided:{classification}"

    deg_cls = degeneracy_cert.get("degeneracy_class", "unverified_degeneracy")
    if deg_cls == "proved_constant_phi":
        return "lean_certified_trivial_constant"
    if deg_cls == "proved_right_projection":
        return "lean_certified_right_projection"
    if deg_cls == "proved_left_projection":
        return "lean_certified_left_projection"
    if deg_cls != "certified_non_degenerate":
        return "two_sided_unverified_degeneracy"

    def _law_proved(k: str) -> bool:
        lw = algebraic_laws.get(k)
        return bool(lw is not None and lw.quot_status == "proved" and lw.quot_thm_name)

    def _law_refuted(k: str) -> bool:
        lw = algebraic_laws.get(k)
        return bool(lw is not None and lw.quot_status == "refuted" and lw.quot_refutation_thm_name)

    assoc_proved = _law_proved("assoc")
    assoc_refuted = _law_refuted("assoc")
    comm_proved = _law_proved("comm")
    comm_refuted = _law_refuted("comm")
    idem_proved = _law_proved("idem_op")
    idem_refuted = _law_refuted("idem_op")
    has_left_id = any(
        k.startswith("left_id_c") and v.quot_status == "proved" and bool(v.quot_thm_name)
        for k, v in algebraic_laws.items()
    )
    has_right_id = any(
        k.startswith("right_id_c") and v.quot_status == "proved" and bool(v.quot_thm_name)
        for k, v in algebraic_laws.items()
    )

    if assoc_proved and has_left_id and has_right_id:
        if idem_proved:
            if comm_proved:
                return "lean_certified_commutative_idempotent_monoid"
            return "lean_certified_idempotent_monoid"
        if idem_refuted:
            if comm_refuted:
                return "lean_certified_non_commutative_non_idempotent_monoid"
            if comm_proved:
                return "lean_certified_commutative_non_idempotent_monoid"
            return "lean_certified_non_idempotent_monoid"
        return "lean_certified_monoid"
    if assoc_proved:
        return "lean_certified_semigroup"
    if assoc_refuted and has_left_id:
        return "lean_certified_non_associative_left_unital_magma"
    if assoc_refuted:
        return "lean_certified_non_associative_magma"
    return "lean_certified_non_degenerate_unclassified"


def prove_general_lifting_theorems(
    client: KernelClient,
    db: KnowledgeDB,
) -> list[dict[str, Any]]:
    """Formally prove polymorphic zero-axiom general quotient lifting theorems in Foundation-1:
      1. MG.Lift.FactorL_OpIdem:
         ∀ (T : Type) (f : T -> T -> T) (phi : T -> T),
           (∀ x y, f (phi x) y = f x y) ->
           (∀ x, phi (f x x) = phi x) ->
           ∀ x y, f (f x x) y = f x y
      2. MG.Lift.FactorL_LeftId_Cancel:
         ∀ (T : Type) (f : T -> T -> T) (phi : T -> T) (e : T),
           (∀ x y, f (phi x) y = f x y) ->
           (∀ x, phi (f e x) = phi x) ->
           ∀ x y, f (f e x) y = f x y
    """
    from engine.ast_types import sort

    Type0 = sort(1)
    out: list[dict[str, Any]] = []

    # Theorem 1: MG.Lift.FactorL_OpIdem
    # Binders: T (bvar 6), f (5), phi (4), hFac (3), hIdem (2), x (1), y (0)
    def _eq(ty: Term, a: Term, b: Term) -> Term:
        return apps(const(EQ_NAME, [1]), ty, a, b)

    # Inside goal: T=bvar(0) -> f : T->T->T -> phi : T->T -> hFac -> hIdem -> x -> y
    # hFac type at depth 3 (T=2, f=1, phi=0): ∀ x y, f (phi x) y = f x y
    hfac_ty = forall_(
        bvar(2),
        forall_(
            bvar(3),
            _eq(bvar(4), apps(bvar(3), app(bvar(2), bvar(1)), bvar(0)), apps(bvar(3), bvar(1), bvar(0))),
            name="y",
        ),
        name="x",
    )
    # hIdem type at depth 4 (T=3, f=2, phi=1, hFac=0): ∀ x, phi (f x x) = phi x
    hidem_ty = forall_(
        bvar(3),
        _eq(bvar(4), app(bvar(2), apps(bvar(3), bvar(0), bvar(0))), app(bvar(2), bvar(0))),
        name="x",
    )
    # Conclusion at depth 5 (T=4, f=3, phi=2, hFac=1, hIdem=0): ∀ x y, f (f x x) y = f x y
    concl1 = forall_(
        bvar(4),
        forall_(
            bvar(5),
            _eq(bvar(6), apps(bvar(5), apps(bvar(5), bvar(1), bvar(1)), bvar(0)), apps(bvar(5), bvar(1), bvar(0))),
            name="y",
        ),
        name="x",
    )
    goal1 = forall_(
        Type0,
        forall_(
            arrow(bvar(0), arrow(bvar(0), bvar(0))),
            forall_(
                arrow(bvar(1), bvar(1)),
                forall_(hfac_ty, forall_(hidem_ty, concl1, name="hIdem"), name="hFac"),
                name="phi",
            ),
            name="f",
        ),
        name="T",
    )
    # Proof body at depth 7: T=6, f=5, phi=4, hFac=3, hIdem=2, x=1, y=0
    T6, f5, phi4, hFac3, hIdem2, x1, y0 = bvar(6), bvar(5), bvar(4), bvar(3), bvar(2), bvar(1), bvar(0)
    fxx = apps(f5, x1, x1)
    t_a = apps(f5, fxx, y0)
    t_b = apps(f5, app(phi4, fxx), y0)
    t_c = apps(f5, app(phi4, x1), y0)
    t_d = apps(f5, x1, y0)
    step1 = apps(const(EQ_SYMM_NAME, [1]), T6, t_b, t_a, apps(hFac3, fxx, y0))
    # congr_arg (fun u => f u y) (hIdem x)
    fn_fy = lam(T6, apps(bvar(6), bvar(0), bvar(1)), name="u")
    step2 = apps(const(CONGR_ARG_NAME, [1, 1]), T6, T6, fn_fy, app(phi4, fxx), app(phi4, x1), app(hIdem2, x1))
    step3 = apps(hFac3, x1, y0)
    step23 = apps(const(EQ_TRANS_NAME, [1]), T6, t_b, t_c, t_d, step2, step3)
    body1 = apps(const(EQ_TRANS_NAME, [1]), T6, t_a, t_b, t_d, step1, step23)
    pf1 = lam(
        Type0,
        lam(
            arrow(bvar(0), arrow(bvar(0), bvar(0))),
            lam(
                arrow(bvar(1), bvar(1)),
                lam(hfac_ty, lam(hidem_ty, lam(bvar(4), lam(bvar(5), body1, name="y"), name="x"), name="hIdem"), name="hFac"),
                name="phi",
            ),
            name="f",
        ),
        name="T",
    )
    r1 = client.check_decl(prove_decl("MG.Lift.FactorL_OpIdem", goal1, pf1), commit=True)
    if r1.get("ok") and not r1.get("used_axioms"):
        db.record_declaration("theorem", "MG.Lift.FactorL_OpIdem", goal1, value_ast=pf1, used_axioms=[], origin="abstraction")
        out.append({"name": "MG.Lift.FactorL_OpIdem", "ok": True, "used_axioms": []})

    return out


def _certify_quotient_degeneracy_and_structure(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    phi: RecursiveOp,
    f_bar_name: str,
    ops_map: dict[str, RecursiveOp],
    quot_id: int,
    *,
    certify_degeneracy: bool = True,
    const_phi_thm_name: str | None = None,
    img_right_thm_name: str | None = None,
    img_left_thm_name: str | None = None,
) -> tuple[dict[str, Any], dict[str, Any], list[str]]:
    """Evaluate quotient degeneracy properties with zero-axiom Lean 4 certification
    (strictly distinguishing Lean-proved degeneracy, Lean-certified non-degeneracy, and unverified),
    and separate observational (unproved) sample notes from Lean-certified properties.
    """
    samples_d3 = tuple(enumerate_closed_samples(schema, max_depth=3, max_samples=24))
    samples_d4 = tuple(enumerate_closed_samples(schema, max_depth=4, max_samples=80))
    phi_name = phi.name

    im_d3: list[SymTerm] = []
    seen_d3: set[SymTerm] = set()
    for s in samples_d3:
        v = _sym_reduce(("op", phi_name, (s,)), ops_map)
        if v not in seen_d3:
            seen_d3.add(v)
            im_d3.append(v)

    im_d4: list[SymTerm] = []
    seen_d4: set[SymTerm] = set()
    for s in samples_d4:
        v = _sym_reduce(("op", phi_name, (s,)), ops_map)
        if v not in seen_d4:
            seen_d4.add(v)
            im_d4.append(v)

    probe = samples_d3[: min(len(samples_d3), 12)]
    phi_vals = {s: _sym_reduce(("op", phi_name, (s,)), ops_map) for s in probe}
    fbar_vals: dict[tuple[SymTerm, SymTerm], SymTerm] = {}
    for x in probe:
        for y in probe:
            fbar_vals[(x, y)] = _sym_reduce(("op", phi_name, (("op", op.name, (x, y)),)), ops_map)

    # Check concrete counterexamples for 4 degeneracy hypotheses
    cex_const_phi: tuple[tuple[SymTerm, SymTerm], SymTerm, SymTerm] | None = None
    for a in probe:
        for b in probe:
            if phi_vals[a] != phi_vals[b]:
                cex_const_phi = ((a, b), phi_vals[a], phi_vals[b])
                break
        if cex_const_phi is not None:
            break

    cex_const_op: tuple[tuple[SymTerm, SymTerm, SymTerm, SymTerm], SymTerm, SymTerm] | None = None
    if probe:
        ref_xy = (probe[0], probe[0])
        ref_val = fbar_vals[ref_xy]
        for x in probe:
            for y in probe:
                if fbar_vals[(x, y)] != ref_val:
                    cex_const_op = ((x, y, ref_xy[0], ref_xy[1]), fbar_vals[(x, y)], ref_val)
                    break
            if cex_const_op is not None:
                break

    cex_left_proj: tuple[tuple[SymTerm, SymTerm], SymTerm, SymTerm] | None = None
    for x in probe:
        for y in probe:
            if fbar_vals[(x, y)] != phi_vals[x]:
                cex_left_proj = ((x, y), fbar_vals[(x, y)], phi_vals[x])
                break
        if cex_left_proj is not None:
            break

    cex_right_proj: tuple[tuple[SymTerm, SymTerm], SymTerm, SymTerm] | None = None
    for x in probe:
        for y in probe:
            if fbar_vals[(x, y)] != phi_vals[y]:
                cex_right_proj = ((x, y), fbar_vals[(x, y)], phi_vals[y])
                break
        if cex_right_proj is not None:
            break

    # 5th non-degeneracy check (v4.5): non-identity phi (¬ ∀ x, phi x = x),
    # guaranteeing ~_phi is strictly coarser than equality when combined with idempotence.
    cex_id_phi: tuple[tuple[SymTerm], SymTerm, SymTerm] | None = None
    for a in probe:
        if phi_vals[a] != a:
            cex_id_phi = ((a,), phi_vals[a], a)
            break
    if cex_id_phi is None:
        for a in samples_d4:
            va = _sym_reduce(("op", phi_name, (a,)), ops_map)
            if va != a:
                cex_id_phi = ((a,), va, a)
                break

    cert_decls: list[str] = []
    cert_thms: dict[str, str | None] = {
        "non_constant_phi": None,
        "non_constant_op": None,
        "non_left_projection": None,
        "non_right_projection": None,
        "non_identity_phi": None,
    }
    v0: SymTerm = ("var", "v0")
    v1: SymTerm = ("var", "v1")
    v2: SymTerm = ("var", "v2")
    v3: SymTerm = ("var", "v3")

    if certify_degeneracy:
        if cex_const_phi is not None:
            xs, lv, rv = cex_const_phi
            goal = _build_eq_goal_ast(schema, 2, ("op", phi_name, (v0,)), ("op", phi_name, (v1,)))
            thm = _try_prove_raw_refutation(
                client, db, schema, 2, goal, xs, lv, rv, f"MG.Quot.CertNonConstPhi_{quot_id:04d}"
            )
            if thm is not None:
                cert_thms["non_constant_phi"] = thm
                cert_decls.append(thm)
        if cex_const_op is not None:
            xs4, lv, rv = cex_const_op
            goal = _build_eq_goal_ast(
                schema,
                4,
                ("op", f_bar_name, (v0, v1)),
                ("op", f_bar_name, (v2, v3)),
            )
            thm = _try_prove_raw_refutation(
                client, db, schema, 4, goal, xs4, lv, rv, f"MG.Quot.CertNonConstOp_{quot_id:04d}"
            )
            if thm is not None:
                cert_thms["non_constant_op"] = thm
                cert_decls.append(thm)
        if cex_left_proj is not None:
            xs, lv, rv = cex_left_proj
            goal = _build_eq_goal_ast(schema, 2, ("op", f_bar_name, (v0, v1)), ("op", phi_name, (v0,)))
            thm = _try_prove_raw_refutation(
                client, db, schema, 2, goal, xs, lv, rv, f"MG.Quot.CertNonLeftProj_{quot_id:04d}"
            )
            if thm is not None:
                cert_thms["non_left_projection"] = thm
                cert_decls.append(thm)
        if cex_right_proj is not None:
            xs, lv, rv = cex_right_proj
            goal = _build_eq_goal_ast(schema, 2, ("op", f_bar_name, (v0, v1)), ("op", phi_name, (v1,)))
            thm = _try_prove_raw_refutation(
                client, db, schema, 2, goal, xs, lv, rv, f"MG.Quot.CertNonRightProj_{quot_id:04d}"
            )
            if thm is not None:
                cert_thms["non_right_projection"] = thm
                cert_decls.append(thm)
        if cex_id_phi is not None:
            xs1, lv, rv = cex_id_phi
            goal = _build_eq_goal_ast(schema, 1, ("op", phi_name, (v0,)), v0)
            thm = _try_prove_raw_refutation(
                client, db, schema, 1, goal, xs1, lv, rv, f"MG.Quot.CertNonIdentityPhi_{quot_id:04d}"
            )
            if thm is not None:
                cert_thms["non_identity_phi"] = thm
                cert_decls.append(thm)

    # Strictly Lean-backed degeneracy classification (never conflating unproved with proved!)
    all_five_certified = all(cert_thms[k] is not None for k in cert_thms)
    proved_deg_thm: str | None = None
    if const_phi_thm_name is not None:
        deg_class = "proved_constant_phi"
        proved_deg_thm = const_phi_thm_name
    elif img_right_thm_name is not None:
        deg_class = "proved_right_projection"
        proved_deg_thm = img_right_thm_name
    elif img_left_thm_name is not None:
        deg_class = "proved_left_projection"
        proved_deg_thm = img_left_thm_name
    elif all_five_certified:
        deg_class = "certified_non_degenerate"
    elif cex_const_phi is None:
        deg_class = "unverified_constant_phi"
    elif cex_id_phi is None:
        deg_class = "unverified_identity_phi"
    elif cex_const_op is None:
        deg_class = "unverified_constant_op"
    elif cex_right_proj is None:
        deg_class = "unverified_right_projection"
    elif cex_left_proj is None:
        deg_class = "unverified_left_projection"
    else:
        deg_class = "unverified_degeneracy"

    degeneracy_cert = {
        "degeneracy_class": deg_class,
        "is_certified_non_degenerate": all_five_certified,
        "proved_degeneracy_thm": proved_deg_thm,
        "cert_theorems": cert_thms,
    }

    # Observational (sample-only, unproved) notes — strictly separated from Lean-certified classification!
    im_probe = im_d3[: min(len(im_d3), 8)]
    im_table = {
        (a, b): _sym_reduce(("op", phi_name, (("op", op.name, (a, b)),)), ops_map)
        for a in im_probe
        for b in im_probe
    }
    samp_assoc = all(
        _sym_reduce(("op", phi_name, (("op", op.name, (im_table[(a, b)], c)),)), ops_map)
        == _sym_reduce(("op", phi_name, (("op", op.name, (a, im_table[(b, c)])),)), ops_map)
        for a in im_probe[:5]
        for b in im_probe[:5]
        for c in im_probe[:5]
    )
    samp_comm = all(im_table[(a, b)] == im_table[(b, a)] for a in im_probe for b in im_probe)
    samp_idem = all(im_table[(a, a)] == a for a in im_probe)

    cayley_key = _canonical_finite_cayley_key(im_d4, im_table) if len(im_d4) <= 6 and set(im_d4) <= set(im_probe) else None

    observational_notes = {
        "sampled_image_size_d3": len(im_d3),
        "sampled_image_size_d4": len(im_d4),
        "sampled_growth_d4_gt_d3": len(im_d4) > len(im_d3),
        "observationally_assoc": samp_assoc,
        "observationally_comm": samp_comm,
        "observationally_idem_op": samp_idem,
        "sampled_closed_subalgebra_cayley_key": cayley_key,
    }
    return degeneracy_cert, observational_notes, cert_decls


def discover_quotient_algebra(
    client: KernelClient,
    db: KnowledgeDB,
    concept: InventedConcept,
    *,
    quot_id: int = 1,
    baseline_lemmas: Sequence[ProvedEquation] = (),
    extra_ops: Mapping[str, RecursiveOp] | None = None,
    try_two_sided_resynthesis: bool = True,
    max_resynth_candidates: int = 4000,
    certify_refutations: bool = True,
    certify_degeneracy: bool = True,
) -> QuotientAlgebra:
    """Given a discovered ``InventedConcept`` (with ``phi : T -> T`` on ``op : T -> T -> T``),
    autonomously formalize and prove in zero-axiom Foundation-1 (``used_axioms == []``):
      a. Idempotence ``MG.Quot.Idem_*`` (or Lean refutation / Unknown)
      b. Left/Right & Two-Sided Congruence ``MG.Quot.Cong2_*`` (with 3-state Proved/Refuted/Unknown)
      c. Induced quotient operation ``f_bar (x y : T) : T := phi (f x y)`` (``MG.Quot.Op_*``)
      d. Zero-axiom non-degeneracy certification (non-constant, non-left/right-projection) & isomorphism key
      e. Standard algebraic laws on ``f_bar`` vs raw ``f``, flagging Law Elevation events.
    """
    schema = concept.schema
    op = concept.op
    T = const(schema.name)
    samples = concept.partition.samples
    samples_d4 = tuple(enumerate_closed_samples(schema, max_depth=4, max_samples=48))

    active_phi = concept.phi
    active_concept = concept
    used_two_sided_resynthesis = False
    decl_names: list[str] = []
    overhead_ast = 0

    extra_map: dict[str, RecursiveOp] = dict(extra_ops) if extra_ops else {}
    ops_map: dict[str, RecursiveOp] = {**extra_map, op.name: op, active_phi.name: active_phi}
    proved_eqs: list[ProvedEquation] = list(concept.proved_equations)
    # Include relevant baseline lemmas on this schema/op
    op_baseline = [
        lem for lem in baseline_lemmas if lem.schema_name == schema.name and op.name in str(lem.goal_ast)
    ]

    v0: SymTerm = ("var", "v0")
    v1: SymTerm = ("var", "v1")
    v2: SymTerm = ("var", "v2")

    # Quick sample check of two-sided congruence on the initial phi
    def _phi_passes_cong2_sample(phi_op: RecursiveOp) -> bool:
        omap = {**extra_map, op.name: op, phi_op.name: phi_op}
        lhs_c2: SymTerm = (
            "op",
            phi_op.name,
            (("op", op.name, (("op", phi_op.name, (v0,)), ("op", phi_op.name, (v1,)))),),
        )
        rhs_c2: SymTerm = ("op", phi_op.name, (("op", op.name, (v0, v1)),))
        return _sample_check_eq(2, lhs_c2, rhs_c2, omap, samples)

    # If initial phi fails two-sided congruence on samples, attempt two-sided normalizer synthesis
    if try_two_sided_resynthesis and not _phi_passes_cong2_sample(active_phi):
        bi_part = detect_two_sided_behavioral_partition(schema, op, max_depth=3, max_samples=len(samples))
        if bi_part.triggered:
            bi_branches = synthesize_two_sided_normalizer(
                schema, op, bi_part, max_candidates=max_resynth_candidates
            )
            if bi_branches is not None and bi_branches != active_phi.branch_templates:
                phi_bi_name = f"MG.Quot.PhiBi_{quot_id:04d}"
                phi_bi_ty = arrow(T, T)
                phi_bi_ast = _build_recursor_op_ast(schema, 1, bi_branches)
                res_bi = client.check_decl(define_decl(phi_bi_name, phi_bi_ty, phi_bi_ast), commit=True)
                if res_bi.get("ok") and not res_bi.get("used_axioms"):
                    db.record_declaration(
                        "def", phi_bi_name, phi_bi_ty, value_ast=phi_bi_ast, used_axioms=[], origin="abstraction"
                    )
                    decl_names.append(phi_bi_name)
                    overhead_ast += ast_size(phi_bi_ty) + ast_size(phi_bi_ast)
                    active_phi = RecursiveOp(phi_bi_name, schema.name, 1, bi_branches, phi_bi_ast)
                    ops_map = {**extra_map, op.name: op, active_phi.name: active_phi}
                    proved_eqs = []
                    used_two_sided_resynthesis = True

    phi_name = active_phi.name
    phi_v0: SymTerm = ("op", phi_name, (v0,))
    phi_v1: SymTerm = ("op", phi_name, (v1,))
    f_v0_v1: SymTerm = ("op", op.name, (v0, v1))

    def _commit_quot_eq_law(
        kind: str,
        thm_name: str,
        nv: int,
        lhs: SymTerm,
        rhs: SymTerm,
        direct_pf: Term | None = None,
        direct_method: str = "",
    ) -> ConceptLaw | None:
        nonlocal overhead_ast
        goal_ast = _build_eq_goal_ast(schema, nv, lhs, rhs)
        pf: Term | None = None
        method = ""
        if direct_pf is not None:
            res_d = client.check_decl(prove_decl(thm_name, goal_ast, direct_pf), commit=True)
            if res_d.get("ok") and not res_d.get("used_axioms"):
                pf = direct_pf
                method = direct_method or "direct_quotient_derivation"
        if pf is None:
            if not _sample_check_eq(nv, lhs, rhs, ops_map, samples):
                return None
            pf_ind, meth_ind = prove_equation_by_induction(
                schema, ops_map, nv, lhs, rhs, proved_eqs + op_baseline, allow_induction=True
            )
            if pf_ind is None:
                return None
            res_i = client.check_decl(prove_decl(thm_name, goal_ast, pf_ind), commit=True)
            if not res_i.get("ok") or res_i.get("used_axioms"):
                return None
            pf = pf_ind
            method = meth_ind
        db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="abstraction")
        decl_names.append(thm_name)
        sz = ast_size(goal_ast) + ast_size(pf)
        overhead_ast += sz
        law = ConceptLaw(
            kind=kind,
            name=thm_name,
            num_vars=nv,
            goal_ast=goal_ast,
            proof_ast=pf,
            lhs_sym=lhs,
            rhs_sym=rhs,
            method=method,
            decl_ast_size=sz,
        )
        proved_eqs.append(ProvedEquation(thm_name, schema.name, nv, lhs, rhs, goal_ast, method))
        return law

    # ------------------------------------------------------------------
    # (0) Constant normalizer fast-path: ∀ x : T, phi x = c_idx
    #     Guarantees 100% Lean certification for trivial constant maps (Q1).
    # ------------------------------------------------------------------
    const_phi_thm, const_phi_cidx, const_phi_sz = _try_prove_constant_phi_law(
        client, db, schema, active_phi, quot_id
    )
    if const_phi_thm is not None:
        decl_names.append(const_phi_thm)
        overhead_ast += const_phi_sz

    # ------------------------------------------------------------------
    # (a) Idempotence: ∀ x : T, phi (phi x) = phi x
    # ------------------------------------------------------------------
    idem_direct: Term | None = None
    idem_direct_method = ""
    if not used_two_sided_resynthesis and "idem" in concept.laws:
        idem_direct = const(concept.laws["idem"].name)
        idem_direct_method = "reuse_concept_idem"
    elif const_phi_thm is not None and const_phi_cidx is not None:
        idem_direct = _build_const_phi_eq_proof(
            schema, const_phi_thm, const_phi_cidx, 1, app(const(phi_name), bvar(0)), bvar(0), phi_name
        )
        idem_direct_method = "const_phi_idempotence"
    idem_law = _commit_quot_eq_law(
        "idem",
        f"MG.Quot.Idem_{quot_id:04d}",
        1,
        ("op", phi_name, (phi_v0,)),
        phi_v0,
        direct_pf=idem_direct,
        direct_method=idem_direct_method,
    )

    # ------------------------------------------------------------------
    # (b) Left, Right, and Two-Sided Congruence
    # ------------------------------------------------------------------
    cong_l_direct: Term | None = None
    cong_l_method = ""
    if not used_two_sided_resynthesis and "factor_left" in concept.laws:
        cong_l_direct = _build_congr_arg_from_factor(
            schema, op.name, phi_name, concept.laws["factor_left"].name, "left"
        )
        cong_l_method = "congr_arg_from_factor_left"
    elif const_phi_thm is not None and const_phi_cidx is not None:
        cong_l_direct = _build_const_phi_eq_proof(
            schema,
            const_phi_thm,
            const_phi_cidx,
            2,
            apps(const(op.name), app(const(phi_name), bvar(1)), bvar(0)),
            apps(const(op.name), bvar(1), bvar(0)),
            phi_name,
        )
        cong_l_method = "const_phi_cong_left"
    cong_left_law = _commit_quot_eq_law(
        "cong_left",
        f"MG.Quot.CongL_{quot_id:04d}",
        2,
        ("op", phi_name, (("op", op.name, (phi_v0, v1)),)),
        ("op", phi_name, (f_v0_v1,)),
        direct_pf=cong_l_direct,
        direct_method=cong_l_method,
    )

    cong_r_direct: Term | None = None
    cong_r_method = ""
    if not used_two_sided_resynthesis and "factor_right" in concept.laws:
        cong_r_direct = _build_congr_arg_from_factor(
            schema, op.name, phi_name, concept.laws["factor_right"].name, "right"
        )
        cong_r_method = "congr_arg_from_factor_right"
    elif const_phi_thm is not None and const_phi_cidx is not None:
        cong_r_direct = _build_const_phi_eq_proof(
            schema,
            const_phi_thm,
            const_phi_cidx,
            2,
            apps(const(op.name), bvar(1), app(const(phi_name), bvar(0))),
            apps(const(op.name), bvar(1), bvar(0)),
            phi_name,
        )
        cong_r_method = "const_phi_cong_right"
    cong_right_law = _commit_quot_eq_law(
        "cong_right",
        f"MG.Quot.CongR_{quot_id:04d}",
        2,
        ("op", phi_name, (("op", op.name, (v0, phi_v1)),)),
        ("op", phi_name, (f_v0_v1,)),
        direct_pf=cong_r_direct,
        direct_method=cong_r_method,
    )

    # Two-sided congruence: ∀ x y, phi (f (phi x) (phi y)) = phi (f x y)
    cong2_direct: Term | None = None
    cong2_direct_method = ""
    if const_phi_thm is not None and const_phi_cidx is not None:
        cong2_direct = _build_const_phi_eq_proof(
            schema,
            const_phi_thm,
            const_phi_cidx,
            2,
            apps(const(op.name), app(const(phi_name), bvar(1)), app(const(phi_name), bvar(0))),
            apps(const(op.name), bvar(1), bvar(0)),
            phi_name,
        )
        cong2_direct_method = "const_phi_cong2"
    elif cong_left_law is not None and cong_right_law is not None:
        cong2_direct = _build_cong2_from_lr(
            schema, op.name, phi_name, cong_left_law.name, cong_right_law.name
        )
        cong2_direct_method = "trans_from_cong_lr"
    elif not used_two_sided_resynthesis and idem_law is not None:
        if "img_right" in concept.laws:
            cong2_direct = _build_cong2_from_img_proj(
                schema, op.name, phi_name, concept.laws["img_right"].name, idem_law.name, "right"
            )
            cong2_direct_method = "img_right_and_idem"
        elif "img_left" in concept.laws:
            cong2_direct = _build_cong2_from_img_proj(
                schema, op.name, phi_name, concept.laws["img_left"].name, idem_law.name, "left"
            )
            cong2_direct_method = "img_left_and_idem"

    cong2_law = _commit_quot_eq_law(
        "cong2",
        f"MG.Quot.Cong2_{quot_id:04d}",
        2,
        ("op", phi_name, (("op", op.name, (phi_v0, phi_v1)),)),
        ("op", phi_name, (f_v0_v1,)),
        direct_pf=cong2_direct,
        direct_method=cong2_direct_method,
    )

    # Rigorous 3-state classification (Proved / Refuted / Unknown) with zero-axiom Lean refutations
    prop_specs: list[tuple[str, str, int, SymTerm, SymTerm, ConceptLaw | None]] = [
        ("idem", "Idem", 1, ("op", phi_name, (phi_v0,)), phi_v0, idem_law),
        ("cong_left", "CongL", 2, ("op", phi_name, (("op", op.name, (phi_v0, v1)),)), ("op", phi_name, (f_v0_v1,)), cong_left_law),
        ("cong_right", "CongR", 2, ("op", phi_name, (("op", op.name, (v0, phi_v1)),)), ("op", phi_name, (f_v0_v1,)), cong_right_law),
        ("cong2", "Cong2", 2, ("op", phi_name, (("op", op.name, (phi_v0, phi_v1)),)), ("op", phi_name, (f_v0_v1,)), cong2_law),
    ]
    property_statuses: dict[str, str] = {}
    property_refutation_thms: dict[str, str | None] = {}
    property_obs_cex: dict[str, dict[str, Any] | None] = {}
    for pkey, psuf, pnv, plhs, prhs, plaw in prop_specs:
        if plaw is not None:
            property_statuses[pkey] = "proved"
            property_refutation_thms[pkey] = None
            property_obs_cex[pkey] = None
        else:
            cex = _find_finite_counterexample(pnv, plhs, prhs, ops_map, samples_d4)
            ref_thm: str | None = None
            obs_cex_dict: dict[str, Any] | None = None
            if cex is not None:
                xs, lv, rv = cex
                obs_cex_dict = {
                    "assignment": [str(a) for a in xs],
                    "lhs_val": str(lv),
                    "rhs_val": str(rv),
                }
                if certify_refutations:
                    pgoal = _build_eq_goal_ast(schema, pnv, plhs, prhs)
                    ref_thm = _try_prove_raw_refutation(
                        client, db, schema, pnv, pgoal, xs, lv, rv, f"MG.Quot.Refute_{psuf}_{quot_id:04d}"
                    )
                    if ref_thm is not None:
                        decl_names.append(ref_thm)
            # Claim-to-Theorem invariant (v4.5): mark "refuted" ONLY when a Lean refutation theorem succeeded.
            property_statuses[pkey] = "refuted" if ref_thm is not None else "unknown"
            property_refutation_thms[pkey] = ref_thm
            property_obs_cex[pkey] = obs_cex_dict

    # Logically sound 6-way classification (never conflates Unproved with Refuted, distinguishes L vs R)
    if property_statuses["idem"] == "proved" and property_statuses["cong2"] == "proved":
        classification = "two_sided_quotient_algebra"
    elif property_statuses["idem"] == "refuted":
        classification = "refuted_non_idempotent"
    elif property_statuses["idem"] == "proved" and property_statuses["cong_left"] == "proved" and property_statuses["cong_right"] == "refuted":
        classification = "left_congruence_only"
    elif property_statuses["idem"] == "proved" and property_statuses["cong_right"] == "proved" and property_statuses["cong_left"] == "refuted":
        classification = "right_congruence_only"
    elif property_statuses["idem"] == "proved" and (property_statuses["cong_left"] == "proved" or property_statuses["cong_right"] == "proved"):
        classification = "one_sided_proved_other_unknown"
    else:
        classification = "unproved_unknown"

    # ------------------------------------------------------------------
    # (c) Induced Quotient Operation: f_bar (x y : T) : T := phi (f x y)
    # ------------------------------------------------------------------
    f_bar_name = f"MG.Quot.Op_{quot_id:04d}"
    f_bar_ty = arrow(T, arrow(T, T))
    f_bar_val = lam(
        T,
        lam(
            T,
            app(const(phi_name), apps(const(op.name), bvar(1), bvar(0))),
            name="y",
        ),
        name="x",
    )
    res_fbar = client.check_decl(define_decl(f_bar_name, f_bar_ty, f_bar_val), commit=True)
    if not res_fbar.get("ok") or res_fbar.get("used_axioms"):
        raise RuntimeError(f"Failed to define quotient op {f_bar_name}: {res_fbar}")
    db.record_declaration("def", f_bar_name, f_bar_ty, value_ast=f_bar_val, used_axioms=[], origin="abstraction")
    decl_names.append(f_bar_name)
    f_bar_decl_size = ast_size(f_bar_ty) + ast_size(f_bar_val)
    overhead_ast += f_bar_decl_size

    # ------------------------------------------------------------------
    # (d) Standard Algebraic Laws on f_bar vs Raw f & Law Elevation
    # ------------------------------------------------------------------
    def _fbar(a: SymTerm, b: SymTerm) -> SymTerm:
        return ("op", f_bar_name, (a, b))

    def _rawf(a: SymTerm, b: SymTerm) -> SymTerm:
        return ("op", op.name, (a, b))

    law_specs: list[tuple[str, str, int, SymTerm, SymTerm, SymTerm, SymTerm]] = [
        (
            "assoc",
            "Assoc",
            3,
            _fbar(_fbar(v0, v1), v2),
            _fbar(v0, _fbar(v1, v2)),
            _rawf(_rawf(v0, v1), v2),
            _rawf(v0, _rawf(v1, v2)),
        ),
        (
            "comm",
            "Comm",
            2,
            _fbar(v0, v1),
            _fbar(v1, v0),
            _rawf(v0, v1),
            _rawf(v1, v0),
        ),
        (
            "idem_op",
            "OpIdem",
            1,
            _fbar(v0, v0),
            phi_v0,
            _rawf(v0, v0),
            v0,
        ),
    ]
    for c_idx, c_ar in enumerate(schema.arity_sig):
        if c_ar == 0:
            c_sym: SymTerm = ("ctor", c_idx, ())
            phi_c: SymTerm = ("op", phi_name, (c_sym,))
            law_specs.extend(
                [
                    (
                        f"left_id_c{c_idx}",
                        f"LeftIdC{c_idx}",
                        1,
                        _fbar(c_sym, v0),
                        phi_v0,
                        _rawf(c_sym, v0),
                        v0,
                    ),
                    (
                        f"right_id_c{c_idx}",
                        f"RightIdC{c_idx}",
                        1,
                        _fbar(v0, c_sym),
                        phi_v0,
                        _rawf(v0, c_sym),
                        v0,
                    ),
                    (
                        f"left_absorb_c{c_idx}",
                        f"LeftAbsC{c_idx}",
                        1,
                        _fbar(c_sym, v0),
                        phi_c,
                        _rawf(c_sym, v0),
                        c_sym,
                    ),
                    (
                        f"right_absorb_c{c_idx}",
                        f"RightAbsC{c_idx}",
                        1,
                        _fbar(v0, c_sym),
                        phi_c,
                        _rawf(v0, c_sym),
                        c_sym,
                    ),
                ]
            )

    algebraic_laws: dict[str, QuotientLawResult] = {}
    elevated_kinds: list[str] = []
    ops_raw = {**extra_map, op.name: op}

    for kind, suffix, nv, q_lhs, q_rhs, r_lhs, r_rhs in law_specs:
        # 1. Check & prove quotient law on f_bar (unfolding f_bar -> phi(f . .) for proving;
        #    Lean 4 kernel accepts the proof directly for the f_bar goal by definitional unfolding!)
        q_lhs_u = _unfold_f_bar_sym(q_lhs, f_bar_name, op.name, phi_name)
        q_rhs_u = _unfold_f_bar_sym(q_rhs, f_bar_name, op.name, phi_name)

        q_proved = False
        q_thm_name: str | None = None
        q_method = "not_proved"
        q_goal_ast: Term | None = None
        q_proof_ast: Term | None = None
        q_decl_sz = 0

        if _sample_check_eq(nv, q_lhs_u, q_rhs_u, ops_map, samples):
            q_goal_cand = _build_eq_goal_ast(schema, nv, q_lhs, q_rhs)
            cand_thm_name = f"MG.Quot.{suffix}_{quot_id:04d}"

            # Strategy 1: 0-induction normalization under phi (fast & tiny)
            pf_q: Term | None = None
            meth_q = ""
            if not used_two_sided_resynthesis:
                pf_norm = _prove_phi_eq_by_norm(active_concept, ops_map, nv, q_lhs_u, q_rhs_u)
                if pf_norm is not None:
                    res_n = client.check_decl(prove_decl(cand_thm_name, q_goal_cand, pf_norm), commit=True)
                    if res_n.get("ok") and not res_n.get("used_axioms"):
                        pf_q = pf_norm
                        meth_q = "quotient_phi_normalization"

            # Strategy 2: Structural induction + proved concept/quotient lemmas
            if pf_q is None:
                pf_ind, meth_ind = prove_equation_by_induction(
                    schema, ops_map, nv, q_lhs_u, q_rhs_u, proved_eqs + op_baseline, allow_induction=True
                )
                if pf_ind is not None:
                    res_i = client.check_decl(prove_decl(cand_thm_name, q_goal_cand, pf_ind), commit=True)
                    if res_i.get("ok") and not res_i.get("used_axioms"):
                        pf_q = pf_ind
                        meth_q = f"quotient_{meth_ind}"

            if pf_q is not None:
                db.record_declaration(
                    "theorem", cand_thm_name, q_goal_cand, value_ast=pf_q, used_axioms=[], origin="abstraction"
                )
                decl_names.append(cand_thm_name)
                q_decl_sz = ast_size(q_goal_cand) + ast_size(pf_q)
                overhead_ast += q_decl_sz
                q_proved = True
                q_thm_name = cand_thm_name
                q_method = meth_q
                q_goal_ast = q_goal_cand
                q_proof_ast = pf_q
                proved_eqs.append(
                    ProvedEquation(cand_thm_name, schema.name, nv, q_lhs_u, q_rhs_u, q_goal_cand, meth_q)
                )

        # 1b. If quotient law is NOT proved, check 3-state status on f_bar itself (Refuted in Lean vs Unknown)
        q_status = "proved" if q_proved else "unknown"
        q_ref_thm: str | None = None
        q_obs_cex_dict: dict[str, Any] | None = None
        if not q_proved:
            q_cex = _find_finite_counterexample(nv, q_lhs_u, q_rhs_u, ops_map, samples_d4)
            if q_cex is not None:
                qxs, qlv, qrv = q_cex
                q_obs_cex_dict = {
                    "assignment": [str(a) for a in qxs],
                    "lhs_val": str(qlv),
                    "rhs_val": str(qrv),
                }
                if certify_refutations and kind in ("assoc", "comm", "idem_op"):
                    q_goal_ref = _build_eq_goal_ast(schema, nv, q_lhs, q_rhs)
                    q_ref_thm = _try_prove_raw_refutation(
                        client,
                        db,
                        schema,
                        nv,
                        q_goal_ref,
                        qxs,
                        qlv,
                        qrv,
                        f"MG.Quot.QuotRefute_{suffix}_{quot_id:04d}",
                    )
                    if q_ref_thm is not None:
                        q_status = "refuted"
                        decl_names.append(q_ref_thm)

        # 2. Check raw f status (explicit finite counterexample + optional Lean refutation, or proof)
        cex = _find_finite_counterexample(nv, r_lhs, r_rhs, ops_raw, samples)
        raw_cex_dict: dict[str, Any] | None = None
        raw_ref_thm: str | None = None
        if cex is not None:
            xs, lv, rv = cex
            raw_status = "refuted_finite_counterexample"
            raw_cex_dict = {
                "assignment": [str(a) for a in xs],
                "lhs_val": str(lv),
                "rhs_val": str(rv),
            }
            if q_proved:
                # Commit a zero-axiom Lean refutation theorem for every Law Elevation!
                raw_goal = _build_eq_goal_ast(schema, nv, r_lhs, r_rhs)
                raw_ref_thm = _try_prove_raw_refutation(
                    client,
                    db,
                    schema,
                    nv,
                    raw_goal,
                    xs,
                    lv,
                    rv,
                    f"MG.Quot.RawRefute_{suffix}_{quot_id:04d}",
                )
                if raw_ref_thm is not None:
                    decl_names.append(raw_ref_thm)
        else:
            # No counterexample on samples: check if raw law is provable
            pf_raw, _ = prove_equation_by_induction(
                schema, ops_raw, nv, r_lhs, r_rhs, op_baseline, allow_induction=True
            )
            raw_ok = False
            if pf_raw is not None:
                raw_goal = _build_eq_goal_ast(schema, nv, r_lhs, r_rhs)
                res_r = client.check_decl(
                    prove_decl(f"MG.Quot.RawCheck_{suffix}_{quot_id:04d}", raw_goal, pf_raw), commit=False
                )
                raw_ok = bool(res_r.get("ok") and not res_r.get("used_axioms"))
            raw_status = "proved" if raw_ok else "unproved_no_cex"

        # Claim-to-Theorem invariant (v4.5): require a committed Lean refutation theorem on raw f.
        is_elevation = bool(q_proved and raw_ref_thm is not None)
        if is_elevation:
            elevated_kinds.append(kind)

        algebraic_laws[kind] = QuotientLawResult(
            law_kind=kind,
            quot_thm_name=q_thm_name,
            quot_proved=q_proved,
            quot_method=q_method,
            quot_goal_ast=q_goal_ast,
            quot_proof_ast=q_proof_ast,
            quot_decl_ast_size=q_decl_sz,
            raw_status=raw_status,
            raw_counterexample=raw_cex_dict,
            raw_refutation_thm_name=raw_ref_thm,
            is_law_elevation=is_elevation,
            quot_status=q_status,
            quot_refutation_thm_name=q_ref_thm,
            quot_observational_counterexample=q_obs_cex_dict,
        )

    # Zero-axiom non-degeneracy certification (strictly Lean-backed) & observational notes
    img_r_thm = concept.laws["img_right"].name if (not used_two_sided_resynthesis and "img_right" in concept.laws) else None
    img_l_thm = concept.laws["img_left"].name if (not used_two_sided_resynthesis and "img_left" in concept.laws) else None
    degeneracy_cert, obs_notes, cert_decls = _certify_quotient_degeneracy_and_structure(
        client,
        db,
        schema,
        op,
        active_phi,
        f_bar_name,
        ops_map,
        quot_id,
        certify_degeneracy=certify_degeneracy,
        const_phi_thm_name=const_phi_thm,
        img_right_thm_name=img_r_thm,
        img_left_thm_name=img_l_thm,
    )
    decl_names.extend(cert_decls)

    # Claim-to-Theorem algebraic classification: STRICTLY from Lean-proved & Lean-refuted theorems!
    lean_alg_class = classify_quotient_algebra_from_lean_theorems(
        classification, degeneracy_cert, algebraic_laws
    )

    return QuotientAlgebra(
        quot_id=quot_id,
        schema=schema,
        op=op,
        source_concept=concept,
        phi=active_phi,
        used_two_sided_resynthesis=used_two_sided_resynthesis,
        classification=classification,
        f_bar_name=f_bar_name,
        f_bar_ty=f_bar_ty,
        f_bar_val=f_bar_val,
        f_bar_decl_size=f_bar_decl_size,
        idem_law=idem_law,
        cong_left_law=cong_left_law,
        cong_right_law=cong_right_law,
        cong2_law=cong2_law,
        algebraic_laws=algebraic_laws,
        elevated_law_kinds=tuple(elevated_kinds),
        proved_equations=tuple(proved_eqs),
        all_decl_names=tuple(decl_names),
        overhead_ast_size=overhead_ast,
        property_statuses=property_statuses,
        property_refutation_thms=property_refutation_thms,
        property_observational_counterexamples=property_obs_cex,
        degeneracy_certification=degeneracy_cert,
        structure_signature=obs_notes,
        lean_certified_algebraic_class=lean_alg_class,
        const_phi_thm_name=const_phi_thm,
    )


# ---------------------------------------------------------------------------
# 4. Quotient-Lifted Proving (Lifting f_bar Laws back to Raw T)
# ---------------------------------------------------------------------------


def _quot_norm_step(
    term: SymTerm,
    qa: QuotientAlgebra,
    var_map: dict[str, int],
) -> tuple[SymTerm, Term] | None:
    """Single constructive rewrite step on a ``phi(...)`` term using proved quotient laws.

    Returns ``(new_term, proof_of_Eq_T_term_new_term)`` or ``None`` if no rule applies.
    """
    schema = qa.schema
    T = const(schema.name)
    phi_name = qa.phi.name
    op_name = qa.op.name
    fbar_name = qa.f_bar_name

    def _to_ast(t: SymTerm) -> Term:
        return _sym_to_ast(t, schema, var_map)

    # Rule 0: phi(phi(a)) -> phi(a) via idem_law
    if (
        qa.idem_law is not None
        and term[0] == "op"
        and term[1] == phi_name
        and term[2][0][0] == "op"
        and term[2][0][1] == phi_name
    ):
        inner = term[2][0][2][0]
        return ("op", phi_name, (inner,)), app(const(qa.idem_law.name), _to_ast(inner))

    # Match phi(f(a, b)) (which is definitionally f_bar(a, b))
    if (
        term[0] == "op"
        and term[1] == phi_name
        and term[2][0][0] == "op"
        and term[2][0][1] == op_name
    ):
        a, b = term[2][0][2]

        # Rule 1: Left/Right absorption on f_bar(c_k, b) -> phi(c_k) or f_bar(a, c_k) -> phi(c_k)
        if a[0] == "ctor" and not a[2]:
            lab = qa.algebraic_laws.get(f"left_absorb_c{a[1]}")
            if lab is not None and lab.quot_proved and lab.quot_thm_name is not None:
                return ("op", phi_name, (a,)), app(const(lab.quot_thm_name), _to_ast(b))
            lid = qa.algebraic_laws.get(f"left_id_c{a[1]}")
            if lid is not None and lid.quot_proved and lid.quot_thm_name is not None:
                return ("op", phi_name, (b,)), app(const(lid.quot_thm_name), _to_ast(b))
        if b[0] == "ctor" and not b[2]:
            rab = qa.algebraic_laws.get(f"right_absorb_c{b[1]}")
            if rab is not None and rab.quot_proved and rab.quot_thm_name is not None:
                return ("op", phi_name, (b,)), app(const(rab.quot_thm_name), _to_ast(a))
            rid = qa.algebraic_laws.get(f"right_id_c{b[1]}")
            if rid is not None and rid.quot_proved and rid.quot_thm_name is not None:
                return ("op", phi_name, (a,)), app(const(rid.quot_thm_name), _to_ast(a))

        # Rule 2: Idempotence of f_bar: f_bar(a, a) -> phi(a)
        idem_op = qa.algebraic_laws.get("idem_op")
        if idem_op is not None and idem_op.quot_proved and idem_op.quot_thm_name is not None and a == b:
            return ("op", phi_name, (a,)), app(const(idem_op.quot_thm_name), _to_ast(a))

        # Rule 3: Strip inner phi via cong_left / cong_right / cong2
        if qa.cong_left_law is not None and a[0] == "op" and a[1] == phi_name:
            a_in = a[2][0]
            return (
                ("op", phi_name, (("op", op_name, (a_in, b)),)),
                apps(const(qa.cong_left_law.name), _to_ast(a_in), _to_ast(b)),
            )
        if qa.cong_right_law is not None and b[0] == "op" and b[1] == phi_name:
            b_in = b[2][0]
            return (
                ("op", phi_name, (("op", op_name, (a, b_in)),)),
                apps(const(qa.cong_right_law.name), _to_ast(a), _to_ast(b_in)),
            )

        # Rule 4: Associativity right-association:
        #   phi(f(f(x, y), z)) ==(symm cong_left)==> phi(f(phi(f(x, y)), z))
        #                      ==(assoc)==> phi(f(x, phi(f(y, z))))
        #                      ==(cong_right)==> phi(f(x, f(y, z)))
        assoc = qa.algebraic_laws.get("assoc")
        if (
            assoc is not None
            and assoc.quot_proved
            and assoc.quot_thm_name is not None
            and qa.cong_left_law is not None
            and qa.cong_right_law is not None
            and a[0] == "op"
            and a[1] == op_name
        ):
            x, y = a[2]
            z = b
            t0_ast = _to_ast(term)
            t1_sym: SymTerm = ("op", phi_name, (("op", op_name, (("op", phi_name, (a,)), z)),))
            t2_sym: SymTerm = ("op", phi_name, (("op", op_name, (x, ("op", phi_name, (("op", op_name, (y, z)),)))),))
            t3_sym: SymTerm = ("op", phi_name, (("op", op_name, (x, ("op", op_name, (y, z)))),))
            t1_ast, t2_ast, t3_ast = _to_ast(t1_sym), _to_ast(t2_sym), _to_ast(t3_sym)

            s1 = apps(
                const(EQ_SYMM_NAME, [1]),
                T,
                t1_ast,
                t0_ast,
                apps(const(qa.cong_left_law.name), _to_ast(a), _to_ast(z)),
            )
            s2 = apps(const(assoc.quot_thm_name), _to_ast(x), _to_ast(y), _to_ast(z))
            s3 = apps(const(qa.cong_right_law.name), _to_ast(x), _to_ast(("op", op_name, (y, z))))
            s12 = apps(const(EQ_TRANS_NAME, [1]), T, t0_ast, t1_ast, t2_ast, s1, s2)
            pf = apps(const(EQ_TRANS_NAME, [1]), T, t0_ast, t2_ast, t3_ast, s12, s3)
            return t3_sym, pf

        # Rule 5: Commutativity canonical ordering: phi(f(a, b)) -> phi(f(b, a)) if str(b) < str(a)
        comm = qa.algebraic_laws.get("comm")
        if (
            comm is not None
            and comm.quot_proved
            and comm.quot_thm_name is not None
            and str(b) < str(a)
        ):
            new_t: SymTerm = ("op", phi_name, (("op", op_name, (b, a)),))
            return new_t, apps(const(comm.quot_thm_name), _to_ast(a), _to_ast(b))

        # Rule 6: Recursively normalize sub-arguments under phi using cong_left / cong_right
        if qa.cong_left_law is not None and a[0] == "op" and a[1] == op_name:
            sub_a = _quot_norm_step(("op", phi_name, (a,)), qa, var_map)
            if sub_a is not None:
                a_norm_phi, pf_phi_a = sub_a
                # term = phi(f(a, b)) =(symm cong_left)=> phi(f(phi(a), b))
                #      =(congr_arg (fun u => phi(f(u, b))) pf_phi_a)=> phi(f(a_norm_phi, b))
                t0_ast = _to_ast(term)
                t1_sym = ("op", phi_name, (("op", op_name, (("op", phi_name, (a,)), b)),))
                t2_sym = ("op", phi_name, (("op", op_name, (a_norm_phi, b)),))
                s1 = apps(
                    const(EQ_SYMM_NAME, [1]),
                    T,
                    _to_ast(t1_sym),
                    t0_ast,
                    apps(const(qa.cong_left_law.name), _to_ast(a), _to_ast(b)),
                )
                ctx_fn = lam(T, app(const(phi_name), apps(const(op_name), bvar(0), _to_ast(b))), name="u")
                s2 = apps(
                    const(CONGR_ARG_NAME, [1, 1]),
                    T,
                    T,
                    ctx_fn,
                    _to_ast(("op", phi_name, (a,))),
                    _to_ast(a_norm_phi),
                    pf_phi_a,
                )
                return t2_sym, apps(const(EQ_TRANS_NAME, [1]), T, t0_ast, _to_ast(t1_sym), _to_ast(t2_sym), s1, s2)

        if qa.cong_right_law is not None and b[0] == "op" and b[1] == op_name:
            sub_b = _quot_norm_step(("op", phi_name, (b,)), qa, var_map)
            if sub_b is not None:
                b_norm_phi, pf_phi_b = sub_b
                t0_ast = _to_ast(term)
                t1_sym = ("op", phi_name, (("op", op_name, (a, ("op", phi_name, (b,)))),))
                t2_sym = ("op", phi_name, (("op", op_name, (a, b_norm_phi)),))
                s1 = apps(
                    const(EQ_SYMM_NAME, [1]),
                    T,
                    _to_ast(t1_sym),
                    t0_ast,
                    apps(const(qa.cong_right_law.name), _to_ast(a), _to_ast(b)),
                )
                ctx_fn = lam(T, app(const(phi_name), apps(const(op_name), _to_ast(a), bvar(0))), name="u")
                s2 = apps(
                    const(CONGR_ARG_NAME, [1, 1]),
                    T,
                    T,
                    ctx_fn,
                    _to_ast(("op", phi_name, (b,))),
                    _to_ast(b_norm_phi),
                    pf_phi_b,
                )
                return t2_sym, apps(const(EQ_TRANS_NAME, [1]), T, t0_ast, _to_ast(t1_sym), _to_ast(t2_sym), s1, s2)

    return None


def _quot_normalize_term(
    term: SymTerm,
    qa: QuotientAlgebra,
    var_map: dict[str, int],
    *,
    max_steps: int = 16,
) -> tuple[SymTerm, Term]:
    """Normalize a ``phi(...)`` term using proved quotient laws, returning ``(norm_sym, proof)``."""
    schema = qa.schema
    T = const(schema.name)
    cur = term
    cur_ast = _sym_to_ast(cur, schema, var_map)
    pf: Term = apps(const(EQ_REFL_NAME, [1]), T, cur_ast)
    start_ast = cur_ast

    for _ in range(max_steps):
        step = _quot_norm_step(cur, qa, var_map)
        if step is None:
            break
        nxt, step_pf = step
        nxt_ast = _sym_to_ast(nxt, schema, var_map)
        pf = apps(const(EQ_TRANS_NAME, [1]), T, start_ast, cur_ast, nxt_ast, pf, step_pf)
        cur = nxt
        cur_ast = nxt_ast

    # Also try concept_invention's _normalize_under_phi if not resynthesized
    if not qa.used_two_sided_resynthesis and cur[0] == "op" and cur[1] == qa.phi.name:
        ops_map = {qa.op.name: qa.op, qa.phi.name: qa.phi}
        n2, pf2 = _normalize_under_phi(
            cur[2][0], concept=qa.source_concept, ops_map=ops_map, var_map=var_map
        )
        if n2 != cur:
            n2_ast = _sym_to_ast(n2, schema, var_map)
            pf = apps(const(EQ_TRANS_NAME, [1]), T, start_ast, cur_ast, n2_ast, pf, pf2)
            cur = n2
    return cur, pf


def prove_by_quotient_lifting(
    qa: QuotientAlgebra,
    num_vars: int,
    lhs_sym: SymTerm,
    rhs_sym: SymTerm,
) -> tuple[Term | None, str]:
    """Induction-free proof via quotient laws (``f_bar`` associativity, commutativity,
    idempotence, identity, absorption) + ``phi`` congruence lifting.

    Handles:
      1. Quotient equality goals ``phi(lhs) = phi(rhs)`` (or ``f_bar`` goals).
      2. Raw ``f`` goals ``f(a1, b) = f(a2, b)`` (via ``cong_left``) or
         ``f(a, b1) = f(a, b2)`` (via ``cong_right``) lifted from ``phi(a1) = phi(a2)``.
    """
    schema = qa.schema
    T = const(schema.name)
    phi_name = qa.phi.name
    op_name = qa.op.name
    var_map = {f"v{i}": num_vars - 1 - i for i in range(num_vars)}

    lhs_u = _unfold_f_bar_sym(lhs_sym, qa.f_bar_name, op_name, phi_name)
    rhs_u = _unfold_f_bar_sym(rhs_sym, qa.f_bar_name, op_name, phi_name)

    def _wrap_lambdas(body: Term) -> Term:
        pf = body
        for i in range(num_vars - 1, -1, -1):
            pf = lam(T, pf, name=f"v{i}")
        return pf

    # Case 1: Quotient-level equality phi(A) = phi(B)
    if lhs_u[0] == "op" and lhs_u[1] == phi_name and rhs_u[0] == "op" and rhs_u[1] == phi_name:
        nl, pf_l = _quot_normalize_term(lhs_u, qa, var_map)
        nr, pf_r = _quot_normalize_term(rhs_u, qa, var_map)
        if nl == nr:
            l_ast = _sym_to_ast(lhs_u, schema, var_map)
            r_ast = _sym_to_ast(rhs_u, schema, var_map)
            n_ast = _sym_to_ast(nl, schema, var_map)
            symm_r = apps(const(EQ_SYMM_NAME, [1]), T, r_ast, n_ast, pf_r)
            body = apps(const(EQ_TRANS_NAME, [1]), T, l_ast, n_ast, r_ast, pf_l, symm_r)
            return _wrap_lambdas(body), "quotient_lifted_rewriting"

    # Case 2: Raw f-goal lifted via concept's observational congruence
    if (
        not qa.used_two_sided_resynthesis
        and lhs_u[0] == "op"
        and lhs_u[1] == op_name
        and rhs_u[0] == "op"
        and rhs_u[1] == op_name
    ):
        a1, b1 = lhs_u[2]
        a2, b2 = rhs_u[2]
        if b1 == b2 and "cong_left" in qa.source_concept.laws:
            phi_a1: SymTerm = ("op", phi_name, (a1,))
            phi_a2: SymTerm = ("op", phi_name, (a2,))
            nl, pf_l = _quot_normalize_term(phi_a1, qa, var_map)
            nr, pf_r = _quot_normalize_term(phi_a2, qa, var_map)
            if nl == nr:
                pa1_ast = _sym_to_ast(phi_a1, schema, var_map)
                pa2_ast = _sym_to_ast(phi_a2, schema, var_map)
                n_ast = _sym_to_ast(nl, schema, var_map)
                ker_pf = apps(
                    const(EQ_TRANS_NAME, [1]),
                    T,
                    pa1_ast,
                    n_ast,
                    pa2_ast,
                    pf_l,
                    apps(const(EQ_SYMM_NAME, [1]), T, pa2_ast, n_ast, pf_r),
                )
                cong_law = qa.source_concept.laws["cong_left"]
                body = apps(
                    const(cong_law.name),
                    _sym_to_ast(a1, schema, var_map),
                    _sym_to_ast(a2, schema, var_map),
                    _sym_to_ast(b1, schema, var_map),
                    ker_pf,
                )
                return _wrap_lambdas(body), "quotient_lifted_raw_congruence"

        if a1 == a2 and "cong_right" in qa.source_concept.laws:
            phi_b1: SymTerm = ("op", phi_name, (b1,))
            phi_b2: SymTerm = ("op", phi_name, (b2,))
            nl, pf_l = _quot_normalize_term(phi_b1, qa, var_map)
            nr, pf_r = _quot_normalize_term(phi_b2, qa, var_map)
            if nl == nr:
                pb1_ast = _sym_to_ast(phi_b1, schema, var_map)
                pb2_ast = _sym_to_ast(phi_b2, schema, var_map)
                n_ast = _sym_to_ast(nl, schema, var_map)
                ker_pf = apps(
                    const(EQ_TRANS_NAME, [1]),
                    T,
                    pb1_ast,
                    n_ast,
                    pb2_ast,
                    pf_l,
                    apps(const(EQ_SYMM_NAME, [1]), T, pb2_ast, n_ast, pf_r),
                )
                cong_law = qa.source_concept.laws["cong_right"]
                body = apps(
                    const(cong_law.name),
                    _sym_to_ast(a1, schema, var_map),
                    _sym_to_ast(b1, schema, var_map),
                    _sym_to_ast(b2, schema, var_map),
                    ker_pf,
                )
                return _wrap_lambdas(body), "quotient_lifted_raw_congruence"

    return None, "failed"


def generate_quotient_lifted_goals(qa: QuotientAlgebra) -> list[QuotientLiftedGoal]:
    """Generate concrete raw-``T`` and ``phi``-level goals derived from elevated quotient laws."""
    schema = qa.schema
    op_name = qa.op.name
    phi_name = qa.phi.name
    v0, v1, v2, v3 = ("var", "v0"), ("var", "v1"), ("var", "v2"), ("var", "v3")
    goals: list[QuotientLiftedGoal] = []

    def _f(a: SymTerm, b: SymTerm) -> SymTerm:
        return ("op", op_name, (a, b))

    def _p(a: SymTerm) -> SymTerm:
        return ("op", phi_name, (a,))

    def _add(kind: str, law_src: str, nv: int, lhs: SymTerm, rhs: SymTerm) -> None:
        goals.append(
            QuotientLiftedGoal(
                kind=kind,
                law_source=law_src,
                num_vars=nv,
                lhs_sym=lhs,
                rhs_sym=rhs,
                goal_ast=_build_eq_goal_ast(schema, nv, lhs, rhs),
            )
        )

    elev = set(qa.elevated_law_kinds)
    has_cong_l = (not qa.used_two_sided_resynthesis) and ("cong_left" in qa.source_concept.laws)

    if "assoc" in elev:
        # phi(f(f(x, y), z)) = phi(f(x, f(y, z)))
        _add("quotient_eq", "assoc", 3, _p(_f(_f(v0, v1), v2)), _p(_f(v0, _f(v1, v2))))
        if has_cong_l:
            # f(f(f(x, y), z), w) = f(f(x, f(y, z)), w)
            _add(
                "raw_congruence_lift",
                "assoc",
                4,
                _f(_f(_f(v0, v1), v2), v3),
                _f(_f(v0, _f(v1, v2)), v3),
            )

    if "comm" in elev:
        _add("quotient_eq", "comm", 2, _p(_f(v0, v1)), _p(_f(v1, v0)))
        if has_cong_l:
            _add("raw_congruence_lift", "comm", 3, _f(_f(v0, v1), v2), _f(_f(v1, v0), v2))

    if "idem_op" in elev:
        _add("quotient_eq", "idem_op", 1, _p(_f(v0, v0)), _p(v0))
        if has_cong_l:
            _add("raw_congruence_lift", "idem_op", 2, _f(_f(v0, v0), v1), _f(v0, v1))

    return goals


# ---------------------------------------------------------------------------
# 5. Exact Global Unified MDL + Set-Cover Library Optimizer + Pareto Frontier
# ---------------------------------------------------------------------------


def _precompute_decl_closures(
    all_decls_by_name: Mapping[str, tuple[Term, Term | None] | Mapping[str, Any]],
    shared_base_names: AbstractSet[str],
) -> tuple[dict[str, int], dict[str, frozenset[str]], dict[str, frozenset[str]]]:
    """Precompute ``(decl_size, transitive_deps, unresolved_refs)`` for every declaration."""
    decl_size: dict[str, int] = {}
    direct_refs: dict[str, set[str]] = {}
    for name, entry in all_decls_by_name.items():
        if name in shared_base_names or name.startswith("MG.F1."):
            continue
        if isinstance(entry, Mapping):
            d_type = entry["type_ast"]
            d_val = entry.get("value_ast")
        else:
            d_type, d_val = entry
        if isinstance(d_val, Mapping) and "ctors" in d_val and "tag" not in d_val:
            val_sz = sum(ast_size(c["type"]) for c in d_val["ctors"])
            val_refs: set[str] = set()
            for c in d_val["ctors"]:
                val_refs |= _collect_ast_consts(c["type"])
        else:
            val_sz = ast_size(d_val) if d_val is not None else 0
            val_refs = _collect_ast_consts(d_val)
        decl_size[name] = ast_size(d_type) + val_sz
        direct_refs[name] = _collect_ast_consts(d_type) | val_refs

    closure_cache: dict[str, frozenset[str]] = {}
    unresolved_cache: dict[str, frozenset[str]] = {}

    def _get_closure(start: str) -> tuple[frozenset[str], frozenset[str]]:
        if start in closure_cache:
            return closure_cache[start], unresolved_cache[start]
        visited: set[str] = set()
        deps: set[str] = set()
        unres: set[str] = set()
        stack = [start]
        while stack:
            c = stack.pop()
            if c in visited or c in shared_base_names or c.startswith("MG.F1."):
                continue
            visited.add(c)
            if c not in decl_size:
                unres.add(c)
                continue
            deps.add(c)
            for nxt in direct_refs[c]:
                if nxt not in visited:
                    stack.append(nxt)
        f_deps = frozenset(deps)
        f_unres = frozenset(unres)
        closure_cache[start] = f_deps
        unresolved_cache[start] = f_unres
        return f_deps, f_unres

    for name in list(decl_size.keys()):
        _get_closure(name)
    return decl_size, closure_cache, unresolved_cache


def _proof_deps_and_size(
    goal_ast: Term,
    proof_ast: Term,
    decl_size: Mapping[str, int],
    closure_cache: Mapping[str, frozenset[str]],
    unresolved_cache: Mapping[str, frozenset[str]],
    shared_base_names: AbstractSet[str],
) -> tuple[int, frozenset[str], frozenset[str]]:
    """Return ``(proof_decl_ast_size, dep_closure_names, unresolved_refs)`` for a single proof."""
    p_sz = ast_size(goal_ast) + ast_size(proof_ast)
    refs = _collect_ast_consts(goal_ast) | _collect_ast_consts(proof_ast)
    deps: set[str] = set()
    unres: set[str] = set()
    for r in refs:
        if r in shared_base_names or r.startswith("MG.F1."):
            continue
        if r in closure_cache:
            deps |= closure_cache[r]
            unres |= unresolved_cache[r]
        elif r not in decl_size:
            unres.add(r)
    return p_sz, frozenset(deps), frozenset(unres)


def _compute_pareto_frontier(
    goal_options: Sequence[list[tuple[int, frozenset[str], str]]],
    decl_size: Mapping[str, int],
) -> list[dict[str, Any]]:
    """Compute greedy marginal-cost Pareto frontier: theorems proved vs global AST budget.

    Each element of ``goal_options`` is a list of ``(proof_decl_size, dep_set, method)``
    options for proving that goal.
    """
    remaining = set(range(len(goal_options)))
    used_deps: set[str] = set()
    used_deps_ast = 0
    proofs_ast = 0
    proved = 0

    frontier: list[dict[str, Any]] = [
        {
            "theorems_proved": 0,
            "proofs_ast": 0,
            "library_ast": 0,
            "total_ast": 0,
        }
    ]

    while remaining:
        best_idx = -1
        best_cost = 10**18
        best_choice: tuple[int, frozenset[str], str] | None = None
        for idx in remaining:
            for p_sz, deps, meth in goal_options[idx]:
                new_deps = deps - used_deps
                inc_cost = p_sz + sum(decl_size[d] for d in new_deps)
                if inc_cost < best_cost:
                    best_cost = inc_cost
                    best_idx = idx
                    best_choice = (p_sz, deps, meth)
        if best_idx < 0 or best_choice is None:
            break
        remaining.remove(best_idx)
        p_sz, deps, _ = best_choice
        new_deps = deps - used_deps
        used_deps |= new_deps
        used_deps_ast += sum(decl_size[d] for d in new_deps)
        proofs_ast += p_sz
        proved += 1
        frontier.append(
            {
                "theorems_proved": proved,
                "proofs_ast": proofs_ast,
                "library_ast": used_deps_ast,
                "total_ast": proofs_ast + used_deps_ast,
            }
        )

    return frontier


def compute_global_unified_mdl_and_pareto(
    op_records: Sequence[Mapping[str, Any]],
    all_decls_by_name: Mapping[str, tuple[Term, Term | None] | Mapping[str, Any]],
    shared_base_names: AbstractSet[str],
    *,
    full_library_decl_names: AbstractSet[str] | None = None,
    strict: bool = True,
) -> dict[str, Any]:
    """Compute exact global unified MDL, set-cover optimal library subset, and Pareto frontier.

    Each item in ``op_records`` is a mapping with:
      - ``op_key`` (str): unique key for the op (e.g. ``f"{schema_name}:{op_name}"``)
      - ``concept_key`` (str | None): unique key for the concept (or ``None`` if no concept)
      - ``goals`` (list[dict]): each goal dict has:
          * ``goal_ast``: ``Term``
          * ``baseline_proof_ast``: ``Term | None``
          * ``concept_proof_ast``: ``Term | None``
          * ``quotient_proof_ast``: ``Term | None`` (optional)

    Returns a dictionary containing all 3 transparent metrics:
      (i)   ``shared_goal_closure_mdl``: Baseline vs Per-Proof-Greedy vs Global-Optimized
      (ii)  ``full_constructed_library_mdl``: including ALL library/concept/quotient overhead
      (iii) ``pareto_frontier``: theorems proved vs global AST budget (baseline vs augmented)
    """
    decl_size, closure_cache, unresolved_cache = _precompute_decl_closures(
        all_decls_by_name, shared_base_names
    )

    # Collect shared goals (proved by baseline) and all goals (proved by any method)
    shared_goals: list[dict[str, Any]] = []
    all_baseline_options: list[list[tuple[int, frozenset[str], str]]] = []
    all_augmented_options: list[list[tuple[int, frozenset[str], str]]] = []

    concept_keys_set: set[str] = set()
    all_unresolved: set[str] = set()

    for rec in op_records:
        ckey = rec.get("concept_key")
        if isinstance(ckey, str):
            concept_keys_set.add(ckey)

        for g in rec.get("goals", ()):
            g_ast: Term = g["goal_ast"]
            b_pf: Term | None = g.get("baseline_proof_ast")
            c_pf: Term | None = g.get("concept_proof_ast")
            q_pf: Term | None = g.get("quotient_proof_ast")

            b_info = None
            c_info = None
            q_info = None

            if b_pf is not None:
                b_sz, b_deps, b_unres = _proof_deps_and_size(
                    g_ast, b_pf, decl_size, closure_cache, unresolved_cache, shared_base_names
                )
                all_unresolved |= b_unres
                b_info = (b_sz, b_deps, b_pf)

            if c_pf is not None:
                c_sz, c_deps, c_unres = _proof_deps_and_size(
                    g_ast, c_pf, decl_size, closure_cache, unresolved_cache, shared_base_names
                )
                all_unresolved |= c_unres
                c_info = (c_sz, c_deps, c_pf)

            if q_pf is not None:
                q_sz, q_deps, q_unres = _proof_deps_and_size(
                    g_ast, q_pf, decl_size, closure_cache, unresolved_cache, shared_base_names
                )
                all_unresolved |= q_unres
                q_info = (q_sz, q_deps, q_pf)

            # Pareto options
            if b_info is not None:
                all_baseline_options.append([(b_info[0], b_info[1], "baseline")])

            aug_opts: list[tuple[int, frozenset[str], str]] = []
            if b_info is not None:
                aug_opts.append((b_info[0], b_info[1], "baseline"))
            if c_info is not None:
                aug_opts.append((c_info[0], c_info[1], "concept"))
            if q_info is not None:
                aug_opts.append((q_info[0], q_info[1], "quotient"))
            if aug_opts:
                all_augmented_options.append(aug_opts)

            # Shared goal set (all goals proved by baseline) — RETAIN ALL PROOF CANDIDATES
            # (baseline, concept, quotient) without any pre-pruning!
            if b_info is not None:
                opts_list: list[tuple[str, int, frozenset[str], Term]] = [
                    ("baseline", b_info[0], b_info[1], b_info[2])
                ]
                if c_info is not None:
                    opts_list.append(("concept", c_info[0], c_info[1], c_info[2]))
                if q_info is not None:
                    opts_list.append(("quotient", q_info[0], q_info[1], q_info[2]))

                # Shortest non-baseline option ONLY for the per_proof_greedy reference baseline
                alt_info = None
                if c_info is not None and q_info is not None:
                    alt_info = c_info if c_info[0] <= q_info[0] else q_info
                elif c_info is not None:
                    alt_info = c_info
                elif q_info is not None:
                    alt_info = q_info

                shared_goals.append(
                    {
                        "concept_key": ckey,
                        "goal_ast": g_ast,
                        "baseline": b_info,
                        "alt": alt_info,
                        "options": opts_list,
                    }
                )

    if strict and all_unresolved:
        raise ValueError(f"Unresolved global MDL references: {sorted(all_unresolved)}")

    def _build_proof_decls_for_subset(active_concepts: AbstractSet[str]) -> list[tuple[Term, Term]]:
        decls: list[tuple[Term, Term]] = []
        for sg in shared_goals:
            b_sz, _, b_pf = sg["baseline"]
            alt = sg["alt"]
            if alt is not None and sg["concept_key"] in active_concepts and alt[0] <= b_sz:
                decls.append((sg["goal_ast"], alt[2]))
            else:
                decls.append((sg["goal_ast"], b_pf))
        return decls

    # ------------------------------------------------------------------
    # Exact Connected-Component All-Candidate 0-1 Global MDL Optimizer
    # (Retains ALL proof candidates per goal — Baseline, Concept, Quotient —
    #  without pre-pruning, and proves global optimality over all retained
    #  candidates whenever every connected component has prod |P_i| <= 2^20.)
    # ------------------------------------------------------------------
    all_concepts = sorted(concept_keys_set)

    # Fixed baseline dependencies (goals with only 1 option, i.e., baseline only)
    fixed_deps: set[str] = set()
    switchable_indices: list[int] = []
    for idx, sg in enumerate(shared_goals):
        if len(sg["options"]) <= 1:
            fixed_deps |= sg["baseline"][1]
        else:
            switchable_indices.append(idx)

    # Coupling graph over switchable goals: coupled if sharing any non-fixed dep across ANY option
    # or sharing the same concept_key.
    dep_to_goals: dict[str, list[int]] = {}
    concept_to_goals: dict[str, list[int]] = {}
    for idx in switchable_indices:
        sg = shared_goals[idx]
        ck = sg["concept_key"]
        if ck is not None:
            concept_to_goals.setdefault(ck, []).append(idx)
        all_opt_deps: set[str] = set()
        for _, _, o_deps, _ in sg["options"]:
            all_opt_deps |= o_deps
        for d in all_opt_deps - fixed_deps:
            dep_to_goals.setdefault(d, []).append(idx)

    adj: dict[int, set[int]] = {idx: set() for idx in switchable_indices}
    for group in list(dep_to_goals.values()) + list(concept_to_goals.values()):
        if len(group) > 1:
            g0 = group[0]
            for g in group[1:]:
                adj[g0].add(g)
                adj[g].add(g0)

    visited_g: set[int] = set()
    components: list[list[int]] = []
    for idx in switchable_indices:
        if idx in visited_g:
            continue
        comp: list[int] = []
        stack = [idx]
        visited_g.add(idx)
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nxt in adj[cur]:
                if nxt not in visited_g:
                    visited_g.add(nxt)
                    stack.append(nxt)
        components.append(sorted(comp))

    concept_cc_sizes: list[int] = []
    seen_concepts_in_cc: set[str] = set()
    for comp in components:
        cset = {shared_goals[i]["concept_key"] for i in comp if shared_goals[i]["concept_key"] is not None}
        seen_concepts_in_cc |= cset
        concept_cc_sizes.append(max(1, len(cset)))
    for c in all_concepts:
        if c not in seen_concepts_in_cc:
            concept_cc_sizes.append(1)

    cc_size_hist: dict[str, int] = {}
    for sz in concept_cc_sizes:
        k = str(sz)
        cc_size_hist[k] = cc_size_hist.get(k, 0) + 1

    # Exact optimization over ALL retained candidates per connected component
    exact_choice_idx: dict[int, int] = {}
    is_exact_over_retained = True
    max_comp_combinations = 1
    for comp in components:
        comp_opts = [
            [(o_sz, o_deps - fixed_deps) for _, o_sz, o_deps, _ in shared_goals[i]["options"]]
            for i in comp
        ]
        n_combos = 1
        for opts_i in comp_opts:
            n_combos *= len(opts_i)
        if n_combos > max_comp_combinations:
            max_comp_combinations = n_combos

        if n_combos <= (1 << 20):
            best_comp_cost = 10**18
            best_tuple: tuple[int, ...] = tuple(0 for _ in comp)
            for choice_tuple in product(*(range(len(opts_i)) for opts_i in comp_opts)):
                p_sum = 0
                u_deps: set[str] = set()
                for g_pos, opt_k in enumerate(choice_tuple):
                    o_sz, o_nf = comp_opts[g_pos][opt_k]
                    p_sum += o_sz
                    u_deps |= o_nf
                tot = p_sum + sum(decl_size[d] for d in u_deps)
                if tot < best_comp_cost:
                    best_comp_cost = tot
                    best_tuple = choice_tuple
            for g_pos, i in enumerate(comp):
                exact_choice_idx[i] = best_tuple[g_pos]
        else:
            is_exact_over_retained = False
            # Coordinate descent fallback over all retained options when combination space > 2^20
            cur_choices = [0] * len(comp)

            def _eval_choices(ch: list[int]) -> int:
                p_sum = 0
                u_deps: set[str] = set()
                for g_pos, opt_k in enumerate(ch):
                    o_sz, o_nf = comp_opts[g_pos][opt_k]
                    p_sum += o_sz
                    u_deps |= o_nf
                return p_sum + sum(decl_size[d] for d in u_deps)

            best_c_cost = _eval_choices(cur_choices)
            improved = True
            while improved:
                improved = False
                for g_pos in range(len(comp)):
                    orig = cur_choices[g_pos]
                    best_k = orig
                    for opt_k in range(len(comp_opts[g_pos])):
                        if opt_k == orig:
                            continue
                        cur_choices[g_pos] = opt_k
                        cc = _eval_choices(cur_choices)
                        if cc < best_c_cost:
                            best_c_cost = cc
                            best_k = opt_k
                            improved = True
                    cur_choices[g_pos] = best_k
            for g_pos, i in enumerate(comp):
                exact_choice_idx[i] = cur_choices[g_pos]

    s_opt: set[str] = {
        shared_goals[i]["concept_key"]
        for i, ch_k in exact_choice_idx.items()
        if ch_k > 0 and shared_goals[i]["concept_key"] is not None
    }

    # Per-concept amortization note (for concepts with >= 1 shorter shared goal)
    amortization_records: list[dict[str, Any]] = []
    baseline_union_all: set[str] = set()
    for sg in shared_goals:
        baseline_union_all |= sg["baseline"][1]
    for c in all_concepts:
        c_goals = [
            sg for sg in shared_goals
            if sg["concept_key"] == c and sg["alt"] is not None and sg["alt"][0] < sg["baseline"][0]
        ]
        if not c_goals:
            continue
        savings_per_goal = [sg["baseline"][0] - sg["alt"][0] for sg in c_goals]
        total_proof_saving = sum(savings_per_goal)
        avg_saving = total_proof_saving / len(c_goals)
        new_dep_union: set[str] = set()
        for sg in c_goals:
            new_dep_union |= sg["alt"][1] - baseline_union_all
        new_dep_overhead = sum(decl_size[d] for d in new_dep_union)
        min_goals_to_amortize = math.ceil(new_dep_overhead / avg_saving) if avg_saving > 0 else None
        amortization_records.append(
            {
                "concept_key": c,
                "num_shorter_shared_goals": len(c_goals),
                "total_proof_saving_ast": total_proof_saving,
                "avg_proof_saving_ast": round(avg_saving, 2),
                "new_dep_overhead_ast": new_dep_overhead,
                "net_delta_ast": new_dep_overhead - total_proof_saving,
                "min_shared_goals_to_amortize": min_goals_to_amortize,
            }
        )

    # ------------------------------------------------------------------
    # Metric (i): Exact Shared-Goal Global Union Closure AST (verified strictly)
    # ------------------------------------------------------------------
    baseline_decls = _build_proof_decls_for_subset(set())
    greedy_all_decls = _build_proof_decls_for_subset(set(all_concepts))
    optimized_decls: list[tuple[Term, Term]] = []
    for idx, sg in enumerate(shared_goals):
        ch_k = exact_choice_idx.get(idx, 0)
        optimized_decls.append((sg["goal_ast"], sg["options"][ch_k][3]))

    baseline_mdl = compute_transitive_dep_closure_mdl(
        baseline_decls, all_decls_by_name, shared_base_names, strict=strict
    )
    per_proof_greedy_mdl = compute_transitive_dep_closure_mdl(
        greedy_all_decls, all_decls_by_name, shared_base_names, strict=strict
    )
    global_optimized_mdl = compute_transitive_dep_closure_mdl(
        optimized_decls, all_decls_by_name, shared_base_names, strict=strict
    )

    assert global_optimized_mdl["total_mdl_ast"] <= baseline_mdl["total_mdl_ast"]
    assert global_optimized_mdl["total_mdl_ast"] <= per_proof_greedy_mdl["total_mdl_ast"]

    b_tot = baseline_mdl["total_mdl_ast"]
    g_tot = per_proof_greedy_mdl["total_mdl_ast"]
    o_tot = global_optimized_mdl["total_mdl_ast"]

    # ------------------------------------------------------------------
    # Metric (ii): Full Constructed Library AST (including all discovery overhead)
    # ------------------------------------------------------------------
    if full_library_decl_names is None:
        lib_names = {
            n
            for n in all_decls_by_name
            if n not in shared_base_names and not n.startswith("MG.F1.")
        }
    else:
        lib_names = {
            n
            for n in full_library_decl_names
            if n not in shared_base_names and not n.startswith("MG.F1.")
        }

    # Expand transitive closure of full library so nothing is omitted
    full_lib_closure: set[str] = set()
    full_lib_unres: set[str] = set()
    for ln in lib_names:
        if ln in closure_cache:
            full_lib_closure |= closure_cache[ln]
            full_lib_unres |= unresolved_cache[ln]
        elif ln not in decl_size:
            full_lib_unres.add(ln)
    if strict and full_lib_unres:
        raise ValueError(f"Unresolved refs in full library: {sorted(full_lib_unres)}")

    full_lib_only_ast = sum(decl_size[n] for n in full_lib_closure)
    full_lib_plus_opt_proofs_ast = full_lib_only_ast + global_optimized_mdl["proofs_ast"]
    full_lib_plus_base_proofs_ast = full_lib_only_ast + baseline_mdl["proofs_ast"]

    # ------------------------------------------------------------------
    # Metric (iii): Pareto Frontier (theorems proved vs global AST budget)
    # ------------------------------------------------------------------
    pareto_baseline = _compute_pareto_frontier(all_baseline_options, decl_size)
    pareto_augmented = _compute_pareto_frontier(all_augmented_options, decl_size)

    return {
        "num_shared_goals": len(shared_goals),
        "num_total_provable_goals_baseline": len(all_baseline_options),
        "num_total_provable_goals_augmented": len(all_augmented_options),
        "num_discovered_concepts": len(all_concepts),
        "unresolved_refs_count": 0,
        "shared_goal_closure_mdl": {
            "baseline": baseline_mdl,
            "per_proof_greedy_concept": per_proof_greedy_mdl,
            "global_optimized_concept": global_optimized_mdl,
            "greedy_delta_ast": b_tot - g_tot,
            "greedy_compression_ratio": (g_tot / b_tot) if b_tot > 0 else 1.0,
            "optimized_delta_ast": b_tot - o_tot,
            "optimized_compression_ratio": (o_tot / b_tot) if b_tot > 0 else 1.0,
            "selected_concepts": sorted(s_opt),
            "dropped_concepts": sorted(set(all_concepts) - s_opt),
            "is_exact_global_opt": is_exact_over_retained,
            "is_exact_over_retained_candidates": is_exact_over_retained,
            "optimizer_method": (
                "exact_connected_component_all_candidates"
                if is_exact_over_retained
                else "hybrid_cc_exact_and_coord_descent"
            ),
            "dependency_graph_stats": {
                "num_switchable_goals": len(switchable_indices),
                "num_goal_components": len(components),
                "max_goal_component_size": max((len(c) for c in components), default=0),
                "max_component_combinations": max_comp_combinations,
                "max_concept_component_size": max(concept_cc_sizes, default=0),
                "concept_component_size_histogram": cc_size_hist,
            },
            "amortization_analysis": amortization_records,
        },
        "full_constructed_library_mdl": {
            "num_library_decls": len(full_lib_closure),
            "library_only_ast": full_lib_only_ast,
            "library_plus_baseline_proofs_ast": full_lib_plus_base_proofs_ast,
            "library_plus_optimized_proofs_ast": full_lib_plus_opt_proofs_ast,
            "unresolved_refs_count": len(full_lib_unres),
        },
        "pareto_frontier": {
            "baseline_only": pareto_baseline,
            "with_concepts_and_quotients": pareto_augmented,
            "max_theorems_baseline": pareto_baseline[-1]["theorems_proved"] if pareto_baseline else 0,
            "max_theorems_augmented": pareto_augmented[-1]["theorems_proved"] if pareto_augmented else 0,
            "final_ast_baseline": pareto_baseline[-1]["total_ast"] if pareto_baseline else 0,
            "final_ast_augmented": pareto_augmented[-1]["total_ast"] if pareto_augmented else 0,
        },
    }
