"""Phase 2 (v4.0-alpha): Autonomous Concept Invention via Observational Congruence
& Invariant Maps on the zero-axiom Foundation-1 Lean 4.24.0 kernel.

Zero domain names ("Nat", "N2", "count", "length", "modulo", "quotient") and
zero hardcoded concept templates are used:
  1. Behavioral Partition Detection: evaluate ``beh_f(x) = (f(x, y))_{y in S_probe}``
     (and symmetrically right-behavior) over small closed ground samples ``S``.
  2. Degeneracy / Compression Trigger: trigger concept invention when
     ``2 <= |{beh_f(x) | x in S}| < |S|`` and ``ratio <= max_ratio`` (default 0.75).
  3. Invariant Map Synthesis: synthesize the minimal structural-recursive unary
     map ``phi : T -> T`` via ``T.rec.{1}`` whose kernel matches the behavioral
     partition on ``S`` (prioritizing exact normalizers ``f(phi x, y) = f(x, y)``).
  4. Zero-Axiom Formalization & Proof in Foundation-1 (``used_axioms == []``):
     - Define ``phi : T -> T`` and kernel relation ``Ker(x1, x2) := Eq T (phi x1) (phi x2)``
       (no ``Quotient`` axiom).
     - Prove Factorization Law: ``∀ x y, f (phi x) y = f x y`` (or right variant).
     - Derive Observational Congruence Law in 3 constructive steps (zero induction):
       ``∀ x1 x2 y, Ker x1 x2 -> f x1 y = f x2 y``.
     - Prove Image Reduction / Invariance Laws (idempotence, right/left projection,
       endomorphism, absorption).
  5. Induction-Free Concept Rewriting & MDL Evaluation:
     - Prove complex equations over ``f`` without induction via ``phi`` + Congruence
       Lifting + Image Reduction.
     - Measure gross/net AST MDL compression and held-out solve rate vs
       Structural Induction Only and Concrete Lemmas.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence, Set as AbstractSet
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
    RecursiveOp,
    _ast_to_sym,
    _build_eq_goal_ast,
    _build_recursor_op_ast,
    _enumerate_branch_terms,
    _normalize_subgoal,
    _prove_branch_eq,
    _sym_reduce,
    _sym_size,
    _sym_subst,
    _sym_to_ast,
    _sym_vars,
    enumerate_closed_samples,
    prove_equation_by_induction,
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
    extract_consts,
)
from engine.structural_search import terms as enumerate_ast_terms


SymTerm = tuple[Any, ...]


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BehavioralPartition:
    """Finite behavioral equivalence partition of ``S`` induced by a binary op."""

    schema_name: str
    op_name: str
    side: str  # "left" or "right"
    sample_size: int
    num_classes: int
    compression_ratio: float
    triggered: bool
    samples: tuple[SymTerm, ...]
    probe: tuple[SymTerm, ...]
    class_ids: tuple[int, ...]


@dataclass(frozen=True)
class ConceptLaw:
    """A Lean-verified theorem characterizing an invented concept ``phi``."""

    kind: str
    name: str
    num_vars: int
    goal_ast: Term
    proof_ast: Term
    lhs_sym: SymTerm | None
    rhs_sym: SymTerm | None
    method: str
    decl_ast_size: int


@dataclass(frozen=True)
class InventedConcept:
    """An autonomously synthesized and Lean-verified invariant map concept."""

    concept_id: int
    schema: InfiniteSchema
    op: RecursiveOp
    side: str  # "left" or "right"
    partition: BehavioralPartition
    phi: RecursiveOp
    phi_decl_size: int
    ker_name: str
    ker_decl_size: int
    laws: dict[str, ConceptLaw]
    proved_equations: tuple[ProvedEquation, ...]
    overhead_ast_size: int


@dataclass(frozen=True)
class HeldOutEquation:
    """A sample-validated complex candidate equation over ``op`` for evaluation."""

    num_vars: int
    lhs_sym: SymTerm
    rhs_sym: SymTerm
    goal_ast: Term
    lhs_size: int
    rhs_size: int
    total_size: int


# ---------------------------------------------------------------------------
# 1. Behavioral Partition Detection & Degeneracy Trigger
# ---------------------------------------------------------------------------


def detect_behavioral_partition(
    schema: InfiniteSchema,
    op: RecursiveOp,
    *,
    side: str = "left",
    max_depth: int = 3,
    max_samples: int = 12,
    probe_size: int = 6,
    max_ratio: float = 0.75,
) -> BehavioralPartition:
    """Evaluate left or right behavioral equivalence classes of ``op`` over closed samples ``S``."""
    if op.arity != 2:
        raise ValueError(f"Expected binary RecursiveOp, got arity={op.arity}")
    if side not in ("left", "right"):
        raise ValueError(f"side must be 'left' or 'right', got {side!r}")

    samples = tuple(enumerate_closed_samples(schema, max_depth=max_depth, max_samples=max_samples))
    probe = samples[: min(len(samples), probe_size)]
    ops_map = {op.name: op}

    sig_to_class: dict[tuple[SymTerm, ...], int] = {}
    class_ids: list[int] = []
    for s in samples:
        if side == "left":
            sig = tuple(_sym_reduce(("op", op.name, (s, p)), ops_map) for p in probe)
        else:
            sig = tuple(_sym_reduce(("op", op.name, (p, s)), ops_map) for p in probe)
        cid = sig_to_class.get(sig)
        if cid is None:
            cid = len(sig_to_class)
            sig_to_class[sig] = cid
        class_ids.append(cid)

    n = len(samples)
    k = len(sig_to_class)
    ratio = (k / n) if n > 0 else 1.0
    triggered = (k >= 2) and (k < n) and (ratio <= max_ratio)

    return BehavioralPartition(
        schema_name=schema.name,
        op_name=op.name,
        side=side,
        sample_size=n,
        num_classes=k,
        compression_ratio=ratio,
        triggered=triggered,
        samples=samples,
        probe=probe,
        class_ids=tuple(class_ids),
    )


# ---------------------------------------------------------------------------
# 2. Invariant Map Synthesis (phi : T -> T via T.rec.{1})
# ---------------------------------------------------------------------------


def _candidate_phi_branch_options(schema: InfiniteSchema) -> list[list[SymTerm]]:
    """Generate ordered minimal branch terms for a unary ``T.rec.{1}`` map ``phi : T -> T``."""
    branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = _enumerate_branch_terms(schema, [], max_size=1)
        elif c_ar == 1:
            vnames = ["ih0", "x0"]
            opts = _enumerate_branch_terms(schema, vnames, max_size=2)
            opts.sort(key=lambda t: (_sym_size(t), 0 if "ih0" in str(t) else 1, str(t)))
            opts = opts[:10]
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            opts.sort(
                key=lambda t: (
                    _sym_size(t),
                    0 if any(f"ih{i}" in str(t) for i in range(c_ar)) else 1,
                    str(t),
                )
            )
            opts = opts[:14]
        branch_opts.append(opts)
    return branch_opts


def _matches_partition_and_factorization(
    combo: tuple[SymTerm, ...],
    schema: InfiniteSchema,
    op: RecursiveOp,
    partition: BehavioralPartition,
) -> tuple[bool, bool]:
    """Check (kernel_matches, factorization_holds) on ``partition.samples``."""
    tmp_name = "__phi_cand__"
    tmp_phi = RecursiveOp(tmp_name, schema.name, 1, combo, const(tmp_name))
    ops_map = {op.name: op, tmp_name: tmp_phi}

    # 1. Kernel match: beh(x1) == beh(x2) <=> phi(x1) == phi(x2)
    cid_to_phi: dict[int, SymTerm] = {}
    phi_to_cid: dict[SymTerm, int] = {}
    phi_vals: list[SymTerm] = []
    for s, cid in zip(partition.samples, partition.class_ids):
        pv = _sym_reduce(("op", tmp_name, (s,)), ops_map)
        prev_pv = cid_to_phi.get(cid)
        if prev_pv is not None and prev_pv != pv:
            return False, False
        prev_cid = phi_to_cid.get(pv)
        if prev_cid is not None and prev_cid != cid:
            return False, False
        cid_to_phi[cid] = pv
        phi_to_cid[pv] = cid
        phi_vals.append(pv)

    # 2. Factorization check: f(phi(x), y) == f(x, y) (or right variant)
    factor_ok = True
    for s, pv in zip(partition.samples, phi_vals):
        for p in partition.probe:
            if partition.side == "left":
                lhs = _sym_reduce(("op", op.name, (pv, p)), ops_map)
                rhs = _sym_reduce(("op", op.name, (s, p)), ops_map)
            else:
                lhs = _sym_reduce(("op", op.name, (p, pv)), ops_map)
                rhs = _sym_reduce(("op", op.name, (p, s)), ops_map)
            if lhs != rhs:
                factor_ok = False
                break
        if not factor_ok:
            break

    return True, factor_ok


def synthesize_invariant_map(
    schema: InfiniteSchema,
    op: RecursiveOp,
    partition: BehavioralPartition,
    *,
    max_candidates: int = 8000,
) -> tuple[tuple[SymTerm, ...], bool] | None:
    """Synthesize the minimal unary recursive map ``phi : T -> T`` matching ``partition``.

    Prioritizes an exact normalizer (``f(phi x, y) = f(x, y)`` on ``S``) of minimal
    total branch size; falls back to a minimal kernel-matching map if no normalizer
    exists within the search budget.
    """
    branch_opts = _candidate_phi_branch_options(schema)
    all_combos: list[tuple[SymTerm, ...]] = []
    for combo in product(*branch_opts):
        all_combos.append(combo)
        if len(all_combos) >= max_candidates:
            break

    # Sort by total syntactic branch size so the minimal concept is discovered first
    all_combos.sort(key=lambda c: (sum(_sym_size(b) for b in c), str(c)))

    fallback_kernel: tuple[SymTerm, ...] | None = None
    for combo in all_combos:
        k_ok, f_ok = _matches_partition_and_factorization(combo, schema, op, partition)
        if k_ok and f_ok:
            return combo, True
        if k_ok and fallback_kernel is None:
            fallback_kernel = combo

    if fallback_kernel is not None:
        return fallback_kernel, False
    return None


# ---------------------------------------------------------------------------
# 3. Formalization & Zero-Axiom Proof in Foundation-1
# ---------------------------------------------------------------------------


def _build_congruence_law_ast(
    schema: InfiniteSchema,
    op: RecursiveOp,
    phi_name: str,
    ker_name: str,
    factor_law_name: str,
    side: str,
) -> tuple[Term, Term]:
    """Construct the goal AST and 0-induction constructive F1 proof AST of Observational Congruence.

    Left:  ``∀ x1 x2 y : T, Ker x1 x2 -> Eq T (f x1 y) (f x2 y)``
    Right: ``∀ x y1 y2 : T, Ker y1 y2 -> Eq T (f x y1) (f x y2)``
    """
    T = const(schema.name)
    op_c = const(op.name)
    phi_c = const(phi_name)
    ker_c = const(ker_name)
    fac_c = const(factor_law_name)

    if side == "left":
        # Goal binders: x1 (bvar 2), x2 (bvar 1), y (bvar 0)
        dom = apps(ker_c, bvar(2), bvar(1))
        cod = apps(const(EQ_NAME, [1]), T, apps(op_c, bvar(2), bvar(0)), apps(op_c, bvar(1), bvar(0)))
        goal_ast = forall_(T, forall_(T, forall_(T, arrow(dom, cod), name="y"), name="x2"), name="x1")

        # Proof binders: x1 (3), x2 (2), y (1), h (0)
        x1, x2, y, h = bvar(3), bvar(2), bvar(1), bvar(0)
        px1 = app(phi_c, x1)
        px2 = app(phi_c, x2)
        f_x1_y = apps(op_c, x1, y)
        f_px1_y = apps(op_c, px1, y)
        f_px2_y = apps(op_c, px2, y)
        f_x2_y = apps(op_c, x2, y)

        step1 = apps(const(EQ_SYMM_NAME, [1]), T, f_px1_y, f_x1_y, apps(fac_c, x1, y))
        fn_ctx = lam(T, apps(op_c, bvar(0), bvar(2)), name="z")  # y is bvar(1) outside -> bvar(2) inside
        step2 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, fn_ctx, px1, px2, h)
        step3 = apps(fac_c, x2, y)
        step23 = apps(const(EQ_TRANS_NAME, [1]), T, f_px1_y, f_px2_y, f_x2_y, step2, step3)
        body = apps(const(EQ_TRANS_NAME, [1]), T, f_x1_y, f_px1_y, f_x2_y, step1, step23)

        h_ty = apps(ker_c, bvar(2), bvar(1))
        proof_ast = lam(
            T,
            lam(T, lam(T, lam(h_ty, body, name="h"), name="y"), name="x2"),
            name="x1",
        )
        return goal_ast, proof_ast

    # Right congruence: ∀ x y1 y2 : T, Ker y1 y2 -> Eq T (f x y1) (f x y2)
    dom = apps(ker_c, bvar(1), bvar(0))
    cod = apps(const(EQ_NAME, [1]), T, apps(op_c, bvar(2), bvar(1)), apps(op_c, bvar(2), bvar(0)))
    goal_ast = forall_(T, forall_(T, forall_(T, arrow(dom, cod), name="y2"), name="y1"), name="x")

    # Proof binders: x (3), y1 (2), y2 (1), h (0)
    x, y1, y2, h = bvar(3), bvar(2), bvar(1), bvar(0)
    py1 = app(phi_c, y1)
    py2 = app(phi_c, y2)
    f_x_y1 = apps(op_c, x, y1)
    f_x_py1 = apps(op_c, x, py1)
    f_x_py2 = apps(op_c, x, py2)
    f_x_y2 = apps(op_c, x, y2)

    step1 = apps(const(EQ_SYMM_NAME, [1]), T, f_x_py1, f_x_y1, apps(fac_c, x, y1))
    fn_ctx = lam(T, apps(op_c, bvar(4), bvar(0)), name="z")  # x is bvar(3) outside -> bvar(4) inside
    step2 = apps(const(CONGR_ARG_NAME, [1, 1]), T, T, fn_ctx, py1, py2, h)
    step3 = apps(fac_c, x, y2)
    step23 = apps(const(EQ_TRANS_NAME, [1]), T, f_x_py1, f_x_py2, f_x_y2, step2, step3)
    body = apps(const(EQ_TRANS_NAME, [1]), T, f_x_y1, f_x_py1, f_x_y2, step1, step23)

    h_ty = apps(ker_c, bvar(1), bvar(0))
    proof_ast = lam(
        T,
        lam(T, lam(T, lam(h_ty, body, name="h"), name="y2"), name="y1"),
        name="x",
    )
    return goal_ast, proof_ast


def _sample_check_eq(
    num_vars: int,
    lhs: SymTerm,
    rhs: SymTerm,
    ops_map: dict[str, RecursiveOp],
    samples: tuple[SymTerm, ...],
) -> bool:
    """Return True iff ``lhs == rhs`` on all assignments from ``samples``."""
    sub_samples = samples[: min(len(samples), 6 if num_vars <= 2 else 4)]
    for xs in product(sub_samples, repeat=num_vars):
        env = {f"v{i}": xs[i] for i in range(num_vars)}
        if _sym_reduce(_sym_subst(lhs, env), ops_map) != _sym_reduce(_sym_subst(rhs, env), ops_map):
            return False
    return True


def _build_ctor_disjoint_proof(
    schema: InfiniteSchema,
    c_idx_lhs: int,
    lhs_ast: Term,
    rhs_ast: Term,
    h_eq_ast: Term,
    target_prop_ast: Term,
) -> Term:
    """Zero-axiom F1 proof of ``target_prop_ast`` from ``h_eq_ast : Eq T (c_i ...) (c_j ...)`` (``i != j``).

    Constructs an inline discriminator ``disc : T -> Prop`` via ``T.rec.{1}`` returning
    ``MG.F1.True`` on constructor ``c_idx_lhs`` and ``MG.F1.False`` on all other constructors,
    transports ``MG.F1.True.intro`` across ``h_eq_ast`` via ``MG.F1.Eq.rec.{0, 1}``,
    and eliminates ``MG.F1.False`` via ``MG.F1.False.rec.{0}``.
    """
    T = const(schema.name)
    motive_disc = lam(T, PROP, name="_")
    disc_branches: list[Term] = []
    for k, ar_k in enumerate(schema.arity_sig):
        br: Term = const("MG.F1.True") if k == c_idx_lhs else const("MG.F1.False")
        # Wrap in ar_k IH binders (Prop) then ar_k arg binders (T)
        for _ in range(ar_k):
            br = lam(PROP, br, name="_ih")
        for _ in range(ar_k):
            br = lam(T, br, name="_x")
        disc_branches.append(br)
    # Closed discriminator: fun (t : T) => T.rec.{1} (fun _ => Prop) br_0 ... br_{n-1} t
    disc = lam(T, apps(const(f"{schema.name}.rec", [1]), motive_disc, *disc_branches, bvar(0)), name="t")

    # motive_eq = fun (x : T) (_ : Eq T lhs_ast x) => disc x
    motive_eq = lam(
        T,
        lam(
            apps(const(EQ_NAME, [1]), T, shift_bvars(lhs_ast, 1, 0), bvar(0)),
            app(disc, bvar(1)),
            name="_",
        ),
        name="x",
    )
    false_pf = apps(
        const(EQ_REC_NAME, [0, 1]),
        T,
        lhs_ast,
        motive_eq,
        const("MG.F1.True.intro"),
        rhs_ast,
        h_eq_ast,
    )
    return apps(
        const("MG.F1.False.rec", [0]),
        lam(const("MG.F1.False"), shift_bvars(target_prop_ast, 1, 0), name="_"),
        false_pf,
    )


def _build_ctor_proj_proof(
    schema: InfiniteSchema,
    c_idx: int,
    arg_pos: int,
    lhs_ctor_ast: Term,
    rhs_ctor_ast: Term,
    h_eq_ast: Term,
) -> Term | None:
    """Zero-axiom F1 proof of ``Eq T lhs_arg rhs_arg`` from ``Eq T (c_k lhs_args) (c_k rhs_args)``.

    Constructs an inline projection ``proj : T -> T`` via ``T.rec.{1}`` returning ``x_{arg_pos}``
    on constructor ``c_idx`` and a nullary base constructor on all other constructors, then
    applies ``MG.H.congr_arg.{1, 1}``.
    """
    base_indices = [k for k, a in enumerate(schema.arity_sig) if a == 0]
    if not base_indices:
        return None
    base_ctor = const(schema.ctor_names[base_indices[0]])
    T = const(schema.name)
    motive_proj = lam(T, T, name="_")
    proj_branches: list[Term] = []
    for k, ar_k in enumerate(schema.arity_sig):
        if k == c_idx:
            # Outside->inside: x_0 .. x_{ar_k-1}, ih_0 .. ih_{ar_k-1} => x_{arg_pos} = bvar(2*ar_k - 1 - arg_pos)
            br: Term = bvar(2 * ar_k - 1 - arg_pos)
        else:
            br = base_ctor
        for _ in range(ar_k):
            br = lam(T, br, name="_ih")
        for _ in range(ar_k):
            br = lam(T, br, name="_x")
        proj_branches.append(br)
    proj = lam(T, apps(const(f"{schema.name}.rec", [1]), motive_proj, *proj_branches, bvar(0)), name="t")
    return apps(
        const(CONGR_ARG_NAME, [1, 1]),
        T,
        T,
        proj,
        lhs_ctor_ast,
        rhs_ctor_ast,
        h_eq_ast,
    )


def prove_reverse_observational_equivalence(
    schema: InfiniteSchema,
    op: RecursiveOp,
    phi_op: RecursiveOp,
    partition: BehavioralPartition,
) -> tuple[Term, Term, SymTerm] | None:
    """Attempt to construct a ZERO-AXIOM F1 proof of the reverse observational equivalence:

      Left:  ``∀ a b : T, (∀ y : T, Eq T (f a y) (f b y)) -> Eq T (phi a) (phi b)``
      Right: ``∀ a b : T, (∀ x : T, Eq T (f x a) (f x b)) -> Eq T (phi a) (phi b)``

    Uses single-probe specialization ``h y0`` + double structural induction on ``(a, b)`` +
    zero-axiom constructor injectivity and disjointness via ``T.rec.{1}``.
    Returns ``(goal_ast, proof_ast, probe_sym)`` if constructed, else ``None``.
    """
    side = partition.side
    phi_name = phi_op.name
    op_name = op.name
    ops_map = {op_name: op, phi_name: phi_op}
    T = const(schema.name)

    def _obs_sym(t: SymTerm, probe_sym: SymTerm) -> SymTerm:
        if side == "left":
            return ("op", op_name, (t, probe_sym))
        return ("op", op_name, (probe_sym, t))

    # 1. Find candidate separating ground probes y0 (smallest first)
    cand_probes: list[SymTerm] = []
    seen_p: set[SymTerm] = set()
    for p in sorted(partition.samples, key=lambda s: (_sym_size(s), str(s))):
        if p in seen_p:
            continue
        seen_p.add(p)
        # Check if obs(., p) has the exact same kernel as phi(.) on partition.samples
        obs_to_phi: dict[SymTerm, SymTerm] = {}
        ok_p = True
        for s in partition.samples:
            ov = _sym_reduce(_obs_sym(s, p), ops_map)
            pv = _sym_reduce(("op", phi_name, (s,)), ops_map)
            prev = obs_to_phi.get(ov)
            if prev is not None and prev != pv:
                ok_p = False
                break
            obs_to_phi[ov] = pv
        if ok_p:
            cand_probes.append(p)
        if len(cand_probes) >= 3:
            break

    if not cand_probes:
        return None

    # Goal AST: ∀ (a b : T), (∀ y : T, Eq T (f a y) (f b y)) -> Eq T (phi a) (phi b)
    if side == "left":
        obs_hyp_goal = forall_(
            T,
            apps(
                const(EQ_NAME, [1]),
                T,
                apps(const(op_name), bvar(2), bvar(0)),
                apps(const(op_name), bvar(1), bvar(0)),
            ),
            name="y",
        )
    else:
        obs_hyp_goal = forall_(
            T,
            apps(
                const(EQ_NAME, [1]),
                T,
                apps(const(op_name), bvar(0), bvar(2)),
                apps(const(op_name), bvar(0), bvar(1)),
            ),
            name="x",
        )
    eq_phi_goal = apps(
        const(EQ_NAME, [1]),
        T,
        app(const(phi_name), bvar(1)),
        app(const(phi_name), bvar(0)),
    )
    goal_ast = forall_(T, forall_(T, arrow(obs_hyp_goal, eq_phi_goal), name="b"), name="a")

    # 2. Try each separating probe y0 to build the double-induction proof of P(a, b)
    for y0 in cand_probes:
        y0_ast = _sym_to_ast(y0, schema, {})

        def _obs_ast(t_ast: Term) -> Term:
            if side == "left":
                return apps(const(op_name), t_ast, y0_ast)
            return apps(const(op_name), y0_ast, t_ast)

        # Outer motive M_a = fun (a : T) => ∀ (b : T), Eq T (obs a) (obs b) -> Eq T (phi a) (phi b)
        m_a = lam(
            T,
            forall_(
                T,
                arrow(
                    apps(const(EQ_NAME, [1]), T, _obs_ast(bvar(1)), _obs_ast(bvar(0))),
                    apps(const(EQ_NAME, [1]), T, app(const(phi_name), bvar(1)), app(const(phi_name), bvar(0))),
                ),
                name="b",
            ),
            name="a",
        )

        outer_branches: list[Term] = []
        outer_ok = True

        for i, ar_i in enumerate(schema.arity_sig):
            a_var_map = {f"a{m}": 2 * ar_i - 1 - m for m in range(ar_i)}
            a_term: SymTerm = ("ctor", i, tuple(("var", f"a{m}") for m in range(ar_i)))
            obs_a = _sym_reduce(_obs_sym(a_term, y0), ops_map)
            phi_a = _sym_reduce(("op", phi_name, (a_term,)), ops_map)

            # Shortcut 1: transparent constructor on a (obs(c_i ...) == obs(a_m) and phi(c_i ...) == phi(a_m))
            body_i: Term | None = None
            for m in range(ar_i):
                am_sym: SymTerm = ("var", f"a{m}")
                if (
                    obs_a == _sym_reduce(_obs_sym(am_sym, y0), ops_map)
                    and phi_a == _sym_reduce(("op", phi_name, (am_sym,)), ops_map)
                ):
                    body_i = bvar(ar_i - 1 - m)
                    break

            if body_i is None:
                # Inner induction on b via T.rec.{0}
                a_map_mb = {k: v + 1 for k, v in a_var_map.items()}
                obs_a_mb = _sym_to_ast(obs_a, schema, a_map_mb)
                phi_a_mb = _sym_to_ast(phi_a, schema, a_map_mb)
                m_b = lam(
                    T,
                    arrow(
                        apps(const(EQ_NAME, [1]), T, obs_a_mb, _obs_ast(bvar(0))),
                        apps(const(EQ_NAME, [1]), T, phi_a_mb, app(const(phi_name), bvar(0))),
                    ),
                    name="b",
                )

                inner_branches: list[Term] = []
                inner_ok = True
                for j, ar_j in enumerate(schema.arity_sig):
                    b_term: SymTerm = ("ctor", j, tuple(("var", f"b{n}") for n in range(ar_j)))
                    obs_b = _sym_reduce(_obs_sym(b_term, y0), ops_map)
                    phi_b = _sym_reduce(("op", phi_name, (b_term,)), ops_map)

                    # Shortcut 2: transparent constructor on b
                    inner_body_j: Term | None = None
                    for n in range(ar_j):
                        bn_sym: SymTerm = ("var", f"b{n}")
                        if (
                            obs_b == _sym_reduce(_obs_sym(bn_sym, y0), ops_map)
                            and phi_b == _sym_reduce(("op", phi_name, (bn_sym,)), ops_map)
                        ):
                            inner_body_j = bvar(ar_j - 1 - n)
                            break

                    if inner_body_j is None:
                        # Introduce h : Eq T obs_a obs_b at depth 2*ar_i + 2*ar_j + 1
                        var_map_no_h: dict[str, int] = {}
                        for m in range(ar_i):
                            var_map_no_h[f"a{m}"] = 2 * ar_j + 2 * ar_i - 1 - m
                        for n in range(ar_j):
                            var_map_no_h[f"b{n}"] = 2 * ar_j - 1 - n

                        var_map_h = {k: v + 1 for k, v in var_map_no_h.items()}
                        ih_a_bvars = {m: 1 + 2 * ar_j + ar_i - 1 - m for m in range(ar_i)}
                        b_bvars = {n: 1 + 2 * ar_j - 1 - n for n in range(ar_j)}

                        def _to_ast_h(sym_t: SymTerm) -> Term:
                            return _sym_to_ast(sym_t, schema, var_map_h)

                        def _solve_sub(
                            cur_l: SymTerm,
                            cur_r: SymTerm,
                            cur_h: Term,
                            tgt_l: SymTerm,
                            tgt_r: SymTerm,
                            depth: int = 0,
                        ) -> Term | None:
                            if depth > 6:
                                return None
                            if tgt_l == tgt_r:
                                return apps(const(EQ_REFL_NAME, [1]), T, _to_ast_h(tgt_l))

                            # Disjoint or matching constructors in hypothesis
                            if cur_l[0] == "ctor" and cur_r[0] == "ctor":
                                if cur_l[1] != cur_r[1]:
                                    tgt_prop = apps(
                                        const(EQ_NAME, [1]), T, _to_ast_h(tgt_l), _to_ast_h(tgt_r)
                                    )
                                    return _build_ctor_disjoint_proof(
                                        schema, cur_l[1], _to_ast_h(cur_l), _to_ast_h(cur_r), cur_h, tgt_prop
                                    )
                                c_id = cur_l[1]
                                l_args = cur_l[2]
                                r_args = cur_r[2]
                                if len(l_args) == 1:
                                    h0 = _build_ctor_proj_proof(
                                        schema, c_id, 0, _to_ast_h(cur_l), _to_ast_h(cur_r), cur_h
                                    )
                                    if h0 is not None:
                                        res = _solve_sub(l_args[0], r_args[0], h0, tgt_l, tgt_r, depth + 1)
                                        if res is not None:
                                            return res
                                elif len(l_args) == 2:
                                    h0 = _build_ctor_proj_proof(
                                        schema, c_id, 0, _to_ast_h(cur_l), _to_ast_h(cur_r), cur_h
                                    )
                                    h1 = _build_ctor_proj_proof(
                                        schema, c_id, 1, _to_ast_h(cur_l), _to_ast_h(cur_r), cur_h
                                    )
                                    if (
                                        h0 is not None
                                        and h1 is not None
                                        and tgt_l[0] == "ctor"
                                        and tgt_r[0] == "ctor"
                                        and tgt_l[1] == tgt_r[1]
                                        and len(tgt_l[2]) == 2
                                    ):
                                        p0 = _solve_sub(
                                            l_args[0], r_args[0], h0, tgt_l[2][0], tgt_r[2][0], depth + 1
                                        )
                                        p1 = _solve_sub(
                                            l_args[1], r_args[1], h1, tgt_l[2][1], tgt_r[2][1], depth + 1
                                        )
                                        if p0 is not None and p1 is not None:
                                            return apps(
                                                const(CONGR_ARG2_NAME, [1, 1, 1]),
                                                T,
                                                T,
                                                T,
                                                const(schema.ctor_names[tgt_l[1]]),
                                                _to_ast_h(tgt_l[2][0]),
                                                _to_ast_h(tgt_r[2][0]),
                                                _to_ast_h(tgt_l[2][1]),
                                                _to_ast_h(tgt_r[2][1]),
                                                p0,
                                                p1,
                                            )
                                    if h0 is not None:
                                        r0 = _solve_sub(l_args[0], r_args[0], h0, tgt_l, tgt_r, depth + 1)
                                        if r0 is not None:
                                            return r0
                                    if h1 is not None:
                                        r1 = _solve_sub(l_args[1], r_args[1], h1, tgt_l, tgt_r, depth + 1)
                                        if r1 is not None:
                                            return r1

                            # Direct match with outer IH: cur_l == obs(a_m), cur_r == obs(b_n)
                            for m in range(ar_i):
                                am_s: SymTerm = ("var", f"a{m}")
                                if cur_l == _sym_reduce(_obs_sym(am_s, y0), ops_map):
                                    for n in range(ar_j):
                                        bn_s: SymTerm = ("var", f"b{n}")
                                        if cur_r == _sym_reduce(_obs_sym(bn_s, y0), ops_map):
                                            phi_am = _sym_reduce(("op", phi_name, (am_s,)), ops_map)
                                            phi_bn = _sym_reduce(("op", phi_name, (bn_s,)), ops_map)
                                            if tgt_l == phi_am and tgt_r == phi_bn:
                                                return apps(bvar(ih_a_bvars[m]), bvar(b_bvars[n]), cur_h)

                            # Direct variable equality match: cur_l == tgt_l and cur_r == tgt_r
                            if cur_l == tgt_l and cur_r == tgt_r:
                                return cur_h
                            # Apply phi congruence if tgt_l == phi(cur_l) and tgt_r == phi(cur_r)
                            if (
                                tgt_l == _sym_reduce(("op", phi_name, (cur_l,)), ops_map)
                                and tgt_r == _sym_reduce(("op", phi_name, (cur_r,)), ops_map)
                            ):
                                return apps(
                                    const(CONGR_ARG_NAME, [1, 1]),
                                    T,
                                    T,
                                    const(phi_name),
                                    _to_ast_h(cur_l),
                                    _to_ast_h(cur_r),
                                    cur_h,
                                )

                            # Peel matching unary constructor on target
                            if (
                                tgt_l[0] == "ctor"
                                and tgt_r[0] == "ctor"
                                and tgt_l[1] == tgt_r[1]
                                and len(tgt_l[2]) == 1
                            ):
                                sub = _solve_sub(cur_l, cur_r, cur_h, tgt_l[2][0], tgt_r[2][0], depth + 1)
                                if sub is not None:
                                    return apps(
                                        const(CONGR_ARG_NAME, [1, 1]),
                                        T,
                                        T,
                                        const(schema.ctor_names[tgt_l[1]]),
                                        _to_ast_h(tgt_l[2][0]),
                                        _to_ast_h(tgt_r[2][0]),
                                        sub,
                                    )
                            return None

                        h_body = _solve_sub(obs_a, obs_b, bvar(0), phi_a, phi_b)
                        if h_body is None:
                            inner_ok = False
                            break
                        h_ty = apps(
                            const(EQ_NAME, [1]),
                            T,
                            _sym_to_ast(obs_a, schema, var_map_no_h),
                            _sym_to_ast(obs_b, schema, var_map_no_h),
                        )
                        inner_body_j = lam(h_ty, h_body, name="h")

                    # Wrap inner_body_j in ar_j IH binders (M_b b_n) then ar_j arg binders (b_n : T)
                    br_j = inner_body_j
                    for n in range(ar_j - 1, -1, -1):
                        # At this binder position, b_0..b_{ar_j-1} and ih_b_0..ih_b_{n-1} are in scope
                        # M_b shifted by (ar_j + n) to account for b_0..b_{ar_j-1} and ih_0..ih_{n-1}
                        # Actually b_n is at index (ar_j - 1 - n) + n = ar_j - 1!
                        mb_shifted = shift_bvars(m_b, ar_j + n, 0)
                        ih_ty_n = app(mb_shifted, bvar(ar_j - 1))
                        br_j = lam(ih_ty_n, br_j, name=f"ih_b{n}")
                    for n in range(ar_j - 1, -1, -1):
                        br_j = lam(T, br_j, name=f"b{n}")
                    inner_branches.append(br_j)

                if not inner_ok:
                    outer_ok = False
                    break
                body_i = apps(const(f"{schema.name}.rec", [0]), m_b, *inner_branches)

            # Wrap body_i in ar_i IH binders (M_a a_m) then ar_i arg binders (a_m : T)
            br_i = body_i
            for m in range(ar_i - 1, -1, -1):
                # m_a is closed; a_m is at index (ar_i - 1 - m) + m = ar_i - 1
                ih_ty_m = app(m_a, bvar(ar_i - 1))
                br_i = lam(ih_ty_m, br_i, name=f"ih_a{m}")
            for m in range(ar_i - 1, -1, -1):
                br_i = lam(T, br_i, name=f"a{m}")
            outer_branches.append(br_i)

        if not outer_ok:
            continue

        # Closed proof of ∀ (a b : T), Eq T (obs a) (obs b) -> Eq T (phi a) (phi b)
        p_proof = apps(const(f"{schema.name}.rec", [0]), m_a, *outer_branches)

        # Final proof: fun (a b : T) (h : ∀ y, Eq T (f a y) (f b y)) => p_proof a b (h y0_ast)
        final_body = apps(p_proof, bvar(2), bvar(1), app(bvar(0), y0_ast))
        final_proof = lam(T, lam(T, lam(obs_hyp_goal, final_body, name="h"), name="b"), name="a")
        return goal_ast, final_proof, y0

    return None


def formalize_and_prove_concept(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    op: RecursiveOp,
    partition: BehavioralPartition,
    *,
    concept_id: int = 1,
    max_candidates: int = 8000,
) -> InventedConcept | None:
    """Synthesize ``phi``, define ``phi`` and ``Ker`` in Lean F1, and prove Factorization,
    Observational Congruence, and Image Reduction / Invariance laws (``used_axioms == []``).
    """
    synth = synthesize_invariant_map(schema, op, partition, max_candidates=max_candidates)
    if synth is None:
        return None
    branch_templates, _is_normalizer = synth

    T = const(schema.name)
    phi_name = f"MG.Concept.Phi_{concept_id:04d}"
    phi_ty = arrow(T, T)
    phi_ast = _build_recursor_op_ast(schema, 1, branch_templates)

    res_phi = client.check_decl(define_decl(phi_name, phi_ty, phi_ast), commit=True)
    if not res_phi.get("ok") or res_phi.get("used_axioms"):
        return None
    db.record_declaration("def", phi_name, phi_ty, value_ast=phi_ast, used_axioms=[], origin="abstraction")
    phi_op = RecursiveOp(phi_name, schema.name, 1, branch_templates, phi_ast)
    phi_decl_size = ast_size(phi_ty) + ast_size(phi_ast)

    # Define observational equivalence relation Ker(x1, x2) := Eq T (phi x1) (phi x2)
    ker_name = f"MG.Rel.Ker_{concept_id:04d}"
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
    if not res_ker.get("ok") or res_ker.get("used_axioms"):
        return None
    db.record_declaration("def", ker_name, ker_ty, value_ast=ker_val, used_axioms=[], origin="abstraction")
    ker_decl_size = ast_size(ker_ty) + ast_size(ker_val)

    ops_map = {op.name: op, phi_name: phi_op}
    laws: dict[str, ConceptLaw] = {}
    proved_eqs: list[ProvedEquation] = []

    def _try_prove_eq_law(kind: str, thm_suffix: str, nv: int, lhs: SymTerm, rhs: SymTerm) -> ConceptLaw | None:
        if not _sample_check_eq(nv, lhs, rhs, ops_map, partition.samples):
            return None
        pf, method = prove_equation_by_induction(
            schema, ops_map, nv, lhs, rhs, proved_eqs, allow_induction=True
        )
        if pf is None:
            return None
        goal_ast = _build_eq_goal_ast(schema, nv, lhs, rhs)
        thm_name = f"MG.Concept.{thm_suffix}_{concept_id:04d}"
        res = client.check_decl(prove_decl(thm_name, goal_ast, pf), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            return None
        db.record_declaration("theorem", thm_name, goal_ast, value_ast=pf, used_axioms=[], origin="abstraction")
        law = ConceptLaw(
            kind=kind,
            name=thm_name,
            num_vars=nv,
            goal_ast=goal_ast,
            proof_ast=pf,
            lhs_sym=lhs,
            rhs_sym=rhs,
            method=method,
            decl_ast_size=ast_size(goal_ast) + ast_size(pf),
        )
        laws[kind] = law
        proved_eqs.append(ProvedEquation(thm_name, schema.name, nv, lhs, rhs, goal_ast, method))
        return law

    v0: SymTerm = ("var", "v0")
    v1: SymTerm = ("var", "v1")
    phi_v0: SymTerm = ("op", phi_name, (v0,))
    phi_v1: SymTerm = ("op", phi_name, (v1,))
    f_v0_v1: SymTerm = ("op", op.name, (v0, v1))

    # 1. Normalizer / Factorization Law
    if partition.side == "left":
        fac_kind = "factor_left"
        fac_law = _try_prove_eq_law(fac_kind, "FactorL", 2, ("op", op.name, (phi_v0, v1)), f_v0_v1)
    else:
        fac_kind = "factor_right"
        fac_law = _try_prove_eq_law(fac_kind, "FactorR", 2, ("op", op.name, (v0, phi_v1)), f_v0_v1)

    # 2. Observational Congruence Law (0-induction derivation from Factorization Law)
    if fac_law is not None:
        cong_kind = "cong_left" if partition.side == "left" else "cong_right"
        cong_suffix = "CongL" if partition.side == "left" else "CongR"
        cong_goal, cong_pf = _build_congruence_law_ast(
            schema, op, phi_name, ker_name, fac_law.name, partition.side
        )
        cong_name = f"MG.Concept.{cong_suffix}_{concept_id:04d}"
        res_cong = client.check_decl(prove_decl(cong_name, cong_goal, cong_pf), commit=True)
        if res_cong.get("ok") and not res_cong.get("used_axioms"):
            db.record_declaration(
                "theorem", cong_name, cong_goal, value_ast=cong_pf, used_axioms=[], origin="abstraction"
            )
            laws[cong_kind] = ConceptLaw(
                kind=cong_kind,
                name=cong_name,
                num_vars=3,
                goal_ast=cong_goal,
                proof_ast=cong_pf,
                lhs_sym=None,
                rhs_sym=None,
                method="direct_congruence_from_factorization",
                decl_ast_size=ast_size(cong_goal) + ast_size(cong_pf),
            )

        # 2b. Reverse-Direction Observational Equivalence (zero-axiom F1 biconditional)
        rev_res = prove_reverse_observational_equivalence(schema, op, phi_op, partition)
        if rev_res is not None:
            rev_goal, rev_pf, _probe_sym = rev_res
            rev_name = f"MG.Concept.RevEquiv_{concept_id:04d}"
            res_rev = client.check_decl(prove_decl(rev_name, rev_goal, rev_pf), commit=True)
            if res_rev.get("ok") and not res_rev.get("used_axioms"):
                db.record_declaration(
                    "theorem", rev_name, rev_goal, value_ast=rev_pf, used_axioms=[], origin="abstraction"
                )
                laws["rev_equiv"] = ConceptLaw(
                    kind="rev_equiv",
                    name=rev_name,
                    num_vars=2,
                    goal_ast=rev_goal,
                    proof_ast=rev_pf,
                    lhs_sym=None,
                    rhs_sym=None,
                    method="double_induction_ctor_inj_disj",
                    decl_ast_size=ast_size(rev_goal) + ast_size(rev_pf),
                )

    # 3. Idempotence & Image Reduction / Invariance Laws
    _try_prove_eq_law("idem", "Idem", 1, ("op", phi_name, (phi_v0,)), phi_v0)
    _try_prove_eq_law("img_right", "ImgR", 2, ("op", phi_name, (f_v0_v1,)), phi_v1)
    _try_prove_eq_law("img_left", "ImgL", 2, ("op", phi_name, (f_v0_v1,)), phi_v0)
    _try_prove_eq_law("img_endo", "ImgEndo", 2, ("op", phi_name, (f_v0_v1,)), ("op", op.name, (phi_v0, phi_v1)))
    _try_prove_eq_law("img_absorb_left", "ImgAbsL", 2, ("op", phi_name, (f_v0_v1,)), ("op", op.name, (phi_v0, v1)))
    _try_prove_eq_law("img_absorb_right", "ImgAbsR", 2, ("op", phi_name, (f_v0_v1,)), ("op", op.name, (v0, phi_v1)))

    overhead = phi_decl_size + ker_decl_size + sum(law.decl_ast_size for law in laws.values())

    return InventedConcept(
        concept_id=concept_id,
        schema=schema,
        op=op,
        side=partition.side,
        partition=partition,
        phi=phi_op,
        phi_decl_size=phi_decl_size,
        ker_name=ker_name,
        ker_decl_size=ker_decl_size,
        laws=laws,
        proved_equations=tuple(proved_eqs),
        overhead_ast_size=overhead,
    )


# ---------------------------------------------------------------------------
# 4. Induction-Free Concept Rewriting & Congruence-Lifting Prover
# ---------------------------------------------------------------------------


def _normalize_under_phi(
    term: SymTerm,
    *,
    concept: InventedConcept,
    ops_map: dict[str, RecursiveOp],
    var_map: dict[str, int],
    max_steps: int = 16,
) -> tuple[SymTerm, Term]:
    """Normalize ``phi(term)`` using proved image/idempotence laws, returning ``(norm_sym, proof_of_phi_term_eq_norm)``."""
    schema = concept.schema
    T = const(schema.name)
    phi_name = concept.phi.name
    op_name = concept.op.name

    def _to_ast(t: SymTerm) -> Term:
        return _sym_to_ast(t, schema, var_map)

    def _refl(t: SymTerm) -> Term:
        return apps(const(EQ_REFL_NAME, [1]), T, _to_ast(t))

    def _trans(a: SymTerm, b: SymTerm, c: SymTerm, h1: Term, h2: Term) -> Term:
        return apps(const(EQ_TRANS_NAME, [1]), T, _to_ast(a), _to_ast(b), _to_ast(c), h1, h2)

    def _norm_phi_of(t: SymTerm, budget: int) -> tuple[SymTerm, Term]:
        # First β/ι reduce phi(t)
        start: SymTerm = _sym_reduce(("op", phi_name, (t,)), ops_map)
        if budget <= 0:
            return start, _refl(start)

        # If start is still phi(inner), try applying proved image / idempotence laws
        if start[0] == "op" and start[1] == phi_name:
            inner = start[2][0]
            if inner[0] == "op" and inner[1] == phi_name and "idem" in concept.laws:
                a = inner[2][0]
                step_pf = apps(const(concept.laws["idem"].name), _to_ast(a))
                nxt = _sym_reduce(("op", phi_name, (a,)), ops_map)
                fin, rest_pf = _norm_phi_of(a, budget - 1)
                if fin == nxt:
                    return nxt, step_pf
                return fin, _trans(start, nxt, fin, step_pf, rest_pf)

            if inner[0] == "op" and inner[1] == op_name:
                a, b = inner[2]
                if "img_right" in concept.laws:
                    step_pf = apps(const(concept.laws["img_right"].name), _to_ast(a), _to_ast(b))
                    nxt = _sym_reduce(("op", phi_name, (b,)), ops_map)
                    fin, rest_pf = _norm_phi_of(b, budget - 1)
                    if fin == nxt:
                        return nxt, step_pf
                    return fin, _trans(start, nxt, fin, step_pf, rest_pf)

                if "img_left" in concept.laws:
                    step_pf = apps(const(concept.laws["img_left"].name), _to_ast(a), _to_ast(b))
                    nxt = _sym_reduce(("op", phi_name, (a,)), ops_map)
                    fin, rest_pf = _norm_phi_of(a, budget - 1)
                    if fin == nxt:
                        return nxt, step_pf
                    return fin, _trans(start, nxt, fin, step_pf, rest_pf)

                if "img_endo" in concept.laws:
                    step_pf = apps(const(concept.laws["img_endo"].name), _to_ast(a), _to_ast(b))
                    na, pfa = _norm_phi_of(a, budget - 1)
                    nb, pfb = _norm_phi_of(b, budget - 1)
                    pa = _sym_reduce(("op", phi_name, (a,)), ops_map)
                    pb = _sym_reduce(("op", phi_name, (b,)), ops_map)
                    mid: SymTerm = _sym_reduce(("op", op_name, (pa, pb)), ops_map)
                    fin: SymTerm = _sym_reduce(("op", op_name, (na, nb)), ops_map)
                    if mid == fin:
                        return mid, step_pf
                    c2_pf = apps(
                        const(CONGR_ARG2_NAME, [1, 1, 1]),
                        T, T, T, const(op_name),
                        _to_ast(pa), _to_ast(na), _to_ast(pb), _to_ast(nb),
                        pfa, pfb,
                    )
                    return fin, _trans(start, mid, fin, step_pf, c2_pf)

        # If start reduced to a constructor application (e.g. c2(phi(x))), normalize recursively inside
        if start[0] == "ctor":
            c_idx = start[1]
            c_args = start[2]
            if len(c_args) == 1 and c_args[0][0] == "op" and c_args[0][1] == phi_name:
                na, pfa = _norm_phi_of(c_args[0][2][0], budget - 1)
                fin_c: SymTerm = ("ctor", c_idx, (na,))
                if fin_c == start:
                    return start, _refl(start)
                pf_c = apps(
                    const(CONGR_ARG_NAME, [1, 1]),
                    T, T, const(schema.ctor_names[c_idx]),
                    _to_ast(c_args[0]), _to_ast(na), pfa,
                )
                return fin_c, pf_c

        return start, _refl(start)

    return _norm_phi_of(term, max_steps)


def _prove_phi_eq(
    a: SymTerm,
    b: SymTerm,
    *,
    concept: InventedConcept,
    ops_map: dict[str, RecursiveOp],
    var_map: dict[str, int],
) -> Term | None:
    """Prove ``Eq T (phi a) (phi b)`` induction-free via image/idempotence normalization."""
    schema = concept.schema
    T = const(schema.name)
    phi_name = concept.phi.name

    na, pfa = _normalize_under_phi(a, concept=concept, ops_map=ops_map, var_map=var_map)
    nb, pfb = _normalize_under_phi(b, concept=concept, ops_map=ops_map, var_map=var_map)
    if na != nb:
        return None

    pa = _sym_reduce(("op", phi_name, (a,)), ops_map)
    pb = _sym_reduce(("op", phi_name, (b,)), ops_map)
    if pa == pb:
        return apps(const(EQ_REFL_NAME, [1]), T, _sym_to_ast(pa, schema, var_map))

    def _to_ast(t: SymTerm) -> Term:
        return _sym_to_ast(t, schema, var_map)

    if pb == nb:
        return pfa
    if pa == na:
        return apps(const(EQ_SYMM_NAME, [1]), T, _to_ast(pb), _to_ast(nb), pfb)
    sym_b = apps(const(EQ_SYMM_NAME, [1]), T, _to_ast(pb), _to_ast(nb), pfb)
    return apps(const(EQ_TRANS_NAME, [1]), T, _to_ast(pa), _to_ast(na), _to_ast(pb), pfa, sym_b)


def _prove_concept_eq_body(
    lhs: SymTerm,
    rhs: SymTerm,
    *,
    concept: InventedConcept,
    ops_map: dict[str, RecursiveOp],
    var_map: dict[str, int],
    depth: int = 0,
) -> Term | None:
    """Prove ``Eq T lhs rhs`` completely WITHOUT induction using ``concept``'s laws & congruence lifting."""
    schema = concept.schema
    T = const(schema.name)
    op_name = concept.op.name
    lhs_n = _sym_reduce(lhs, ops_map)
    rhs_n = _sym_reduce(rhs, ops_map)

    def _to_ast(t: SymTerm) -> Term:
        return _sym_to_ast(t, schema, var_map)

    def _refl(t: SymTerm) -> Term:
        return apps(const(EQ_REFL_NAME, [1]), T, _to_ast(t))

    def _trans(a: SymTerm, b: SymTerm, c: SymTerm, h1: Term, h2: Term) -> Term:
        return apps(const(EQ_TRANS_NAME, [1]), T, _to_ast(a), _to_ast(b), _to_ast(c), h1, h2)

    # 1. Definitional equality
    if lhs_n == rhs_n:
        return _refl(lhs_n)

    if depth >= 5:
        return None

    # 2. Congruence Lifting on the factored binary op: f A1 B1 = f A2 B2
    if (
        lhs_n[0] == "op"
        and rhs_n[0] == "op"
        and lhs_n[1] == op_name
        and rhs_n[1] == op_name
    ):
        a1, b1 = lhs_n[2]
        a2, b2 = rhs_n[2]

        if "cong_left" in concept.laws:
            cong_c = const(concept.laws["cong_left"].name)
            # Case 2a: b1 == b2 -> single-step congruence lift!
            if b1 == b2:
                pf_phi = _prove_phi_eq(a1, a2, concept=concept, ops_map=ops_map, var_map=var_map)
                if pf_phi is not None:
                    return apps(cong_c, _to_ast(a1), _to_ast(a2), _to_ast(b1), pf_phi)
            # Case 2b: both sides differ -> lift left via cong_left, recurse on right via congr_arg
            pf_phi = _prove_phi_eq(a1, a2, concept=concept, ops_map=ops_map, var_map=var_map)
            if pf_phi is not None:
                pf_b = _prove_concept_eq_body(
                    b1, b2, concept=concept, ops_map=ops_map, var_map=var_map, depth=depth + 1
                )
                if pf_b is not None:
                    mid: SymTerm = _sym_reduce(("op", op_name, (a2, b1)), ops_map)
                    pf1 = apps(cong_c, _to_ast(a1), _to_ast(a2), _to_ast(b1), pf_phi)
                    pf2 = apps(
                        const(CONGR_ARG_NAME, [1, 1]),
                        T, T, app(const(op_name), _to_ast(a2)),
                        _to_ast(b1), _to_ast(b2), pf_b,
                    )
                    return _trans(lhs_n, mid, rhs_n, pf1, pf2)

        if "cong_right" in concept.laws:
            cong_c = const(concept.laws["cong_right"].name)
            if a1 == a2:
                pf_phi = _prove_phi_eq(b1, b2, concept=concept, ops_map=ops_map, var_map=var_map)
                if pf_phi is not None:
                    return apps(cong_c, _to_ast(a1), _to_ast(b1), _to_ast(b2), pf_phi)
            pf_phi = _prove_phi_eq(b1, b2, concept=concept, ops_map=ops_map, var_map=var_map)
            if pf_phi is not None:
                pf_a = _prove_concept_eq_body(
                    a1, a2, concept=concept, ops_map=ops_map, var_map=var_map, depth=depth + 1
                )
                if pf_a is not None:
                    mid = _sym_reduce(("op", op_name, (a2, b1)), ops_map)
                    pf1 = apps(
                        const(CONGR_ARG2_NAME, [1, 1, 1]),
                        T, T, T, const(op_name),
                        _to_ast(a1), _to_ast(a2), _to_ast(b1), _to_ast(b1),
                        pf_a, _refl(b1),
                    )
                    pf2 = apps(cong_c, _to_ast(a2), _to_ast(b1), _to_ast(b2), pf_phi)
                    return _trans(lhs_n, mid, rhs_n, pf1, pf2)

    # 3. Structural congruence on constructors or ops
    if lhs_n[0] == rhs_n[0] and lhs_n[1] == rhs_n[1] and lhs_n[0] in ("ctor", "op"):
        head_ast = const(schema.ctor_names[lhs_n[1]]) if lhs_n[0] == "ctor" else const(lhs_n[1])
        la = lhs_n[2]
        ra = rhs_n[2]
        if len(la) == 1:
            sub_pf = _prove_concept_eq_body(
                la[0], ra[0], concept=concept, ops_map=ops_map, var_map=var_map, depth=depth + 1
            )
            if sub_pf is not None:
                return apps(const(CONGR_ARG_NAME, [1, 1]), T, T, head_ast, _to_ast(la[0]), _to_ast(ra[0]), sub_pf)
        elif len(la) == 2:
            pf0 = _prove_concept_eq_body(
                la[0], ra[0], concept=concept, ops_map=ops_map, var_map=var_map, depth=depth + 1
            )
            pf1 = _prove_concept_eq_body(
                la[1], ra[1], concept=concept, ops_map=ops_map, var_map=var_map, depth=depth + 1
            )
            if pf0 is not None and pf1 is not None:
                return apps(
                    const(CONGR_ARG2_NAME, [1, 1, 1]),
                    T, T, T, head_ast,
                    _to_ast(la[0]), _to_ast(ra[0]), _to_ast(la[1]), _to_ast(ra[1]),
                    pf0, pf1,
                )

    # 4. Fallback: induction-free equational rewriting using concept's proved equations
    return _prove_branch_eq(
        lhs_n,
        rhs_n,
        schema=schema,
        ops=ops_map,
        var_map=var_map,
        ihs=[],
        proved_lemmas=list(concept.proved_equations),
        depth=depth,
    )


def prove_by_concept_rewriting(
    concept: InventedConcept,
    num_vars: int,
    lhs_sym: SymTerm,
    rhs_sym: SymTerm,
) -> tuple[Term | None, str]:
    """Attempt an INDUCTION-FREE proof of ``∀ v0..v_{k-1} : T, lhs = rhs`` using ``concept``."""
    T = const(concept.schema.name)
    ops_map = {concept.op.name: concept.op, concept.phi.name: concept.phi}
    var_map = {f"v{i}": num_vars - 1 - i for i in range(num_vars)}

    body = _prove_concept_eq_body(lhs_sym, rhs_sym, concept=concept, ops_map=ops_map, var_map=var_map)
    if body is None:
        return None, "unsolved_concept"

    pf = body
    for i in range(num_vars - 1, -1, -1):
        pf = lam(T, pf, name=f"v{i}")
    return pf, "concept_congruence_rewriting"


# ---------------------------------------------------------------------------
# 5. Held-Out Complex Equation Generation & MDL / Solve-Rate Evaluation
# ---------------------------------------------------------------------------


def generate_heldout_equations(
    schema: InfiniteSchema,
    op: RecursiveOp,
    *,
    exclude_keys: set[tuple[int, SymTerm, SymTerm]] | None = None,
    min_total_size: int = 6,
    max_total_size: int = 12,
    max_term_size: int = 7,
    max_equations: int = 24,
) -> list[HeldOutEquation]:
    """Generate sample-validated complex equations over ``op`` (size 6-12, 2-4 vars)
    for held-out solve-rate and MDL compression evaluation.
    """
    ops_map = {op.name: op}
    samples = tuple(enumerate_closed_samples(schema, max_depth=3, max_samples=10))
    excluded = exclude_keys or set()

    # Build a diverse pool of complex terms over (op + constructors) with 2, 3, and 4 variables
    base_ctors = [(const(schema.ctor_names[i]), 0) for i, a in enumerate(schema.arity_sig) if a == 0]
    unary_ctors = [(const(schema.ctor_names[i]), 1) for i, a in enumerate(schema.arity_sig) if a == 1]

    out: list[HeldOutEquation] = []
    seen_norm: set[tuple[int, SymTerm, SymTerm]] = set(excluded)

    # Two tiers: (A) pure op + base_ctors (size up to 7, 3-4 vars), (B) op + unary ctors (size up to 6, 2-3 vars)
    configs: list[tuple[int, int, int, list[tuple[Term, int]]]] = [
        (3, 5, 180, base_ctors + [(const(op.name), 2)]),
        (4, 7, 260, [(const(op.name), 2)]),
        (3, 6, 220, unary_ctors[:2] + [(const(op.name), 2)]),
        (2, 6, 160, unary_ctors[:2] + [(const(op.name), 2)]),
    ]

    for nv, tsize, max_t, sym_list in configs:
        if len(out) >= max_equations:
            break
        v_terms = [bvar(i) for i in range(nv)]
        bvar_names = [f"v{i}" for i in range(nv)]
        cand_asts = enumerate_ast_terms(v_terms, sym_list, max_size=tsize, max_terms=max_t)

        sub_s = samples[: (5 if nv <= 2 else (4 if nv == 3 else 3))]
        assigns = list(product(sub_s, repeat=nv))
        buckets: dict[tuple[SymTerm, ...], list[SymTerm]] = {}

        for ast_t in cand_asts:
            sym_t = _ast_to_sym(ast_t, schema, bvar_names, {op.name})
            sig = tuple(
                _sym_reduce(_sym_subst(sym_t, {f"v{i}": xs[i] for i in range(nv)}), ops_map)
                for xs in assigns
            )
            bucket = buckets.setdefault(sig, [])
            for rep in bucket:
                # Orient larger term on LHS
                lhs_raw, rhs_raw = (sym_t, rep) if _sym_size(sym_t) >= _sym_size(rep) else (rep, sym_t)
                if _sym_reduce(lhs_raw, ops_map) == _sym_reduce(rhs_raw, ops_map):
                    continue
                nnv, nl, nr = _normalize_subgoal(lhs_raw, rhs_raw)
                tot_sz = _sym_size(nl) + _sym_size(nr)
                if tot_sz < min_total_size or tot_sz > max_total_size:
                    continue
                if _sym_size(nl) > max_term_size:
                    continue
                if nnv < 2 or (nnv, nl, nr) in seen_norm or (nnv, nr, nl) in seen_norm:
                    continue
                # Must actually mention op
                if op.name not in str(nl) and op.name not in str(nr):
                    continue
                # Stronger sample check on deeper samples before adding
                if not _sample_check_eq(nnv, nl, nr, ops_map, samples):
                    continue
                seen_norm.add((nnv, nl, nr))
                goal_ast = _build_eq_goal_ast(schema, nnv, nl, nr)
                out.append(
                    HeldOutEquation(
                        num_vars=nnv,
                        lhs_sym=nl,
                        rhs_sym=nr,
                        goal_ast=goal_ast,
                        lhs_size=_sym_size(nl),
                        rhs_size=_sym_size(nr),
                        total_size=tot_sz,
                    )
                )
                if len(out) >= max_equations:
                    break
            if len(out) >= max_equations:
                break
            if len(bucket) < 3:
                bucket.append(sym_t)

    return out


# ---------------------------------------------------------------------------
# 5b. Transitive Dependency-Closure MDL Accounting (v4.1 Fix 1 — §2.4)
# ---------------------------------------------------------------------------


def _collect_ast_consts(node: Term | None) -> set[str]:
    """Collect all constant names referenced in a Term AST (handles both ``tag`` and ``kind``)."""
    if node is None:
        return set()
    found: set[str] = set()

    def _walk(cur: Any) -> None:
        if not isinstance(cur, Mapping):
            return
        tag = cur.get("tag") or cur.get("kind")
        if tag == "const":
            name = cur.get("name")
            if isinstance(name, str):
                found.add(name)
        elif tag == "app":
            _walk(cur.get("fn"))
            _walk(cur.get("arg"))
        elif tag in ("lam", "forall"):
            _walk(cur.get("binderType"))
            _walk(cur.get("body"))
        elif tag == "let":
            _walk(cur.get("type"))
            _walk(cur.get("val"))
            _walk(cur.get("body"))

    _walk(node)
    return found


def build_decl_lookup(db: KnowledgeDB) -> dict[str, tuple[Term, Term | None]]:
    """Build a ``name -> (type_ast, value_ast)`` lookup dictionary from ``KnowledgeDB``."""
    lookup: dict[str, tuple[Term, Term | None]] = {}
    for rec in db.list_declarations():
        name = rec.get("name")
        if isinstance(name, str) and rec.get("type_ast") is not None:
            lookup[name] = (rec["type_ast"], rec.get("value_ast"))
    return lookup


def build_shared_base_names(
    schema: InfiniteSchema,
    op: RecursiveOp,
    db: KnowledgeDB | None = None,
) -> frozenset[str]:
    """Build the set of shared base constants excluded identically from BOTH baseline
    and concept dependency-closure MDL:
      - F1 foundation constants & foundation equality helpers (``origin == 'foundation'``)
      - Target inductive type ``T``, its recursor ``T.rec``, and its constructors
      - Target binary operation ``op.name``
    """
    shared: set[str] = {
        schema.name,
        f"{schema.name}.rec",
        *schema.ctor_names,
        op.name,
        EQ_NAME,
        EQ_REFL_NAME,
        EQ_REC_NAME,
        EQ_SYMM_NAME,
        EQ_TRANS_NAME,
        CONGR_ARG_NAME,
        CONGR_ARG2_NAME,
        "MG.F1.True",
        "MG.F1.True.intro",
        "MG.F1.True.rec",
        "MG.F1.False",
        "MG.F1.False.rec",
        "MG.F1.And",
        "MG.F1.And.intro",
        "MG.F1.And.rec",
        "MG.F1.Or",
        "MG.F1.Or.inl",
        "MG.F1.Or.inr",
        "MG.F1.Or.rec",
        "MG.F1.Not",
        "MG.F1.Exists",
        "MG.F1.Exists.intro",
        "MG.F1.Exists.rec",
    }
    if db is not None:
        for rec in db.list_declarations():
            if rec.get("origin") == "foundation" and isinstance(rec.get("name"), str):
                shared.add(rec["name"])
    return frozenset(shared)


def compute_transitive_dep_closure_mdl(
    proof_decls: Sequence[tuple[Term, Term] | Mapping[str, Any]],
    all_decls_by_name: Mapping[str, tuple[Term, Term | None] | Mapping[str, Any]],
    shared_base_names: AbstractSet[str],
    *,
    strict: bool = False,
    assert_zero_unresolved: bool = False,
) -> dict[str, Any]:
    """Compute exact transitive dependency-closure AST MDL for a set of proof declarations.

    Traverses every ``const`` reference inside each proof declaration's type and value,
    and recursively inside every referenced declaration's type and value, computing the
    exact deduplicated transitive dependency closure ``Dep*(P) \\ shared_base_names``.

    Sums ``ast_size(type) + ast_size(value)`` for every proof declaration in ``proof_decls``
    plus every deduplicated declaration in ``Dep*(P) \\ shared_base_names``.

    Tracks ``unresolved_refs`` for any referenced symbol not in ``shared_base_names``,
    ``MG.F1.*``, ``self_names``, or ``all_decls_by_name``. If ``strict`` or
    ``assert_zero_unresolved`` is True and ``unresolved_refs`` is non-empty, raises
    ``ValueError``.
    """
    proofs_ast = 0
    worklist: list[str] = []
    self_names: set[str] = set()

    for item in proof_decls:
        if isinstance(item, Mapping):
            t_ast = item["type_ast"]
            v_ast = item.get("value_ast")
            nm = item.get("name")
            if isinstance(nm, str):
                self_names.add(nm)
        else:
            t_ast, v_ast = item
        proofs_ast += ast_size(t_ast) + (ast_size(v_ast) if v_ast is not None else 0)
        for cname in _collect_ast_consts(t_ast) | _collect_ast_consts(v_ast):
            worklist.append(cname)

    visited: set[str] = set()
    dep_closure_names: list[str] = []
    unresolved_refs: set[str] = set()
    dep_closure_ast = 0

    while worklist:
        cname = worklist.pop()
        if (
            cname in visited
            or cname in self_names
            or cname in shared_base_names
            or cname.startswith("MG.F1.")
        ):
            continue
        visited.add(cname)
        entry = all_decls_by_name.get(cname)
        if entry is None:
            unresolved_refs.add(cname)
            continue
        if isinstance(entry, Mapping):
            d_type = entry["type_ast"]
            d_val = entry.get("value_ast")
        else:
            d_type, d_val = entry
        dep_closure_names.append(cname)
        dep_closure_ast += ast_size(d_type) + (ast_size(d_val) if d_val is not None else 0)
        for ref in _collect_ast_consts(d_type) | _collect_ast_consts(d_val):
            if ref not in visited:
                worklist.append(ref)

    dep_closure_names.sort()
    sorted_unresolved = sorted(unresolved_refs)
    if (strict or assert_zero_unresolved) and sorted_unresolved:
        raise ValueError(
            f"Unresolved proof dependency references ({len(sorted_unresolved)}): {sorted_unresolved}"
        )
    return {
        "proofs_ast": proofs_ast,
        "dep_closure_ast": dep_closure_ast,
        "total_mdl_ast": proofs_ast + dep_closure_ast,
        "dep_closure_names": dep_closure_names,
        "num_deps": len(dep_closure_names),
        "unresolved_refs": sorted_unresolved,
        "num_unresolved": len(sorted_unresolved),
    }


def evaluate_concept_utility(
    client: KernelClient,
    db: KnowledgeDB,
    concept: InventedConcept,
    baseline_lemmas: list[ProvedEquation],
    heldout_eqs: list[HeldOutEquation],
    *,
    start_eval_thm_id: int = 1,
) -> dict[str, Any]:
    """Evaluate an invented concept on held-out complex equations and MDL compression.

    Compares 3 conditions on ``heldout_eqs`` (every proof checked by Lean F1, ``used_axioms == []``):
      A. Structural Induction Only (no lemmas)
      B. Concrete Lemmas (baseline proved lemmas + induction)
      C. Invented Concept ``phi`` + Factorization / Congruence Rewriting (induction-free!)
         (and also reports C+Fallback Induction).
    """
    schema = concept.schema
    op = concept.op
    ops_base = {op.name: op}
    ops_with_phi = {op.name: op, concept.phi.name: concept.phi}

    # Filter baseline lemmas to those on this schema & op
    op_baseline_lemmas = [
        lem for lem in baseline_lemmas if lem.schema_name == schema.name and op.name in str(lem.goal_ast)
    ]
    baseline_lemmas_overhead_ast = 0
    for lem in op_baseline_lemmas:
        decl_rec = db.get_declaration(lem.name)
        if decl_rec is not None:
            baseline_lemmas_overhead_ast += ast_size(decl_rec["type_ast"]) + ast_size(decl_rec["value_ast"])
        else:
            baseline_lemmas_overhead_ast += ast_size(lem.goal_ast)

    next_id = start_eval_thm_id
    cond_ind_only = 0
    cond_concrete_lemmas = 0
    cond_concept_only = 0
    cond_concept_plus_ind = 0

    # MDL accounting over held-out equations
    shared_vs_ind_count = 0
    ind_proof_ast_on_shared = 0
    concept_proof_ast_on_shared_ind = 0

    compressed_count = 0
    baseline_proof_ast_on_shared = 0
    concept_proof_ast_on_shared = 0

    baseline_total_ast = 0
    concept_total_ast_on_baseline_set = 0
    concept_total_ast_on_concept_set = 0

    # Proof declaration lists for exact transitive dependency-closure MDL (v4.1 §2.4)
    baseline_proof_decls: list[tuple[Term, Term]] = []
    concept_fallback_proof_decls: list[tuple[Term, Term]] = []
    ind_shared_proof_decls: list[tuple[Term, Term]] = []
    concept_shared_ind_proof_decls: list[tuple[Term, Term]] = []

    per_eq_details: list[dict[str, Any]] = []

    for eq in heldout_eqs:
        goal_sz = ast_size(eq.goal_ast)

        # A. Structural Induction Only
        pf_a, meth_a = prove_equation_by_induction(
            schema, ops_base, eq.num_vars, eq.lhs_sym, eq.rhs_sym, [], allow_induction=True
        )
        ok_a = False
        sz_a: int | None = None
        if pf_a is not None:
            res_a = client.check_decl(prove_decl(f"MG.Eval.Ind_{next_id:04d}", eq.goal_ast, pf_a), commit=False)
            if res_a.get("ok") and not res_a.get("used_axioms"):
                ok_a = True
                sz_a = ast_size(pf_a)
                cond_ind_only += 1

        # B. Concrete Lemmas + Induction
        pf_b, meth_b = prove_equation_by_induction(
            schema, ops_base, eq.num_vars, eq.lhs_sym, eq.rhs_sym, op_baseline_lemmas, allow_induction=True
        )
        ok_b = False
        sz_b: int | None = None
        if pf_b is not None:
            res_b = client.check_decl(prove_decl(f"MG.Eval.Lem_{next_id:04d}", eq.goal_ast, pf_b), commit=False)
            if res_b.get("ok") and not res_b.get("used_axioms"):
                ok_b = True
                sz_b = ast_size(pf_b)
                cond_concrete_lemmas += 1

        # C. Invented Concept (Induction-Free Rewriting)
        pf_c, meth_c = prove_by_concept_rewriting(concept, eq.num_vars, eq.lhs_sym, eq.rhs_sym)
        ok_c = False
        sz_c: int | None = None
        if pf_c is not None:
            thm_c_name = f"MG.ConceptEval.{concept.concept_id:02d}_{next_id:04d}"
            res_c = client.check_decl(prove_decl(thm_c_name, eq.goal_ast, pf_c), commit=True)
            if res_c.get("ok") and not res_c.get("used_axioms"):
                db.record_declaration(
                    "theorem", thm_c_name, eq.goal_ast, value_ast=pf_c, used_axioms=[], origin="abstraction"
                )
                ok_c = True
                sz_c = ast_size(pf_c)
                cond_concept_only += 1
                next_id += 1

        # C+. Concept + Fallback Induction (using concept laws as lemmas)
        ok_c_plus = ok_c
        if not ok_c_plus:
            pf_cp, _ = prove_equation_by_induction(
                schema,
                ops_with_phi,
                eq.num_vars,
                eq.lhs_sym,
                eq.rhs_sym,
                list(concept.proved_equations) + op_baseline_lemmas,
                allow_induction=True,
            )
            if pf_cp is not None:
                res_cp = client.check_decl(
                    prove_decl(f"MG.Eval.CPlus_{next_id:04d}", eq.goal_ast, pf_cp), commit=False
                )
                if res_cp.get("ok") and not res_cp.get("used_axioms"):
                    ok_c_plus = True
        if ok_c_plus:
            cond_concept_plus_ind += 1

        # MDL accounting
        if ok_a and sz_a is not None and pf_a is not None and ok_c and sz_c is not None and pf_c is not None:
            shared_vs_ind_count += 1
            ind_proof_ast_on_shared += sz_a
            concept_proof_ast_on_shared_ind += sz_c
            ind_shared_proof_decls.append((eq.goal_ast, pf_a))
            concept_shared_ind_proof_decls.append((eq.goal_ast, pf_c))

        if ok_b and sz_b is not None and pf_b is not None:
            baseline_total_ast += goal_sz + sz_b
            baseline_proof_decls.append((eq.goal_ast, pf_b))
            if ok_c and sz_c is not None and pf_c is not None:
                compressed_count += 1
                baseline_proof_ast_on_shared += sz_b
                concept_proof_ast_on_shared += sz_c
                concept_total_ast_on_baseline_set += goal_sz + min(sz_b, sz_c)
                chosen_pf = pf_c if sz_c <= sz_b else pf_b
                concept_fallback_proof_decls.append((eq.goal_ast, chosen_pf))
            else:
                concept_total_ast_on_baseline_set += goal_sz + sz_b
                concept_fallback_proof_decls.append((eq.goal_ast, pf_b))

        if ok_c and sz_c is not None:
            concept_total_ast_on_concept_set += goal_sz + sz_c

        per_eq_details.append(
            {
                "num_vars": eq.num_vars,
                "total_size": eq.total_size,
                "lhs": str(eq.lhs_sym),
                "rhs": str(eq.rhs_sym),
                "ind_only_ok": ok_a,
                "ind_only_proof_ast": sz_a,
                "concrete_lemmas_ok": ok_b,
                "concrete_lemmas_proof_ast": sz_b,
                "concept_only_ok": ok_c,
                "concept_only_proof_ast": sz_c,
                "concept_plus_ind_ok": ok_c_plus,
            }
        )

    # Exact Transitive Dependency-Closure MDL (v4.1 Fix 1 — §2.4)
    all_decls_lookup = build_decl_lookup(db)
    shared_base = build_shared_base_names(schema, op, db)
    baseline_dep_mdl = compute_transitive_dep_closure_mdl(
        baseline_proof_decls, all_decls_lookup, shared_base
    )
    concept_fallback_dep_mdl = compute_transitive_dep_closure_mdl(
        concept_fallback_proof_decls, all_decls_lookup, shared_base
    )
    ind_shared_dep_mdl = compute_transitive_dep_closure_mdl(
        ind_shared_proof_decls, all_decls_lookup, shared_base
    )
    concept_shared_ind_dep_mdl = compute_transitive_dep_closure_mdl(
        concept_shared_ind_proof_decls, all_decls_lookup, shared_base
    )

    # Sanity invariant: if ConceptOnly proves 0 equations, Concept+Fallback CANNOT beat baseline MDL
    if cond_concept_only == 0:
        assert concept_fallback_dep_mdl["total_mdl_ast"] >= baseline_dep_mdl["total_mdl_ast"], (
            f"MDL sanity invariant violated: concept_fallback={concept_fallback_dep_mdl['total_mdl_ast']} "
            f"< baseline={baseline_dep_mdl['total_mdl_ast']} when cond_concept_only == 0"
        )

    n_eqs = len(heldout_eqs)
    gross_savings_vs_ind_only = ind_proof_ast_on_shared - concept_proof_ast_on_shared_ind
    gross_proof_savings = baseline_proof_ast_on_shared - concept_proof_ast_on_shared
    baseline_lib_with_lemmas_ast = baseline_dep_mdl["total_mdl_ast"]
    concept_lib_total_on_baseline = concept_fallback_dep_mdl["total_mdl_ast"]
    net_mdl_delta = baseline_lib_with_lemmas_ast - concept_lib_total_on_baseline
    net_mdl_delta_vs_ind_shared = (
        ind_shared_dep_mdl["total_mdl_ast"] - concept_shared_ind_dep_mdl["total_mdl_ast"]
    )
    net_mdl_delta_no_base_overhead = baseline_total_ast - (
        concept.overhead_ast_size + concept_total_ast_on_baseline_set
    )
    mdl_ratio = (
        round(concept_lib_total_on_baseline / baseline_lib_with_lemmas_ast, 4)
        if baseline_lib_with_lemmas_ast > 0
        else None
    )

    return {
        "concept_id": concept.concept_id,
        "schema": schema.name,
        "arity_sig": list(schema.arity_sig),
        "op_name": op.name,
        "op_branches": [str(b) for b in op.branch_templates],
        "side": concept.side,
        "partition_classes": concept.partition.num_classes,
        "partition_samples": concept.partition.sample_size,
        "partition_ratio": round(concept.partition.compression_ratio, 4),
        "phi_name": concept.phi.name,
        "phi_branches": [str(b) for b in concept.phi.branch_templates],
        "ker_name": concept.ker_name,
        "proved_laws": {
            k: {
                "name": v.name,
                "method": v.method,
                "decl_ast_size": v.decl_ast_size,
            }
            for k, v in concept.laws.items()
        },
        "concept_overhead_ast": concept.overhead_ast_size,
        "baseline_lemmas_overhead_ast": baseline_lemmas_overhead_ast,
        "heldout_total": n_eqs,
        "solve_ind_only": cond_ind_only,
        "solve_concrete_lemmas": cond_concrete_lemmas,
        "solve_concept_only": cond_concept_only,
        "solve_concept_plus_ind": cond_concept_plus_ind,
        "solve_rate_ind_only": round(cond_ind_only / n_eqs, 4) if n_eqs else 0.0,
        "solve_rate_concrete_lemmas": round(cond_concrete_lemmas / n_eqs, 4) if n_eqs else 0.0,
        "solve_rate_concept_only": round(cond_concept_only / n_eqs, 4) if n_eqs else 0.0,
        "solve_rate_concept_plus_ind": round(cond_concept_plus_ind / n_eqs, 4) if n_eqs else 0.0,
        "shared_vs_ind_equations": shared_vs_ind_count,
        "gross_proof_ast_ind_shared": ind_proof_ast_on_shared,
        "gross_proof_ast_concept_shared_ind": concept_proof_ast_on_shared_ind,
        "gross_savings_vs_ind_only_ast": gross_savings_vs_ind_only,
        "shared_compressed_equations": compressed_count,
        "gross_proof_ast_baseline_shared": baseline_proof_ast_on_shared,
        "gross_proof_ast_concept_shared": concept_proof_ast_on_shared,
        "gross_proof_savings_ast": gross_proof_savings,
        "baseline_total_ast": baseline_total_ast,
        "baseline_lib_with_lemmas_ast": baseline_lib_with_lemmas_ast,
        "concept_library_total_ast": concept_lib_total_on_baseline,
        "net_mdl_delta_ast": net_mdl_delta,
        "net_mdl_delta_no_base_overhead_ast": net_mdl_delta_no_base_overhead,
        "mdl_ratio": mdl_ratio,
        "dep_closure_baseline": baseline_dep_mdl,
        "dep_closure_concept_fallback": concept_fallback_dep_mdl,
        "dep_closure_ind_shared": ind_shared_dep_mdl,
        "dep_closure_concept_shared_ind": concept_shared_ind_dep_mdl,
        "net_mdl_delta_vs_ind_shared_ast": net_mdl_delta_vs_ind_shared,
        "next_eval_thm_id": next_id,
        "equations": per_eq_details,
    }
