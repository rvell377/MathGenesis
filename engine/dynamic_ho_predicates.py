"""Dynamic-Signature Dependent Telescope Anti-Unification and Generic Polymorphic
Composition Synthesis on Foundation-1 (MathGenesis v4.2).

Unlike `engine/higher_order_predicates.py` (which assumed a fixed 5-argument
binary-homomorphism binder shape via `const_to_role`), this module is completely
signature-agnostic:

  1. Given a heterogeneous pool of concrete Lean-proved theorems spanning
     arbitrary mathematical shapes (unary-op homomorphisms, binary-op
     homomorphisms, single-type endomorphisms, relation-preserving monotone
     maps, multi-op structure homomorphisms, etc.), it runs genuine Plotkin
     anti-unification over BOTH theorem bodies and recursively over the Lean
     types of all generalized symbols from `KnowledgeDB`.
  2. It automatically computes a dependency-ordered Lean dependent telescope
     `(Alpha_0 : Type) ... (v_k : ...)`, deduplicates discovered predicates up
     to alpha-equivalence, and emits zero-axiom `F1` `MG.DynPred.P_*`
     declarations.
  3. It automatically analyzes any discovered 2-carrier or 1-carrier predicate
     telescope, synthesizes and verifies its generic polymorphic composition
     theorem in zero-axiom `F1` Lean 4 (supporting equational clauses of any
     arity via bounded equational BFS, relation-preserving implications, and
     conjunctions of clauses), and instantiates composed theorems in 1 step.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from engine.ast_types import (
    PROP,
    TYPE0,
    Term,
    app,
    apps,
    arrow,
    bvar,
    canonical_json,
    const,
    define_decl,
    forall_,
    lam,
    prove_decl,
    shift_bvars,
)
from engine.higher_order_predicates import (
    ProvedCrossEquation,
    _homomorphism_orientation,
)
from engine.infinite_inductive import (
    CrossTypeMap,
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    SymTerm,
    _eval_cross_map,
    _prove_branch_eq_custom,
    _reduce_hom_expr,
    _sym_reduce,
    enumerate_closed_samples,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import (
    EXISTS_INTRO_NAME,
    EXISTS_NAME,
    EXISTS_REC_NAME,
    RelationSynthesizer,
    ensure_f1_eq_helpers,
)
from engine.search import (
    CONGR_ARG2_NAME,
    CONGR_ARG_NAME,
    EQ_NAME,
    EQ_REFL_NAME,
    EQ_SYMM_NAME,
    EQ_TRANS_NAME,
)

AND_NAME = "MG.F1.And"
AND_INTRO_NAME = "MG.F1.And.intro"
AND_REC_NAME = "MG.F1.And.rec"

LOGICAL_CONSTS: frozenset[str] = frozenset(
    {
        EQ_NAME,
        AND_NAME,
        "MG.F1.Or",
        "MG.F1.Not",
        "MG.F1.True",
        "MG.F1.False",
        EXISTS_NAME,
    }
)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ConcreteTheorem:
    """A concrete Lean-proved theorem fed into the dynamic anti-unifier."""

    name: str
    type_ast: Term
    category: str = ""


@dataclass(frozen=True)
class TelescopeBinder:
    """One binder in an automatically inferred Lean dependent telescope."""

    name: str
    type_ast: Term
    meta_id: str
    plotkin_varied: bool
    dep_depth: int
    is_carrier: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "meta_id": self.meta_id,
            "plotkin_varied": self.plotkin_varied,
            "dep_depth": self.dep_depth,
            "is_carrier": self.is_carrier,
        }


@dataclass(frozen=True)
class DynamicPredicate:
    """A polymorphic higher-order predicate `MG.DynPred.P_*` with an
    autonomously inferred dependent telescope."""

    name: str
    binders: tuple[TelescopeBinder, ...]
    type_ast: Term
    value_ast: Term
    body_ast: Term
    instances: tuple[ConcreteTheorem, ...]
    instance_arg_tuples: tuple[tuple[str, ...], ...]
    distinct_instances: int
    alpha_key: str
    signature_summary: str

    @property
    def arity(self) -> int:
        return len(self.binders)

    @property
    def num_carriers(self) -> int:
        return sum(1 for b in self.binders if b.is_carrier)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "arity": self.arity,
            "num_carriers": self.num_carriers,
            "signature_summary": self.signature_summary,
            "binders": [b.to_dict() for b in self.binders],
            "num_instances": len(self.instances),
            "distinct_instances": self.distinct_instances,
            "instance_theorems": [t.name for t in self.instances],
            "instance_categories": sorted({t.category for t in self.instances if t.category}),
        }


# ---------------------------------------------------------------------------
# AST & Alpha-Equivalence Utilities
# ---------------------------------------------------------------------------


def strip_binder_names(term: Term) -> Term:
    """Strip binder name/info metadata so alpha-equivalent de Bruijn ASTs compare equal."""
    tag = term["tag"]
    if tag in ("sort", "bvar", "const", "meta"):
        return dict(term)
    if tag == "app":
        return {
            "tag": "app",
            "fn": strip_binder_names(term["fn"]),
            "arg": strip_binder_names(term["arg"]),
        }
    if tag in ("lam", "forall"):
        return {
            "tag": tag,
            "binderType": strip_binder_names(term["binderType"]),
            "body": strip_binder_names(term["body"]),
        }
    if tag == "let":
        return {
            "tag": "let",
            "type": strip_binder_names(term["type"]),
            "val": strip_binder_names(term["val"]),
            "body": strip_binder_names(term["body"]),
        }
    return dict(term)


def alpha_canonical_key(term: Term) -> str:
    """Canonical JSON key invariant under alpha-renaming of bound variables."""
    return canonical_json(strip_binder_names(term))


def build_symbol_type_table(db: KnowledgeDB) -> dict[str, Term]:
    """Build a symbol -> Lean Type AST map directly from `KnowledgeDB`."""
    table: dict[str, Term] = {}
    for decl in db.list_declarations():
        name = decl["name"]
        ty = decl.get("type_ast")
        if ty is not None:
            table[name] = ty
        elif decl.get("kind") == "inductive":
            table[name] = TYPE0
    return table


def _collect_metas(term: Term) -> set[str]:
    out: set[str] = set()

    def _walk(node: Term) -> None:
        tag = node["tag"]
        if tag == "meta":
            out.add(node["name"])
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
    return out


def _subst_bvars(term: Term, mapping: Mapping[int, Term], depth: int = 0) -> Term:
    """Simultaneously substitute free de Bruijn variables `idx >= depth` according to `mapping`."""
    tag = term["tag"]
    if tag == "bvar":
        idx = term["idx"]
        if idx >= depth:
            rel = idx - depth
            if rel in mapping:
                return shift_bvars(mapping[rel], depth)
        return dict(term)
    if tag in ("sort", "const", "meta"):
        return dict(term)
    if tag == "app":
        return {
            "tag": "app",
            "fn": _subst_bvars(term["fn"], mapping, depth),
            "arg": _subst_bvars(term["arg"], mapping, depth),
        }
    if tag in ("lam", "forall"):
        out = dict(term)
        out["binderType"] = _subst_bvars(term["binderType"], mapping, depth)
        out["body"] = _subst_bvars(term["body"], mapping, depth + 1)
        return out
    if tag == "let":
        out = dict(term)
        out["type"] = _subst_bvars(term["type"], mapping, depth)
        out["val"] = _subst_bvars(term["val"], mapping, depth)
        out["body"] = _subst_bvars(term["body"], mapping, depth + 1)
        return out
    return dict(term)


def _format_type_ast(term: Term, env_names: list[str]) -> str:
    """Pretty-print a Lean type AST given outer-to-inner binder names."""
    tag = term["tag"]
    if tag == "sort":
        lvl = term.get("level", 0)
        return "Prop" if lvl == 0 else ("Type" if lvl == 1 else f"Sort {lvl}")
    if tag == "bvar":
        idx = term["idx"]
        pos = len(env_names) - 1 - idx
        return env_names[pos] if 0 <= pos < len(env_names) else f"#{idx}"
    if tag == "const":
        return term["name"]
    if tag == "app":
        return f"({_format_type_ast(term['fn'], env_names)} {_format_type_ast(term['arg'], env_names)})"
    if tag == "forall":
        dom = _format_type_ast(term["binderType"], env_names)
        cod = _format_type_ast(term["body"], env_names + ["_"])
        if term["binderType"]["tag"] == "forall":
            dom = f"({dom})"
        return f"{dom} -> {cod}"
    return canonical_json(term)


def format_telescope_signature(binders: Sequence[TelescopeBinder]) -> str:
    """Format a dependent telescope as `(T0 : Type) (v0 : T0 -> T0) ...`."""
    parts: list[str] = []
    env_names: list[str] = []
    for b in binders:
        ty_str = _format_type_ast(b.type_ast, env_names)
        parts.append(f"({b.name} : {ty_str})")
        env_names.append(b.name)
    return " ".join(parts)


# ---------------------------------------------------------------------------
# 1. Signature-Agnostic Structural Skeleton Clustering
# ---------------------------------------------------------------------------


def theorem_skeleton_key(type_ast: Term, symbol_types: Mapping[str, Term]) -> str:
    """Compute a signature-agnostic canonical structural skeleton key for a
    concrete theorem AST AND the recursive type graph of all non-logical
    constants appearing in it.

    Zero hardcoded role names or arity assumptions are used.
    """
    const_to_sym: dict[str, str] = {}
    ordered_consts: list[str] = []

    def _walk(node: Term) -> Term:
        tag = node["tag"]
        if tag == "const":
            cname = node["name"]
            if cname in LOGICAL_CONSTS:
                return {"tag": "const", "name": cname, "levels": list(node.get("levels", []))}
            sym = const_to_sym.get(cname)
            if sym is None:
                sym = f"__S{len(const_to_sym)}__"
                const_to_sym[cname] = sym
                ordered_consts.append(cname)
            return {"tag": "const", "name": sym, "levels": list(node.get("levels", []))}
        if tag == "app":
            return {"tag": "app", "fn": _walk(node["fn"]), "arg": _walk(node["arg"])}
        if tag in ("lam", "forall"):
            return {
                "tag": tag,
                "binderType": _walk(node["binderType"]),
                "body": _walk(node["body"]),
            }
        if tag == "let":
            return {
                "tag": "let",
                "type": _walk(node["type"]),
                "val": _walk(node["val"]),
                "body": _walk(node["body"]),
            }
        return dict(node)

    body_skel = _walk(type_ast)

    # Fixed-point walk of the types of all discovered constants so hidden
    # carrier types (e.g. `B` in `R x y -> S (h x) (h y)`) are included!
    type_skels: list[tuple[str, Term]] = []
    idx = 0
    while idx < len(ordered_consts):
        cname = ordered_consts[idx]
        idx += 1
        sym = const_to_sym[cname]
        cty = symbol_types.get(cname)
        if cty is None:
            type_skels.append((sym, {"tag": "const", "name": "__UNKNOWN_TYPE__", "levels": []}))
        else:
            type_skels.append((sym, _walk(cty)))

    return canonical_json({"body": body_skel, "types": type_skels})


# ---------------------------------------------------------------------------
# 2. Dynamic Dependent Telescope Plotkin Anti-Unifier
# ---------------------------------------------------------------------------


def anti_unify_with_dependent_telescope(
    theorems: Sequence[ConcreteTheorem],
    symbol_types: Mapping[str, Term],
    *,
    lift_constant_symbols: bool = True,
) -> dict[str, Any] | None:
    """Run genuine Plotkin anti-unification over concrete theorem ASTs AND
    recursively over the Lean types of all generalized constants, inferring a
    dependency-ordered Lean dependent telescope with ZERO hardcoded roles.

    Returns a dictionary containing:
      - `binders`: tuple[TelescopeBinder, ...]
      - `type_ast`: Term (Lean type `∀ (b_0 : T_0) ... (b_{k-1} : T_{k-1}), Prop`)
      - `value_ast`: Term (Lean value `fun (b_0 : T_0) ... (b_{k-1} : T_{k-1}) => body`)
      - `body_ast`: Term (compiled predicate body under the `k` telescope binders)
      - `instance_arg_tuples`: tuple[tuple[str, ...], ...]
      - `signature_summary`: str
    or `None` if the cluster cannot be cleanly anti-unified into a well-typed
    constant-parameterized telescope.
    """
    if len(theorems) < 2:
        return None

    m = len(theorems)
    tuple_to_meta: dict[tuple[str, ...], str] = {}
    meta_instances: dict[str, tuple[Term, ...]] = {}
    meta_varied: dict[str, bool] = {}
    meta_order: list[str] = []

    def _register_meta(ts: list[Term], varied: bool) -> Term:
        keys = tuple(canonical_json(t) for t in ts)
        mname = tuple_to_meta.get(keys)
        if mname is None:
            mname = f"?v{len(tuple_to_meta)}"
            tuple_to_meta[keys] = mname
            meta_instances[mname] = tuple(dict(t) for t in ts)
            meta_varied[mname] = varied
            meta_order.append(mname)
        return {"tag": "meta", "name": mname}

    def _au_expr(ts: list[Term]) -> Term:
        keys = tuple(canonical_json(t) for t in ts)
        if len(set(keys)) == 1:
            t0 = ts[0]
            tag = t0["tag"]
            if tag == "const":
                if t0["name"] not in LOGICAL_CONSTS and lift_constant_symbols:
                    return _register_meta(ts, varied=False)
                return dict(t0)
            if tag in ("sort", "bvar"):
                return dict(t0)
            if tag == "app":
                return {
                    "tag": "app",
                    "fn": _au_expr([t["fn"] for t in ts]),
                    "arg": _au_expr([t["arg"] for t in ts]),
                }
            if tag in ("lam", "forall"):
                out = dict(t0)
                out["binderType"] = _au_expr([t["binderType"] for t in ts])
                out["body"] = _au_expr([t["body"] for t in ts])
                return out
            if tag == "let":
                out = dict(t0)
                out["type"] = _au_expr([t["type"] for t in ts])
                out["val"] = _au_expr([t["val"] for t in ts])
                out["body"] = _au_expr([t["body"] for t in ts])
                return out
            return dict(t0)

        tags = {t["tag"] for t in ts}
        if len(tags) == 1:
            tag = next(iter(tags))
            if tag == "app":
                return {
                    "tag": "app",
                    "fn": _au_expr([t["fn"] for t in ts]),
                    "arg": _au_expr([t["arg"] for t in ts]),
                }
            if tag in ("lam", "forall"):
                out = dict(ts[0])
                out["binderType"] = _au_expr([t["binderType"] for t in ts])
                out["body"] = _au_expr([t["body"] for t in ts])
                return out
            if tag == "let":
                out = dict(ts[0])
                out["type"] = _au_expr([t["type"] for t in ts])
                out["val"] = _au_expr([t["val"] for t in ts])
                out["body"] = _au_expr([t["body"] for t in ts])
                return out

        return _register_meta(ts, varied=True)

    # Step 1: Anti-unify theorem bodies
    body_au = _au_expr([t.type_ast for t in theorems])
    if not meta_order:
        return None

    # Step 2: Fixed-point recursive type-level anti-unification
    meta_type_au: dict[str, Term] = {}
    work_idx = 0
    while work_idx < len(meta_order):
        mname = meta_order[work_idx]
        work_idx += 1
        insts = meta_instances[mname]
        # Every generalized slot must be a closed constant with a known type
        if not all(t.get("tag") == "const" and t["name"] in symbol_types for t in insts):
            return None
        concrete_tys = [symbol_types[t["name"]] for t in insts]
        meta_type_au[mname] = _au_expr(concrete_tys)

    # Step 3: Dependency graph & topological sort
    deps: dict[str, set[str]] = {
        mname: _collect_metas(meta_type_au[mname]) for mname in meta_order
    }
    first_seen_rank = {mname: i for i, mname in enumerate(meta_order)}

    # Compute dependency depth (detecting cycles)
    dep_depth: dict[str, int] = {}

    def _compute_depth(u: str, visiting: set[str]) -> int:
        if u in dep_depth:
            return dep_depth[u]
        if u in visiting:
            raise ValueError("Cyclic dependency in inferred telescope")
        visiting.add(u)
        d = 0 if not deps[u] else 1 + max(_compute_depth(v, visiting) for v in deps[u])
        visiting.remove(u)
        dep_depth[u] = d
        return d

    try:
        for mname in meta_order:
            _compute_depth(mname, set())
    except ValueError:
        return None

    # Topological sort with canonical tie-breaking:
    #   (dep_depth, num_distinct_deps_in_type, first_seen_rank)
    # This places Type carriers first, single-carrier ops/relations next, and
    # multi-carrier maps (e.g. A -> B) last — with ZERO hardcoded role names.
    ordered_metas: list[str] = []
    remaining = set(meta_order)
    while remaining:
        ready = [u for u in remaining if deps[u].issubset(ordered_metas)]
        if not ready:
            return None
        ready.sort(key=lambda u: (dep_depth[u], len(deps[u]), first_seen_rank[u]))
        chosen = ready[0]
        ordered_metas.append(chosen)
        remaining.remove(chosen)

    # Step 4: Compile telescope binder types and predicate body into de Bruijn ASTs
    def _compile_with_scope(node: Term, scope_metas: list[str], inner_depth: int = 0) -> Term:
        tag = node["tag"]
        if tag == "meta":
            pos = scope_metas.index(node["name"])
            return bvar((len(scope_metas) - 1 - pos) + inner_depth)
        if tag in ("sort", "bvar", "const"):
            return dict(node)
        if tag == "app":
            return {
                "tag": "app",
                "fn": _compile_with_scope(node["fn"], scope_metas, inner_depth),
                "arg": _compile_with_scope(node["arg"], scope_metas, inner_depth),
            }
        if tag in ("lam", "forall"):
            out = dict(node)
            out["binderType"] = _compile_with_scope(node["binderType"], scope_metas, inner_depth)
            out["body"] = _compile_with_scope(node["body"], scope_metas, inner_depth + 1)
            return out
        if tag == "let":
            out = dict(node)
            out["type"] = _compile_with_scope(node["type"], scope_metas, inner_depth)
            out["val"] = _compile_with_scope(node["val"], scope_metas, inner_depth)
            out["body"] = _compile_with_scope(node["body"], scope_metas, inner_depth + 1)
            return out
        return dict(node)

    binders: list[TelescopeBinder] = []
    carrier_count = 0
    val_count = 0
    for i, mname in enumerate(ordered_metas):
        compiled_ty = _compile_with_scope(meta_type_au[mname], ordered_metas[:i], 0)
        is_carrier = compiled_ty == TYPE0
        if is_carrier:
            bname = f"T{carrier_count}"
            carrier_count += 1
        else:
            bname = f"v{val_count}"
            val_count += 1
        binders.append(
            TelescopeBinder(
                name=bname,
                type_ast=compiled_ty,
                meta_id=mname,
                plotkin_varied=meta_varied[mname],
                dep_depth=dep_depth[mname],
                is_carrier=is_carrier,
            )
        )

    compiled_body = _compile_with_scope(body_au, ordered_metas, 0)

    pred_ty: Term = PROP
    pred_val: Term = compiled_body
    for b in reversed(binders):
        pred_ty = forall_(b.type_ast, pred_ty, name=b.name)
        pred_val = lam(b.type_ast, pred_val, name=b.name)

    # Extract concrete constant-name argument tuples for every instance theorem
    instance_arg_tuples: list[tuple[str, ...]] = []
    for inst_idx in range(m):
        args = tuple(meta_instances[mname][inst_idx]["name"] for mname in ordered_metas)
        instance_arg_tuples.append(args)

    return {
        "binders": tuple(binders),
        "type_ast": pred_ty,
        "value_ast": pred_val,
        "body_ast": compiled_body,
        "instance_arg_tuples": tuple(instance_arg_tuples),
        "signature_summary": format_telescope_signature(binders),
    }


def discover_dynamic_predicates(
    client: KernelClient,
    db: KnowledgeDB,
    theorems: Sequence[ConcreteTheorem],
    *,
    symbol_types: Mapping[str, Term] | None = None,
    min_instances: int = 2,
    start_pred_id: int = 1,
) -> list[DynamicPredicate]:
    """Discover, alpha-deduplicate, and Lean-verify dynamic-signature higher-order
    predicates `MG.DynPred.P_*` from a heterogeneous pool of concrete theorems.
    """
    ensure_f1_eq_helpers(client, db)
    sym_types = dict(symbol_types) if symbol_types is not None else build_symbol_type_table(db)

    # Cluster by signature-agnostic structural skeleton (body + recursive symbol types)
    clusters: dict[str, list[ConcreteTheorem]] = {}
    for thm in theorems:
        key = theorem_skeleton_key(thm.type_ast, sym_types)
        clusters.setdefault(key, []).append(thm)

    sorted_clusters = sorted(
        clusters.values(),
        key=lambda grp: (-len(grp), grp[0].name),
    )

    discovered: list[DynamicPredicate] = []
    seen_alpha_keys: set[str] = set()
    pred_id = start_pred_id

    for cluster in sorted_clusters:
        if len(cluster) < min_instances:
            continue
        au_res = anti_unify_with_dependent_telescope(cluster, sym_types)
        if au_res is None:
            continue

        distinct_arg_tuples = set(au_res["instance_arg_tuples"])
        if len(distinct_arg_tuples) < min_instances:
            continue

        alpha_key = canonical_json(
            {
                "type": alpha_canonical_key(au_res["type_ast"]),
                "value": alpha_canonical_key(au_res["value_ast"]),
            }
        )
        if alpha_key in seen_alpha_keys:
            continue
        seen_alpha_keys.add(alpha_key)

        while db.get_declaration(f"MG.DynPred.P_{pred_id:04d}") is not None:
            pred_id += 1
        pred_name = f"MG.DynPred.P_{pred_id:04d}"

        res = client.check_decl(
            define_decl(pred_name, au_res["type_ast"], au_res["value_ast"]),
            commit=True,
        )
        if not res.get("ok") or res.get("used_axioms"):
            continue

        db.record_declaration(
            "def",
            pred_name,
            au_res["type_ast"],
            value_ast=au_res["value_ast"],
            used_axioms=[],
            origin="abstraction",
        )

        discovered.append(
            DynamicPredicate(
                name=pred_name,
                binders=au_res["binders"],
                type_ast=au_res["type_ast"],
                value_ast=au_res["value_ast"],
                body_ast=au_res["body_ast"],
                instances=tuple(cluster),
                instance_arg_tuples=au_res["instance_arg_tuples"],
                distinct_instances=len(distinct_arg_tuples),
                alpha_key=alpha_key,
                signature_summary=au_res["signature_summary"],
            )
        )
        pred_id += 1

    return discovered


# ---------------------------------------------------------------------------
# 3. Generic Polymorphic Composition Theorem Synthesis (2-Carrier & 1-Carrier)
# ---------------------------------------------------------------------------


def _free_bvars_at_root(term: Term, depth: int = 0) -> set[int]:
    """Return free de Bruijn indices referenced in `term` (adjusted to root depth 0)."""
    out: set[int] = set()

    def _walk(node: Term, d: int) -> None:
        tag = node["tag"]
        if tag == "bvar":
            if node["idx"] >= d:
                out.add(node["idx"] - d)
        elif tag == "app":
            _walk(node["fn"], d)
            _walk(node["arg"], d)
        elif tag in ("lam", "forall"):
            _walk(node["binderType"], d)
            _walk(node["body"], d + 1)
        elif tag == "let":
            _walk(node["type"], d)
            _walk(node["val"], d)
            _walk(node["body"], d + 1)

    _walk(term, depth)
    return out


def _is_arrow_between(ty: Term, src_bvar: int, dst_bvar: int) -> bool:
    """Check if `ty` is `bvar(src_bvar) -> bvar(dst_bvar)`."""
    if ty.get("tag") != "forall":
        return False
    dom = ty["binderType"]
    cod = ty["body"]
    return (
        dom.get("tag") == "bvar"
        and dom["idx"] == src_bvar
        and cod.get("tag") == "bvar"
        and cod["idx"] == dst_bvar + 1
    )


def _type_template_over_carrier(ty: Term, carrier_bvar: int) -> Term:
    """Replace references to `carrier_bvar` (at root depth 0) with a canonical placeholder."""
    return _subst_bvars(ty, {carrier_bvar: {"tag": "const", "name": "__CARRIER__", "levels": []}})


def _split_and_clauses(body: Term) -> list[Term]:
    """Split top-level `MG.F1.And a b` conjunctions into a list of conjunct ASTs."""
    if (
        body.get("tag") == "app"
        and body["fn"].get("tag") == "app"
        and body["fn"]["fn"].get("tag") == "const"
        and body["fn"]["fn"]["name"] == AND_NAME
    ):
        return _split_and_clauses(body["fn"]["arg"]) + _split_and_clauses(body["arg"])
    return [body]


def analyze_composable_telescope(pred: DynamicPredicate) -> dict[str, Any] | None:
    """Inspect a `DynamicPredicate`'s inferred telescope (with ZERO hardcoded
    role tables) to determine whether it supports polymorphic composition:

      - `mode == "two_carrier"`: 2 carriers `(A, B)`, 1 map `h : A -> B`, and
        matched pairs of structure binders `(sA_i, sB_i)` over `A` and `B`.
      - `mode == "single_carrier"`: 1 carrier `A`, structure binders `s_i` over
        `A`, and a map binder `h : A -> A` (endomorphism self-composition).
    """
    binders = pred.binders
    k = len(binders)
    carrier_positions = [i for i, b in enumerate(binders) if b.is_carrier]

    if len(carrier_positions) == 2:
        c0, c1 = carrier_positions[0], carrier_positions[1]
        # Find map binder `h : T0 -> T1`
        map_pos: int | None = None
        for i, b in enumerate(binders):
            if i in (c0, c1):
                continue
            c0_bv = (i - 1) - c0
            c1_bv = (i - 1) - c1
            if _is_arrow_between(b.type_ast, c0_bv, c1_bv):
                if map_pos is not None:
                    return None  # ambiguous multiple cross-maps
                map_pos = i
        if map_pos is None:
            return None

        src_binders: list[tuple[int, str]] = []
        dst_binders: list[tuple[int, str]] = []
        for i, b in enumerate(binders):
            if i in (c0, c1, map_pos):
                continue
            free = _free_bvars_at_root(b.type_ast)
            c0_bv = (i - 1) - c0
            c1_bv = (i - 1) - c1
            if free == {c0_bv}:
                tmpl = alpha_canonical_key(_type_template_over_carrier(b.type_ast, c0_bv))
                src_binders.append((i, tmpl))
            elif free == {c1_bv}:
                tmpl = alpha_canonical_key(_type_template_over_carrier(b.type_ast, c1_bv))
                dst_binders.append((i, tmpl))
            else:
                return None

        if len(src_binders) != len(dst_binders):
            return None

        # Pair each src_binder with a matching dst_binder of the same type template,
        # preferring pairs that co-occur in the same top-level conjunct of `pred.body_ast`.
        clauses = _split_and_clauses(pred.body_ast)
        clause_bvars = [_free_bvars_at_root(cl) for cl in clauses]

        unmatched_dst = list(dst_binders)
        paired: list[tuple[int, int]] = []
        for s_pos, s_tmpl in src_binders:
            s_body_bv = k - 1 - s_pos
            chosen_idx: int | None = None
            # Prefer a dst binder with matching type template that co-occurs in a clause
            for idx_d, (d_pos, d_tmpl) in enumerate(unmatched_dst):
                if d_tmpl != s_tmpl:
                    continue
                d_body_bv = k - 1 - d_pos
                if any(s_body_bv in cbv and d_body_bv in cbv for cbv in clause_bvars):
                    chosen_idx = idx_d
                    break
            if chosen_idx is None:
                for idx_d, (_, d_tmpl) in enumerate(unmatched_dst):
                    if d_tmpl == s_tmpl:
                        chosen_idx = idx_d
                        break
            if chosen_idx is None:
                return None
            d_pos, _ = unmatched_dst.pop(chosen_idx)
            paired.append((s_pos, d_pos))

        return {
            "mode": "two_carrier",
            "c0": c0,
            "c1": c1,
            "map_pos": map_pos,
            "struct_pairs": tuple(paired),
        }

    if len(carrier_positions) == 1:
        c0 = carrier_positions[0]
        endo_candidates: list[int] = []
        for i, b in enumerate(binders):
            if i == c0:
                continue
            c0_bv = (i - 1) - c0
            if _is_arrow_between(b.type_ast, c0_bv, c0_bv):
                endo_candidates.append(i)
        if not endo_candidates:
            return None
        # Prefer the last `A -> A` binder as the map (or try all candidates during proof search)
        map_pos = endo_candidates[-1]
        struct_positions = tuple(i for i in range(k) if i not in (c0, map_pos))
        return {
            "mode": "single_carrier",
            "c0": c0,
            "map_pos": map_pos,
            "endo_candidates": tuple(endo_candidates),
            "struct_positions": struct_positions,
        }

    return None


# --- Generic arity-agnostic equational BFS prover ---

SymEqTerm = tuple[Any, ...]


def _parse_eq_expr(
    node: Term,
    *,
    num_vars: int,
    op_bvars: Mapping[int, tuple[str, int]],
) -> SymEqTerm | None:
    """Parse a Lean Core Term AST into a generic symbolic expression over
    bound variables `x_0..x_{num_vars-1}` and unary/binary operators in `op_bvars`."""
    tag = node.get("tag")
    if tag == "bvar":
        idx = node["idx"]
        if 0 <= idx < num_vars:
            return ("var", idx)
        return None
    if tag == "app":
        fn = node["fn"]
        arg = node["arg"]
        if fn.get("tag") == "bvar" and fn["idx"] in op_bvars:
            op_name, arity = op_bvars[fn["idx"]]
            if arity == 1:
                a0 = _parse_eq_expr(arg, num_vars=num_vars, op_bvars=op_bvars)
                return ("op", op_name, (a0,)) if a0 is not None else None
        if fn.get("tag") == "app" and fn["fn"].get("tag") == "bvar" and fn["fn"]["idx"] in op_bvars:
            op_name, arity = op_bvars[fn["fn"]["idx"]]
            if arity == 2:
                a0 = _parse_eq_expr(fn["arg"], num_vars=num_vars, op_bvars=op_bvars)
                a1 = _parse_eq_expr(arg, num_vars=num_vars, op_bvars=op_bvars)
                return ("op", op_name, (a0, a1)) if (a0 is not None and a1 is not None) else None
    return None


def _subst_sym_ops(
    t: SymEqTerm,
    op_map: Mapping[str, str],
    comp_map_op: tuple[str, str, str] | None = None,
) -> SymEqTerm:
    """Substitute operator names in `t`; if `comp_map_op = (h_name, k_name, h_target)`
    replaces `h_name(a)` with `k_name(h_target(a))`."""
    if t[0] == "var":
        return t
    op_name, args = t[1], t[2]
    new_args = tuple(_subst_sym_ops(a, op_map, comp_map_op) for a in args)
    if comp_map_op is not None and op_name == comp_map_op[0] and len(new_args) == 1:
        _, k_name, h_target = comp_map_op
        return ("op", k_name, (("op", h_target, new_args),))
    return ("op", op_map.get(op_name, op_name), new_args)


def _match_sym(pat: SymEqTerm, target: SymEqTerm, env: dict[int, SymEqTerm]) -> bool:
    if pat[0] == "var":
        vid = pat[1]
        if vid in env:
            return env[vid] == target
        env[vid] = target
        return True
    if target[0] != "op" or pat[1] != target[1] or len(pat[2]) != len(target[2]):
        return False
    return all(_match_sym(p, a, env) for p, a in zip(pat[2], target[2]))


def _inst_sym(pat: SymEqTerm, env: Mapping[int, SymEqTerm]) -> SymEqTerm:
    if pat[0] == "var":
        return env[pat[1]]
    return ("op", pat[1], tuple(_inst_sym(a, env) for a in pat[2]))


def _sym_to_lean(
    t: SymEqTerm,
    *,
    op_lean: Mapping[str, Term],
) -> Term:
    if t[0] == "var":
        return bvar(t[1])
    op_term = op_lean[t[1]]
    return apps(op_term, *(_sym_to_lean(a, op_lean=op_lean) for a in t[2]))


def _bfs_generic_eq_proof(
    start: SymEqTerm,
    goal: SymEqTerm,
    rules: Sequence[tuple[SymEqTerm, SymEqTerm, int, Term, Term, bool]],
    *,
    op_lean: Mapping[str, Term],
    op_types: Mapping[str, tuple[Term, ...]],  # (dom0, ..., cod)
    goal_ty: Term,
    max_depth: int = 3,
    max_nodes: int = 256,
) -> tuple[Term | None, int | None, int]:
    """Generic arity-agnostic bounded equational BFS using ONLY
    `{H1, H2, eq_refl, eq_symm, eq_trans, congr_arg, congr_arg2}`.

    Each rule in `rules` is `(pat_lhs, pat_rhs, num_vars, hyp_term, rule_eq_ty, is_symm)`.
    """
    if start == goal:
        return apps(const(EQ_REFL_NAME, [1]), goal_ty, _sym_to_lean(start, op_lean=op_lean)), 0, 1

    def _one_step_rewrites(term: SymEqTerm) -> list[tuple[SymEqTerm, Term]]:
        out: list[tuple[SymEqTerm, Term]] = []
        # Root rewrites
        for pat_l, pat_r, nvars, hyp_term, eq_ty, is_symm in rules:
            env: dict[int, SymEqTerm] = {}
            if _match_sym(pat_l, term, env) and len(env) == nvars:
                rhs = _inst_sym(pat_r, env)
                # Variables are ordered outermost-to-innermost: bvar(nvars-1) .. bvar(0)
                arg_terms = [_sym_to_lean(env[v], op_lean=op_lean) for v in range(nvars - 1, -1, -1)]
                pf = apps(hyp_term, *arg_terms)
                if is_symm:
                    pf = apps(
                        const(EQ_SYMM_NAME, [1]),
                        eq_ty,
                        _sym_to_lean(rhs, op_lean=op_lean),
                        _sym_to_lean(term, op_lean=op_lean),
                        pf,
                    )
                out.append((rhs, pf))

        # Congruence rewrites inside unary / binary operators
        if term[0] == "op":
            op_name, args = term[1], term[2]
            if op_name in op_types:
                tys = op_types[op_name]
                if len(args) == 1 and len(tys) == 2:
                    dom, cod = tys
                    for a0_new, sub_pf in _one_step_rewrites(args[0]):
                        new_t: SymEqTerm = ("op", op_name, (a0_new,))
                        pf = apps(
                            const(CONGR_ARG_NAME, [1, 1]),
                            dom,
                            cod,
                            op_lean[op_name],
                            _sym_to_lean(args[0], op_lean=op_lean),
                            _sym_to_lean(a0_new, op_lean=op_lean),
                            sub_pf,
                        )
                        out.append((new_t, pf))
                elif len(args) == 2 and len(tys) == 3:
                    d0, d1, cod = tys
                    for a0_new, sub_pf in _one_step_rewrites(args[0]):
                        new_t = ("op", op_name, (a0_new, args[1]))
                        pf = apps(
                            const(CONGR_ARG2_NAME, [1, 1, 1]),
                            d0,
                            d1,
                            cod,
                            op_lean[op_name],
                            _sym_to_lean(args[0], op_lean=op_lean),
                            _sym_to_lean(a0_new, op_lean=op_lean),
                            _sym_to_lean(args[1], op_lean=op_lean),
                            _sym_to_lean(args[1], op_lean=op_lean),
                            sub_pf,
                            apps(const(EQ_REFL_NAME, [1]), d1, _sym_to_lean(args[1], op_lean=op_lean)),
                        )
                        out.append((new_t, pf))
                    for a1_new, sub_pf in _one_step_rewrites(args[1]):
                        new_t = ("op", op_name, (args[0], a1_new))
                        pf = apps(
                            const(CONGR_ARG2_NAME, [1, 1, 1]),
                            d0,
                            d1,
                            cod,
                            op_lean[op_name],
                            _sym_to_lean(args[0], op_lean=op_lean),
                            _sym_to_lean(args[0], op_lean=op_lean),
                            _sym_to_lean(args[1], op_lean=op_lean),
                            _sym_to_lean(a1_new, op_lean=op_lean),
                            apps(const(EQ_REFL_NAME, [1]), d0, _sym_to_lean(args[0], op_lean=op_lean)),
                            sub_pf,
                        )
                        out.append((new_t, pf))
        return out

    start_lean = _sym_to_lean(start, op_lean=op_lean)
    visited: dict[SymEqTerm, tuple[int, Term | None]] = {start: (0, None)}
    queue: deque[SymEqTerm] = deque([start])
    nodes_explored = 0

    while queue and nodes_explored < max_nodes:
        cur = queue.popleft()
        cur_depth, cur_pf = visited[cur]
        nodes_explored += 1
        if cur_depth >= max_depth:
            continue
        cur_lean = _sym_to_lean(cur, op_lean=op_lean)
        for nxt, step_pf in _one_step_rewrites(cur):
            if nxt in visited:
                continue
            if cur_pf is None:
                combined_pf = step_pf
            else:
                combined_pf = apps(
                    const(EQ_TRANS_NAME, [1]),
                    goal_ty,
                    start_lean,
                    cur_lean,
                    _sym_to_lean(nxt, op_lean=op_lean),
                    cur_pf,
                    step_pf,
                )
            if nxt == goal:
                return combined_pf, cur_depth + 1, nodes_explored
            visited[nxt] = (cur_depth + 1, combined_pf)
            queue.append(nxt)

    return None, None, nodes_explored


def _and_fst(p1: Term, p2: Term, h_and: Term) -> Term:
    motive = lam(apps(const(AND_NAME), p1, p2), shift_bvars(p1, 1))
    minor = lam(p1, lam(shift_bvars(p2, 1), bvar(1)))
    return apps(const(AND_REC_NAME, [0]), p1, p2, motive, minor, h_and)


def _and_snd(p1: Term, p2: Term, h_and: Term) -> Term:
    motive = lam(apps(const(AND_NAME), p1, p2), shift_bvars(p2, 1))
    minor = lam(p1, lam(shift_bvars(p2, 1), bvar(0)))
    return apps(const(AND_REC_NAME, [0]), p1, p2, motive, minor, h_and)


def _op_arity_from_type(ty: Term) -> int:
    """Return function arity (number of leading `forall` arrows) of a type AST."""
    ar = 0
    cur = ty
    while cur.get("tag") == "forall":
        ar += 1
        cur = cur["body"]
    return ar


def _is_prop_codomain(ty: Term) -> bool:
    cur = ty
    while cur.get("tag") == "forall":
        cur = cur["body"]
    return cur == PROP


def synthesize_dynamic_composition_proof(
    client: KernelClient,
    db: KnowledgeDB,
    pred: DynamicPredicate,
    *,
    max_depth: int = 3,
    max_nodes: int = 256,
) -> dict[str, Any]:
    """Automatically synthesize and verify in zero-axiom `F1` Lean 4 the generic
    polymorphic composition theorem for ANY discovered `DynamicPredicate`
    (2-carrier unary hom, 2-carrier binary hom, 2-carrier relation monotone map,
    2-carrier multi-op hom, OR 1-carrier single-type endomorphism).
    """
    ensure_f1_eq_helpers(client, db)
    spec = analyze_composable_telescope(pred)
    if spec is None:
        return {"found": False, "verified": False, "reason": "non_composable_telescope"}

    binders = pred.binders
    k = len(binders)
    mode = spec["mode"]

    # Build the composition theorem binder telescope dynamically!
    # Each entry in `comp_binders`: `(name, type_ast, tag_id)`
    comp_binders: list[tuple[str, Term, str]] = []

    def _scope_bv(tag_id: str) -> int:
        pos = next(i for i, (_, _, tid) in enumerate(comp_binders) if tid == tag_id)
        return (len(comp_binders) - 1) - pos

    if mode == "two_carrier":
        c0 = spec["c0"]
        c1 = spec["c1"]
        map_pos = spec["map_pos"]
        struct_pairs: tuple[tuple[int, int], ...] = spec["struct_pairs"]

        # Carriers A, B, C : Type 0
        comp_binders.append(("A", TYPE0, "A"))
        comp_binders.append(("B", TYPE0, "B"))
        comp_binders.append(("C", TYPE0, "C"))

        # Structure triples (sA_i, sB_i, sC_i)
        for p_idx, (s_pos, _) in enumerate(struct_pairs):
            s_ty_orig = binders[s_pos].type_ast
            c0_bv_orig = (s_pos - 1) - c0
            tmpl = _type_template_over_carrier(s_ty_orig, c0_bv_orig)

            def _inst_carrier(t: Term, carrier_tag: str) -> Term:
                bv = _scope_bv(carrier_tag)

                def _rep(node: Term, d: int) -> Term:
                    if node.get("tag") == "const" and node["name"] == "__CARRIER__":
                        return bvar(bv + d)
                    if node.get("tag") == "app":
                        return {"tag": "app", "fn": _rep(node["fn"], d), "arg": _rep(node["arg"], d)}
                    if node.get("tag") in ("lam", "forall"):
                        out = dict(node)
                        out["binderType"] = _rep(node["binderType"], d)
                        out["body"] = _rep(node["body"], d + 1)
                        return out
                    return dict(node)

                return _rep(tmpl, 0)

            comp_binders.append((f"sA{p_idx}", _inst_carrier(tmpl, "A"), f"sA{p_idx}"))
            comp_binders.append((f"sB{p_idx}", _inst_carrier(tmpl, "B"), f"sB{p_idx}"))
            comp_binders.append((f"sC{p_idx}", _inst_carrier(tmpl, "C"), f"sC{p_idx}"))

        # Maps h : A -> B, k : B -> C
        comp_binders.append(("h", arrow(bvar(_scope_bv("A")), bvar(_scope_bv("B"))), "h"))
        comp_binders.append(("k", arrow(bvar(_scope_bv("B")), bvar(_scope_bv("C"))), "k"))

        # Helper to build `P args...` at current comp_binders depth
        def _pred_app(carrier_src: str, carrier_dst: str, struct_src_prefix: str, struct_dst_prefix: str, map_term: Term) -> Term:
            arg_list: list[Term] = [TYPE0] * k
            arg_list[c0] = bvar(_scope_bv(carrier_src))
            arg_list[c1] = bvar(_scope_bv(carrier_dst))
            arg_list[map_pos] = map_term
            for p_idx, (s_pos, d_pos) in enumerate(struct_pairs):
                arg_list[s_pos] = bvar(_scope_bv(f"{struct_src_prefix}{p_idx}"))
                arg_list[d_pos] = bvar(_scope_bv(f"{struct_dst_prefix}{p_idx}"))
            return apps(const(pred.name), *arg_list)

        h1_ty = _pred_app("A", "B", "sA", "sB", bvar(_scope_bv("h")))
        comp_binders.append(("H1", h1_ty, "H1"))
        h2_ty = _pred_app("B", "C", "sB", "sC", bvar(_scope_bv("k")))
        comp_binders.append(("H2", h2_ty, "H2"))

        comp_fn = lam(
            bvar(_scope_bv("A")),
            app(bvar(_scope_bv("k") + 1), app(bvar(_scope_bv("h") + 1), bvar(0))),
            name="t",
        )
        goal_pred_ty = _pred_app("A", "C", "sA", "sC", comp_fn)

        # Build mapping from predicate body binder index -> comp_binders tag
        body_pos_to_h1_tag: dict[int, str] = {c0: "A", c1: "B", map_pos: "h"}
        body_pos_to_h2_tag: dict[int, str] = {c0: "B", c1: "C", map_pos: "k"}
        body_pos_to_goal_tag: dict[int, str] = {c0: "A", c1: "C", map_pos: "comp"}
        for p_idx, (s_pos, d_pos) in enumerate(struct_pairs):
            body_pos_to_h1_tag[s_pos] = f"sA{p_idx}"
            body_pos_to_h1_tag[d_pos] = f"sB{p_idx}"
            body_pos_to_h2_tag[s_pos] = f"sB{p_idx}"
            body_pos_to_h2_tag[d_pos] = f"sC{p_idx}"
            body_pos_to_goal_tag[s_pos] = f"sA{p_idx}"
            body_pos_to_goal_tag[d_pos] = f"sC{p_idx}"

    else:
        # single_carrier endomorphism self-composition
        c0 = spec["c0"]
        map_pos = spec["map_pos"]
        struct_positions: tuple[int, ...] = spec["struct_positions"]

        comp_binders.append(("A", TYPE0, "A"))
        for p_idx, s_pos in enumerate(struct_positions):
            s_ty_orig = binders[s_pos].type_ast
            c0_bv_orig = (s_pos - 1) - c0
            tmpl = _type_template_over_carrier(s_ty_orig, c0_bv_orig)
            a_bv = _scope_bv("A")

            def _rep_a(node: Term, d: int) -> Term:
                if node.get("tag") == "const" and node["name"] == "__CARRIER__":
                    return bvar(a_bv + d)
                if node.get("tag") == "app":
                    return {"tag": "app", "fn": _rep_a(node["fn"], d), "arg": _rep_a(node["arg"], d)}
                if node.get("tag") in ("lam", "forall"):
                    out = dict(node)
                    out["binderType"] = _rep_a(node["binderType"], d)
                    out["body"] = _rep_a(node["body"], d + 1)
                    return out
                return dict(node)

            comp_binders.append((f"s{p_idx}", _rep_a(tmpl, 0), f"s{p_idx}"))

        comp_binders.append(("h", arrow(bvar(_scope_bv("A")), bvar(_scope_bv("A"))), "h"))
        comp_binders.append(("k", arrow(bvar(_scope_bv("A")), bvar(_scope_bv("A"))), "k"))

        def _pred_app_1(map_term: Term) -> Term:
            arg_list: list[Term] = [TYPE0] * k
            arg_list[c0] = bvar(_scope_bv("A"))
            arg_list[map_pos] = map_term
            for p_idx, s_pos in enumerate(struct_positions):
                arg_list[s_pos] = bvar(_scope_bv(f"s{p_idx}"))
            return apps(const(pred.name), *arg_list)

        h1_ty = _pred_app_1(bvar(_scope_bv("h")))
        comp_binders.append(("H1", h1_ty, "H1"))
        h2_ty = _pred_app_1(bvar(_scope_bv("k")))
        comp_binders.append(("H2", h2_ty, "H2"))

        comp_fn = lam(
            bvar(_scope_bv("A")),
            app(bvar(_scope_bv("k") + 1), app(bvar(_scope_bv("h") + 1), bvar(0))),
            name="t",
        )
        goal_pred_ty = _pred_app_1(comp_fn)

        body_pos_to_h1_tag = {c0: "A", map_pos: "h"}
        body_pos_to_h2_tag = {c0: "A", map_pos: "k"}
        body_pos_to_goal_tag = {c0: "A", map_pos: "comp"}
        for p_idx, s_pos in enumerate(struct_positions):
            body_pos_to_h1_tag[s_pos] = f"s{p_idx}"
            body_pos_to_h2_tag[s_pos] = f"s{p_idx}"
            body_pos_to_goal_tag[s_pos] = f"s{p_idx}"

    # Instantiate a clause `cl` (at depth 0 of `pred.body_ast`) into `comp_binders` scope
    def _inst_clause_in_comp(cl: Term, pos_to_tag: Mapping[int, str], extra_depth: int = 0) -> Term:
        mapping: dict[int, Term] = {}
        for pos, tag_id in pos_to_tag.items():
            body_bv = k - 1 - pos
            if tag_id == "comp":
                mapping[body_bv] = shift_bvars(comp_fn, extra_depth)
            else:
                mapping[body_bv] = bvar(_scope_bv(tag_id) + extra_depth)
        return _subst_bvars(cl, mapping, 0)

    # Recursive clause prover (handles And, relation implication, and equational BFS)
    total_nodes = 0
    max_pf_depth = 0

    def _prove_clause(clause: Term, h1_term: Term, h2_term: Term) -> Term | None:
        nonlocal total_nodes, max_pf_depth

        # Case 1: Conjunction `MG.F1.And c1 c2`
        if (
            clause.get("tag") == "app"
            and clause["fn"].get("tag") == "app"
            and clause["fn"]["fn"].get("tag") == "const"
            and clause["fn"]["fn"]["name"] == AND_NAME
        ):
            c1 = clause["fn"]["arg"]
            c2 = clause["arg"]
            c1_h1 = _inst_clause_in_comp(c1, body_pos_to_h1_tag)
            c2_h1 = _inst_clause_in_comp(c2, body_pos_to_h1_tag)
            c1_h2 = _inst_clause_in_comp(c1, body_pos_to_h2_tag)
            c2_h2 = _inst_clause_in_comp(c2, body_pos_to_h2_tag)
            c1_goal = _inst_clause_in_comp(c1, body_pos_to_goal_tag)
            c2_goal = _inst_clause_in_comp(c2, body_pos_to_goal_tag)

            p1 = _prove_clause(c1, _and_fst(c1_h1, c2_h1, h1_term), _and_fst(c1_h2, c2_h2, h2_term))
            if p1 is None:
                return None
            p2 = _prove_clause(c2, _and_snd(c1_h1, c2_h1, h1_term), _and_snd(c1_h2, c2_h2, h2_term))
            if p2 is None:
                return None
            return apps(const(AND_INTRO_NAME), c1_goal, c2_goal, p1, p2)

        # Strip leading universal quantifiers `∀ x_0 ... x_{n-1} : A, inner`
        quant_types: list[tuple[str, Term]] = []
        cur = clause
        src_carrier_bv = k - 1 - spec["c0"]
        while (
            cur.get("tag") == "forall"
            and cur["binderType"].get("tag") == "bvar"
            and cur["binderType"]["idx"] == src_carrier_bv + len(quant_types)
        ):
            quant_types.append((cur.get("name", f"x{len(quant_types)}"), cur["binderType"]))
            cur = cur["body"]

        nvars = len(quant_types)
        if nvars == 0:
            return None

        # Case 2: Relation-preserving implication `R x_0 ... x_{n-1} -> S (h x_0) ... (h x_{n-1})`
        if cur.get("tag") == "forall":
            # Build `fun (x_0 : A) ... (x_{n-1} : A) (hr : R x_0 ... x_{n-1}) => H2 (h x_0) ... (h x_{n-1}) (H1 x_0 ... x_{n-1} hr)`
            # Depth inside `x_0..x_{n-1}, hr` is `nvars + 1` beyond `comp_binders`.
            d_rel = nvars + 1
            h_bv = bvar(_scope_bv("h") + d_rel)
            h1_shifted = shift_bvars(h1_term, d_rel)
            h2_shifted = shift_bvars(h2_term, d_rel)
            x_bvs = [bvar(nvars - i) for i in range(nvars)]  # x_0 is bvar(nvars), ..., x_{n-1} is bvar(1)
            hr_bv = bvar(0)
            hx_terms = [app(h_bv, x) for x in x_bvs]
            h1_applied = apps(h1_shifted, *x_bvs, hr_bv)
            inner_pf = apps(h2_shifted, *hx_terms, h1_applied)

            # Wrap in `fun hr => ...` and `fun x_0 ... x_{n-1} => ...`
            # `cur["binderType"]` has local bvars `0..nvars-1` for `x_0..x_{n-1}` and
            # outer bvars `>= nvars` for `pred.binders`. `_subst_bvars` with `depth=nvars`
            # keeps `0..nvars-1` intact and substitutes `>= nvars`.
            mapping_goal: dict[int, Term] = {}
            for pos, tag_id in body_pos_to_goal_tag.items():
                body_bv = k - 1 - pos
                mapping_goal[body_bv] = (
                    shift_bvars(comp_fn, 0) if tag_id == "comp" else bvar(_scope_bv(tag_id))
                )
            hr_ty_goal = _subst_bvars(cur["binderType"], mapping_goal, depth=nvars)

            pf_term: Term = lam(hr_ty_goal, inner_pf, name="hr")
            for idx_q in range(nvars - 1, -1, -1):
                q_name = quant_types[idx_q][0]
                pf_term = lam(bvar(_scope_bv("A") + idx_q), pf_term, name=q_name)
            max_pf_depth = max(max_pf_depth, 1)
            total_nodes += 1
            return pf_term

        # Case 3: Equational clause `Eq T_eq lhs rhs`
        if (
            cur.get("tag") == "app"
            and cur["fn"].get("tag") == "app"
            and cur["fn"]["fn"].get("tag") == "app"
            and cur["fn"]["fn"]["fn"].get("tag") == "const"
            and cur["fn"]["fn"]["fn"]["name"] == EQ_NAME
        ):
            rhs_ast = cur["arg"]
            lhs_ast = cur["fn"]["arg"]
            eq_ty_ast = cur["fn"]["fn"]["arg"]
            if eq_ty_ast.get("tag") != "bvar":
                return None

            # Map body binder bvars (shifted by `nvars`) to `(op_name, arity)`
            op_bvars: dict[int, tuple[str, int]] = {}
            for pos, b in enumerate(binders):
                if b.is_carrier or _is_prop_codomain(b.type_ast):
                    continue
                ar = _op_arity_from_type(b.type_ast)
                if ar in (1, 2):
                    op_bvars[(k - 1 - pos) + nvars] = (f"b{pos}", ar)

            pat_lhs = _parse_eq_expr(lhs_ast, num_vars=nvars, op_bvars=op_bvars)
            pat_rhs = _parse_eq_expr(rhs_ast, num_vars=nvars, op_bvars=op_bvars)
            if pat_lhs is None or pat_rhs is None:
                return None

            # Build op_lean and op_types at depth `comp_binders + nvars`
            op_lean: dict[str, Term] = {}
            op_types: dict[str, tuple[Term, ...]] = {}
            a_bv = bvar(_scope_bv("A") + nvars)
            if mode == "two_carrier":
                b_bv = bvar(_scope_bv("B") + nvars)
                c_bv = bvar(_scope_bv("C") + nvars)
                op_lean["h"] = bvar(_scope_bv("h") + nvars)
                op_lean["k"] = bvar(_scope_bv("k") + nvars)
                op_types["h"] = (a_bv, b_bv)
                op_types["k"] = (b_bv, c_bv)
                for p_idx, (s_pos, _) in enumerate(spec["struct_pairs"]):
                    ar = _op_arity_from_type(binders[s_pos].type_ast)
                    if ar in (1, 2) and not _is_prop_codomain(binders[s_pos].type_ast):
                        for prefix, cbv in (("sA", a_bv), ("sB", b_bv), ("sC", c_bv)):
                            oname = f"{prefix}{p_idx}"
                            op_lean[oname] = bvar(_scope_bv(oname) + nvars)
                            op_types[oname] = (cbv,) * (ar + 1)
                h1_eq_ty = b_bv
                h2_eq_ty = c_bv
                goal_eq_ty = c_bv
            else:
                op_lean["h"] = bvar(_scope_bv("h") + nvars)
                op_lean["k"] = bvar(_scope_bv("k") + nvars)
                op_types["h"] = (a_bv, a_bv)
                op_types["k"] = (a_bv, a_bv)
                for p_idx, s_pos in enumerate(spec["struct_positions"]):
                    ar = _op_arity_from_type(binders[s_pos].type_ast)
                    if ar in (1, 2) and not _is_prop_codomain(binders[s_pos].type_ast):
                        oname = f"s{p_idx}"
                        op_lean[oname] = bvar(_scope_bv(oname) + nvars)
                        op_types[oname] = (a_bv,) * (ar + 1)
                h1_eq_ty = a_bv
                h2_eq_ty = a_bv
                goal_eq_ty = a_bv

            map_op_key = f"b{spec['map_pos']}"
            h1_op_map = {f"b{pos}": tag for pos, tag in body_pos_to_h1_tag.items()}
            h2_op_map = {f"b{pos}": tag for pos, tag in body_pos_to_h2_tag.items()}
            goal_op_map = {f"b{pos}": tag for pos, tag in body_pos_to_goal_tag.items() if tag != "comp"}

            h1_l = _subst_sym_ops(pat_lhs, h1_op_map)
            h1_r = _subst_sym_ops(pat_rhs, h1_op_map)
            h2_l = _subst_sym_ops(pat_lhs, h2_op_map)
            h2_r = _subst_sym_ops(pat_rhs, h2_op_map)
            goal_l = _subst_sym_ops(pat_lhs, goal_op_map, comp_map_op=(map_op_key, "k", "h"))
            goal_r = _subst_sym_ops(pat_rhs, goal_op_map, comp_map_op=(map_op_key, "k", "h"))

            h1_sh = shift_bvars(h1_term, nvars)
            h2_sh = shift_bvars(h2_term, nvars)
            rules = [
                (h1_l, h1_r, nvars, h1_sh, h1_eq_ty, False),
                (h1_r, h1_l, nvars, h1_sh, h1_eq_ty, True),
                (h2_l, h2_r, nvars, h2_sh, h2_eq_ty, False),
                (h2_r, h2_l, nvars, h2_sh, h2_eq_ty, True),
            ]
            inner_pf, pf_depth, nodes = _bfs_generic_eq_proof(
                goal_l,
                goal_r,
                rules,
                op_lean=op_lean,
                op_types=op_types,
                goal_ty=goal_eq_ty,
                max_depth=max_depth,
                max_nodes=max_nodes,
            )
            total_nodes += nodes
            if inner_pf is None:
                return None
            max_pf_depth = max(max_pf_depth, pf_depth or 0)

            pf_term = inner_pf
            for idx_q in range(nvars - 1, -1, -1):
                q_name = quant_types[idx_q][0]
                pf_term = lam(bvar(_scope_bv("A") + idx_q), pf_term, name=q_name)
            return pf_term

        return None

    inner_comp_pf = _prove_clause(
        pred.body_ast,
        bvar(_scope_bv("H1")),
        bvar(_scope_bv("H2")),
    )
    if inner_comp_pf is None:
        return {
            "found": False,
            "verified": False,
            "mode": mode,
            "nodes_explored": total_nodes,
            "reason": "no_composition_proof_found",
        }

    comp_ty: Term = goal_pred_ty
    comp_val: Term = inner_comp_pf
    for bname, bty, _ in reversed(comp_binders):
        comp_ty = forall_(bty, comp_ty, name=bname)
        comp_val = lam(bty, comp_val, name=bname)

    comp_name = f"{pred.name}_comp"
    res = client.check_decl(prove_decl(comp_name, comp_ty, comp_val), commit=True)
    if not res.get("ok") or res.get("used_axioms"):
        return {
            "found": True,
            "verified": False,
            "mode": mode,
            "nodes_explored": total_nodes,
            "error": res.get("error", ""),
        }

    db.record_declaration(
        "theorem",
        comp_name,
        comp_ty,
        value_ast=comp_val,
        used_axioms=[],
        origin="abstraction",
        dependencies=[(pred.name, "type_uses")],
    )

    return {
        "found": True,
        "verified": True,
        "comp_theorem_name": comp_name,
        "mode": mode,
        "proof_depth": max_pf_depth,
        "nodes_explored": total_nodes,
        "used_axioms": [],
        "spec": spec,
    }


def instantiate_dynamic_composition_all(
    client: KernelClient,
    db: KnowledgeDB,
    pred: DynamicPredicate,
    comp_info: Mapping[str, Any],
    *,
    start_cid: int = 1,
    max_instantiations: int = 20,
) -> list[dict[str, Any]]:
    """Instantiate a verified dynamic composition theorem on all composable
    concrete instance pairs in 1 application step, verifying each in Lean F1."""
    if not comp_info.get("verified"):
        return []
    comp_thm = comp_info["comp_theorem_name"]
    spec = comp_info["spec"]
    mode = spec["mode"]
    k = pred.arity

    instantiated: list[dict[str, Any]] = []
    seen_pairs: set[tuple[str, str]] = set()
    cid = start_cid

    for i1, (t1, args1) in enumerate(zip(pred.instances, pred.instance_arg_tuples)):
        for i2, (t2, args2) in enumerate(zip(pred.instances, pred.instance_arg_tuples)):
            if len(instantiated) >= max_instantiations:
                return instantiated
            pair_key = (t1.name, t2.name)
            if pair_key in seen_pairs:
                continue

            if mode == "two_carrier":
                c0, c1, map_pos = spec["c0"], spec["c1"], spec["map_pos"]
                struct_pairs = spec["struct_pairs"]
                # Match B == B' and all sB_j == sA'_j
                if args1[c1] != args2[c0]:
                    continue
                if any(args1[d_pos] != args2[s_pos] for s_pos, d_pos in struct_pairs):
                    continue

                seen_pairs.add(pair_key)
                A_c, B_c, C_c = const(args1[c0]), const(args1[c1]), const(args2[c1])
                h_c, k_c = const(args1[map_pos]), const(args2[map_pos])
                comp_fn = lam(A_c, app(k_c, app(h_c, bvar(0))), name="t")

                comp_args: list[Term] = [A_c, B_c, C_c]
                goal_pred_args: list[Term] = [TYPE0] * k
                goal_pred_args[c0] = A_c
                goal_pred_args[c1] = C_c
                goal_pred_args[map_pos] = comp_fn
                for s_pos, d_pos in struct_pairs:
                    sA_c = const(args1[s_pos])
                    sB_c = const(args1[d_pos])
                    sC_c = const(args2[d_pos])
                    comp_args.extend([sA_c, sB_c, sC_c])
                    goal_pred_args[s_pos] = sA_c
                    goal_pred_args[d_pos] = sC_c
                comp_args.extend([h_c, k_c, const(t1.name), const(t2.name)])
                goal_ty = apps(const(pred.name), *goal_pred_args)
                proof_val = apps(const(comp_thm), *comp_args)

            else:
                # single_carrier endomorphism self-composition
                c0, map_pos = spec["c0"], spec["map_pos"]
                struct_positions = spec["struct_positions"]
                if args1[c0] != args2[c0]:
                    continue
                if any(args1[sp] != args2[sp] for sp in struct_positions):
                    continue

                seen_pairs.add(pair_key)
                A_c = const(args1[c0])
                h_c, k_c = const(args1[map_pos]), const(args2[map_pos])
                comp_fn = lam(A_c, app(k_c, app(h_c, bvar(0))), name="t")

                comp_args = [A_c]
                goal_pred_args = [TYPE0] * k
                goal_pred_args[c0] = A_c
                goal_pred_args[map_pos] = comp_fn
                for sp in struct_positions:
                    s_c = const(args1[sp])
                    comp_args.append(s_c)
                    goal_pred_args[sp] = s_c
                comp_args.extend([h_c, k_c, const(t1.name), const(t2.name)])
                goal_ty = apps(const(pred.name), *goal_pred_args)
                proof_val = apps(const(comp_thm), *comp_args)

            while db.get_declaration(f"{pred.name}_inst_{cid:04d}") is not None:
                cid += 1
            inst_name = f"{pred.name}_inst_{cid:04d}"
            res = client.check_decl(prove_decl(inst_name, goal_ty, proof_val), commit=True)
            if not res.get("ok") or res.get("used_axioms"):
                continue
            db.record_declaration(
                "theorem",
                inst_name,
                goal_ty,
                value_ast=proof_val,
                used_axioms=[],
                origin="abstraction",
                dependencies=[(comp_thm, "proof_uses"), (t1.name, "proof_uses"), (t2.name, "proof_uses")],
            )
            instantiated.append(
                {
                    "theorem_name": inst_name,
                    "instantiates": comp_thm,
                    "proof_steps": 1,
                    "h_theorem": t1.name,
                    "k_theorem": t2.name,
                    "used_axioms": [],
                }
            )
            cid += 1

    return instantiated


# ---------------------------------------------------------------------------
# 4. Concrete Multi-Shape Theorem Discovery Helpers (Zero-Axiom F1)
# ---------------------------------------------------------------------------


def _prove_unary_comm_equation(
    client: KernelClient,
    db: KnowledgeDB,
    *,
    thm_name: str,
    src_schema: InfiniteSchema,
    dst_schema: InfiniteSchema,
    u_src: RecursiveOp,
    u_dst: RecursiveOp,
    cmap: CrossTypeMap,
    dst_ops_by_name: Mapping[str, RecursiveOp],
    dst_thms: Sequence[ProvedEquation],
    category: str,
) -> ConcreteTheorem | None:
    """Prove `∀ x : A, Eq B (h (u_src x)) (u_dst (h x))` by structural induction `A.rec.{0}`."""
    A = const(src_schema.name)
    B = const(dst_schema.name)
    h = const(cmap.name)
    u1 = const(u_src.name)
    u2 = const(u_dst.name)

    lhs_goal = app(h, app(u1, bvar(0)))
    rhs_goal = app(u2, app(h, bvar(0)))
    goal_ty = forall_(A, apps(const(EQ_NAME, [1]), B, lhs_goal, rhs_goal), name="x")
    motive = lam(A, apps(const(EQ_NAME, [1]), B, lhs_goal, rhs_goal), name="x")

    ops_dst_dict = dict(dst_ops_by_name)
    ops_dst_dict[u_dst.name] = u_dst

    branches: list[Term] = []
    for c_idx, ar in enumerate(src_schema.arity_sig):
        x_vars = [f"x{i}" for i in range(ar)]
        ih_vars = [f"ih{i}" for i in range(ar)]
        ctor_term: SymTerm = ("ctor", c_idx, tuple(("var", xv) for xv in x_vars))

        try:
            lhs_red = _reduce_hom_expr(("op", u_src.name, (ctor_term,)), cmap, u_src, ops_dst_dict)
            h_ctor = _reduce_hom_expr(ctor_term, cmap, u_src, ops_dst_dict)
            rhs_red = _sym_reduce(("op", u_dst.name, (h_ctor,)), ops_dst_dict)
        except ValueError:
            return None

        # Depth = 2 * ar; x_i is bvar(2*ar - 1 - i), ih_i is bvar(ar - 1 - i)
        var_to_ast: dict[str, Term] = {}
        ih_list: list[tuple[SymTerm, SymTerm, Term]] = []
        for i, xv in enumerate(x_vars):
            xi_bv = bvar(2 * ar - 1 - i)
            var_to_ast[f"h_{xv}"] = app(h, xi_bv)
            var_to_ast[f"hop_{xv}"] = app(h, app(u1, xi_bv))
            ih_lhs: SymTerm = ("var", f"hop_{xv}")
            ih_rhs: SymTerm = ("op", u_dst.name, (("var", f"h_{xv}"),))
            ih_list.append((ih_lhs, ih_rhs, bvar(ar - 1 - i)))

        br_pf = _prove_branch_eq_custom(
            lhs_red,
            rhs_red,
            schema_dst=dst_schema,
            ops_dst=ops_dst_dict,
            var_to_ast=var_to_ast,
            ihs=ih_list,
            proved_lemmas_dst=list(dst_thms),
        )
        if br_pf is None:
            return None

        br_term = br_pf
        for i in range(ar - 1, -1, -1):
            xi_bv = bvar(ar - 1)
            ih_ty = apps(
                const(EQ_NAME, [1]),
                B,
                app(h, app(u1, xi_bv)),
                app(u2, app(h, xi_bv)),
            )
            br_term = lam(ih_ty, br_term, name=ih_vars[i])
        for i in range(ar - 1, -1, -1):
            br_term = lam(A, br_term, name=x_vars[i])
        branches.append(br_term)

    pf_val = lam(A, apps(const(src_schema.rec_name, [0]), motive, *branches, bvar(0)), name="x")
    res = client.check_decl(prove_decl(thm_name, goal_ty, pf_val), commit=True)
    if not res.get("ok") or res.get("used_axioms"):
        return None
    db.record_declaration(
        "theorem",
        thm_name,
        goal_ty,
        value_ast=pf_val,
        used_axioms=[],
        origin="search",
        dependencies=[(src_schema.name, "type_uses"), (dst_schema.name, "type_uses")],
    )
    return ConcreteTheorem(name=thm_name, type_ast=goal_ty, category=category)


def discover_unary_homomorphisms(
    client: KernelClient,
    db: KnowledgeDB,
    src_schema: InfiniteSchema,
    dst_schema: InfiniteSchema,
    src_ops: Sequence[RecursiveOp],
    dst_ops: Sequence[RecursiveOp],
    dst_thms: Sequence[ProvedEquation],
    cross_maps: Sequence[CrossTypeMap],
    *,
    tag: str = "uhom",
    start_tid: int = 1,
    max_theorems: int = 12,
) -> list[ConcreteTheorem]:
    """Discover and Lean-verify concrete unary-op homomorphisms
    `∀ x : A, Eq B (h (u1 x)) (u2 (h x))` across `src_schema -> dst_schema`."""
    ensure_f1_eq_helpers(client, db)
    u_src_list = [op for op in src_ops if op.arity == 1]
    u_dst_list = [op for op in dst_ops if op.arity == 1]
    src_ops_by_name = {op.name: op for op in src_ops}
    dst_ops_by_name = {op.name: op for op in dst_ops}
    src_samples = enumerate_closed_samples(src_schema, max_depth=2, max_samples=6)

    proved: list[ConcreteTheorem] = []
    tid = start_tid
    for cmap in cross_maps:
        for u1 in u_src_list:
            for u2 in u_dst_list:
                if len(proved) >= max_theorems:
                    return proved
                if src_schema.name == dst_schema.name and (cmap.name == u1.name or u1.name != u2.name):
                    continue
                # Observational pre-filter
                ok_obs = True
                for s in src_samples:
                    u1_s = _sym_reduce(("op", u1.name, (s,)), src_ops_by_name)
                    lv = _eval_cross_map(u1_s, cmap, dst_ops_by_name)
                    h_s = _eval_cross_map(s, cmap, dst_ops_by_name)
                    rv = _sym_reduce(("op", u2.name, (h_s,)), dst_ops_by_name)
                    if lv != rv:
                        ok_obs = False
                        break
                if not ok_obs:
                    continue
                thm_name = f"MG.Dyn.UHom_{tag}_{tid:04d}"
                while db.get_declaration(thm_name) is not None:
                    tid += 1
                    thm_name = f"MG.Dyn.UHom_{tag}_{tid:04d}"
                ct = _prove_unary_comm_equation(
                    client,
                    db,
                    thm_name=thm_name,
                    src_schema=src_schema,
                    dst_schema=dst_schema,
                    u_src=u1,
                    u_dst=u2,
                    cmap=cmap,
                    dst_ops_by_name=dst_ops_by_name,
                    dst_thms=dst_thms,
                    category="unary_hom",
                )
                if ct is not None:
                    proved.append(ct)
                    tid += 1
    return proved


def discover_single_type_endomorphisms(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    ops: Sequence[RecursiveOp],
    thms: Sequence[ProvedEquation],
    self_maps: Sequence[CrossTypeMap],
    *,
    tag: str = "endo",
    start_tid: int = 1,
    max_unary: int = 4,
    max_binary: int = 4,
) -> dict[str, list[ConcreteTheorem]]:
    """Discover and Lean-verify single-type endomorphisms on `schema`:
      - unary endomorphisms: `∀ x : A, Eq A (h (u x)) (u (h x))`
      - binary endomorphisms: `∀ x y : A, Eq A (h (f x y)) (f (h x) (h y))`
    """
    ensure_f1_eq_helpers(client, db)
    ops_by_name = {op.name: op for op in ops}
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=5)

    unary_endos: list[ConcreteTheorem] = []
    binary_endos: list[ConcreteTheorem] = []
    tid = start_tid

    # 1. Unary endomorphisms
    for cmap in self_maps:
        for u in [op for op in ops if op.arity == 1]:
            if len(unary_endos) >= max_unary:
                break
            if cmap.name == u.name:
                continue
            ok_obs = True
            for s in samples:
                u_s = _sym_reduce(("op", u.name, (s,)), ops_by_name)
                lv = _eval_cross_map(u_s, cmap, ops_by_name)
                h_s = _eval_cross_map(s, cmap, ops_by_name)
                rv = _sym_reduce(("op", u.name, (h_s,)), ops_by_name)
                if lv != rv:
                    ok_obs = False
                    break
            if not ok_obs:
                continue
            thm_name = f"MG.Dyn.UEndo_{tag}_{tid:04d}"
            while db.get_declaration(thm_name) is not None:
                tid += 1
                thm_name = f"MG.Dyn.UEndo_{tag}_{tid:04d}"
            ct = _prove_unary_comm_equation(
                client,
                db,
                thm_name=thm_name,
                src_schema=schema,
                dst_schema=schema,
                u_src=u,
                u_dst=u,
                cmap=cmap,
                dst_ops_by_name=ops_by_name,
                dst_thms=thms,
                category="unary_endo",
            )
            if ct is not None:
                unary_endos.append(ct)
                tid += 1

    # 2. Binary endomorphisms: ∀ x y : A, Eq A (h (f x y)) (f (h x) (h y))
    A = const(schema.name)
    for cmap in self_maps:
        h = const(cmap.name)
        for f_op in [op for op in ops if op.arity == 2]:
            if len(binary_endos) >= max_binary:
                break
            f = const(f_op.name)
            ok_obs = True
            for s1 in samples[:4]:
                for s2 in samples[:4]:
                    f_s = _sym_reduce(("op", f_op.name, (s1, s2)), ops_by_name)
                    lv = _eval_cross_map(f_s, cmap, ops_by_name)
                    h_s1 = _eval_cross_map(s1, cmap, ops_by_name)
                    h_s2 = _eval_cross_map(s2, cmap, ops_by_name)
                    rv = _sym_reduce(("op", f_op.name, (h_s1, h_s2)), ops_by_name)
                    if lv != rv:
                        ok_obs = False
                        break
                if not ok_obs:
                    break
            if not ok_obs:
                continue

            goal_inner = apps(
                const(EQ_NAME, [1]),
                A,
                app(h, apps(f, bvar(1), bvar(0))),
                apps(f, app(h, bvar(1)), app(h, bvar(0))),
            )
            goal_ty = forall_(A, forall_(A, goal_inner, name="y"), name="x")
            motive = lam(A, forall_(A, goal_inner, name="y"), name="x")

            branches: list[Term] = []
            all_ok = True
            for c_idx, ar in enumerate(schema.arity_sig):
                x_vars = [f"x{i}" for i in range(ar)]
                ih_vars = [f"ih{i}" for i in range(ar)]
                ctor_term: SymTerm = ("ctor", c_idx, tuple(("var", xv) for xv in x_vars))

                try:
                    lhs_red = _reduce_hom_expr(("op", f_op.name, (ctor_term, ("var", "y"))), cmap, f_op, ops_by_name)
                    h_ctor = _reduce_hom_expr(ctor_term, cmap, f_op, ops_by_name)
                    rhs_red = _sym_reduce(("op", f_op.name, (h_ctor, ("var", "h_y"))), ops_by_name)
                except ValueError:
                    all_ok = False
                    break

                # Inside branch: x_0..x_{ar-1}, ih_0..ih_{ar-1}, y (total depth 2*ar + 1)
                var_to_ast: dict[str, Term] = {"h_y": app(h, bvar(0))}
                ih_list: list[tuple[SymTerm, SymTerm, Term]] = []
                for i, xv in enumerate(x_vars):
                    xi_bv = bvar(2 * ar - i)
                    var_to_ast[f"h_{xv}"] = app(h, xi_bv)
                    var_to_ast[f"hop_{xv}"] = app(h, apps(f, xi_bv, bvar(0)))
                    ih_lhs: SymTerm = ("var", f"hop_{xv}")
                    ih_rhs: SymTerm = ("op", f_op.name, (("var", f"h_{xv}"), ("var", "h_y")))
                    ih_list.append((ih_lhs, ih_rhs, app(bvar(ar - i), bvar(0))))

                br_pf = _prove_branch_eq_custom(
                    lhs_red,
                    rhs_red,
                    schema_dst=schema,
                    ops_dst=ops_by_name,
                    var_to_ast=var_to_ast,
                    ihs=ih_list,
                    proved_lemmas_dst=list(thms),
                )
                if br_pf is None:
                    all_ok = False
                    break

                br_term: Term = lam(A, br_pf, name="y")
                for i in range(ar - 1, -1, -1):
                    xi_bv_under_y = bvar(ar)
                    ih_ty = forall_(
                        A,
                        apps(
                            const(EQ_NAME, [1]),
                            A,
                            app(h, apps(f, xi_bv_under_y, bvar(0))),
                            apps(f, app(h, xi_bv_under_y), app(h, bvar(0))),
                        ),
                        name="y",
                    )
                    br_term = lam(ih_ty, br_term, name=ih_vars[i])
                for i in range(ar - 1, -1, -1):
                    br_term = lam(A, br_term, name=x_vars[i])
                branches.append(br_term)

            if not all_ok:
                continue

            thm_name = f"MG.Dyn.BEndo_{tag}_{tid:04d}"
            while db.get_declaration(thm_name) is not None:
                tid += 1
                thm_name = f"MG.Dyn.BEndo_{tag}_{tid:04d}"
            pf_val = lam(A, apps(const(schema.rec_name, [0]), motive, *branches, bvar(0)), name="x")
            res = client.check_decl(prove_decl(thm_name, goal_ty, pf_val), commit=True)
            if res.get("ok") and not res.get("used_axioms"):
                db.record_declaration(
                    "theorem",
                    thm_name,
                    goal_ty,
                    value_ast=pf_val,
                    used_axioms=[],
                    origin="search",
                    dependencies=[(schema.name, "type_uses")],
                )
                binary_endos.append(ConcreteTheorem(name=thm_name, type_ast=goal_ty, category="binary_endo"))
                tid += 1

    return {"unary_endos": unary_endos, "binary_endos": binary_endos}


def derive_relation_monotone_maps(
    client: KernelClient,
    db: KnowledgeDB,
    schemas_by_name: Mapping[str, InfiniteSchema],
    ops_by_name: Mapping[str, RecursiveOp],
    proved_binary_homs: Sequence[ProvedCrossEquation],
    *,
    start_tid: int = 1,
    max_theorems: int = 20,
) -> dict[str, Any]:
    """Define factor/reachability relations `R_f(x, y) := ∃ k : A, f x k = y`
    and derive zero-axiom F1 Lean-proved relation-preserving monotone map theorems
    `∀ x y : A, R_f x y -> R_g (h x) (h y)` from proved binary homomorphisms."""
    ensure_f1_eq_helpers(client, db)
    rel_synth = RelationSynthesizer()
    op_to_rel: dict[str, str] = {}

    def _get_or_define_rel(schema_name: str, op_name: str) -> str | None:
        if op_name in op_to_rel:
            return op_to_rel[op_name]
        spec = schemas_by_name.get(schema_name)
        op = ops_by_name.get(op_name)
        if spec is None or op is None:
            return None
        info = rel_synth.synthesize_factor_relation(client, db, spec, op)
        if info is None or info.get("used_axioms"):
            return None
        op_to_rel[op_name] = info["name"]
        return info["name"]

    proved: list[ConcreteTheorem] = []
    seen_sigs: set[tuple[str, str, str]] = set()
    tid = start_tid

    for eq in proved_binary_homs:
        if len(proved) >= max_theorems:
            break
        orient = _homomorphism_orientation(eq.lhs_gterm, eq.rhs_gterm)
        if orient is None:
            continue
        sig = (eq.map_name, eq.op_src, eq.op_dst)
        if sig in seen_sigs:
            continue
        seen_sigs.add(sig)

        rel_src = _get_or_define_rel(eq.src_schema, eq.op_src)
        rel_dst = _get_or_define_rel(eq.dst_schema, eq.op_dst)
        if rel_src is None or rel_dst is None:
            continue

        A = const(eq.src_schema)
        B = const(eq.dst_schema)
        f = const(eq.op_src)
        g = const(eq.op_dst)
        h = const(eq.map_name)
        R = const(rel_src)
        S = const(rel_dst)

        # Theorem type: ∀ (x y : A), R x y -> S (h x) (h y)
        # Inside x=1, y=0: R x y = apps(R, bvar(1), bvar(0))
        # Inside x=2, y=1, hr=0: S (h x) (h y) = apps(S, app(h, bvar(2)), app(h, bvar(1)))
        goal_ty = forall_(
            A,
            forall_(
                A,
                forall_(
                    apps(R, bvar(1), bvar(0)),
                    apps(S, app(h, bvar(2)), app(h, bvar(1))),
                    name="hr",
                ),
                name="y",
            ),
            name="x",
        )

        # Proof term inside (x=2, y=1, hr=0):
        pred_A = lam(A, apps(const(EQ_NAME, [1]), A, apps(f, bvar(3), bvar(0)), bvar(2)), name="k")
        motive = lam(
            apps(const(EXISTS_NAME, [1]), A, pred_A),
            apps(S, app(h, bvar(3)), app(h, bvar(2))),
            name="_ex",
        )
        # Inside minor (x=4, y=3, hr=2, k=1, heq=0):
        pred_B = lam(
            B,
            apps(const(EQ_NAME, [1]), B, apps(g, app(h, bvar(5)), bvar(0)), app(h, bvar(4))),
            name="m",
        )
        if orient.startswith("yx"):
            hom_xk = apps(const(eq.theorem_name), bvar(1), bvar(4))
        else:
            hom_xk = apps(const(eq.theorem_name), bvar(4), bvar(1))
        if eq.lhs_gterm[0] == "h":
            # hom_xk : h (f x k) = g (h x) (h k) -> need eq_symm
            step1 = apps(
                const(EQ_SYMM_NAME, [1]),
                B,
                app(h, apps(f, bvar(4), bvar(1))),
                apps(g, app(h, bvar(4)), app(h, bvar(1))),
                hom_xk,
            )
        else:
            # hom_xk : g (h x) (h k) = h (f x k)
            step1 = hom_xk
        step2 = apps(
            const(CONGR_ARG_NAME, [1, 1]),
            A,
            B,
            h,
            apps(f, bvar(4), bvar(1)),
            bvar(3),
            bvar(0),
        )
        eq_pf = apps(
            const(EQ_TRANS_NAME, [1]),
            B,
            apps(g, app(h, bvar(4)), app(h, bvar(1))),
            app(h, apps(f, bvar(4), bvar(1))),
            app(h, bvar(3)),
            step1,
            step2,
        )
        minor = lam(
            A,
            lam(
                apps(const(EQ_NAME, [1]), A, apps(f, bvar(3), bvar(0)), bvar(2)),
                apps(const(EXISTS_INTRO_NAME, [1]), B, pred_B, app(h, bvar(1)), eq_pf),
                name="heq",
            ),
            name="k",
        )
        pf_val = lam(
            A,
            lam(
                A,
                lam(
                    apps(R, bvar(1), bvar(0)),
                    apps(const(EXISTS_REC_NAME, [1]), A, pred_A, motive, minor, bvar(0)),
                    name="hr",
                ),
                name="y",
            ),
            name="x",
        )

        thm_name = f"MG.Dyn.Mono_{tid:04d}"
        while db.get_declaration(thm_name) is not None:
            tid += 1
            thm_name = f"MG.Dyn.Mono_{tid:04d}"
        res = client.check_decl(prove_decl(thm_name, goal_ty, pf_val), commit=True)
        if res.get("ok") and not res.get("used_axioms"):
            db.record_declaration(
                "theorem",
                thm_name,
                goal_ty,
                value_ast=pf_val,
                used_axioms=[],
                origin="search",
                dependencies=[(eq.theorem_name, "proof_uses"), (rel_src, "type_uses"), (rel_dst, "type_uses")],
            )
            proved.append(ConcreteTheorem(name=thm_name, type_ast=goal_ty, category="relation_monotone"))
            tid += 1

    return {"relations": op_to_rel, "theorems": proved}


def derive_two_op_homomorphisms(
    client: KernelClient,
    db: KnowledgeDB,
    unary_homs: Sequence[ConcreteTheorem],
    binary_homs: Sequence[ConcreteTheorem],
    *,
    start_tid: int = 1,
    max_theorems: int = 12,
) -> list[ConcreteTheorem]:
    """Combine a proved unary homomorphism and a proved binary homomorphism
    sharing the same `(A, B, h)` into a 2-op structure homomorphism via
    `MG.F1.And.intro`, enabling automatic 7-binder telescope inference."""
    sym_types = build_symbol_type_table(db)

    def _extract_map_consts(thm: ConcreteTheorem) -> set[str]:
        found: set[str] = set()

        def _walk(node: Term) -> None:
            if node["tag"] == "const" and node["name"] not in LOGICAL_CONSTS:
                found.add(node["name"])
            elif node["tag"] == "app":
                _walk(node["fn"])
                _walk(node["arg"])
            elif node["tag"] in ("lam", "forall"):
                _walk(node["binderType"])
                _walk(node["body"])

        _walk(thm.type_ast)
        # Keep only constants whose type is `A -> B` with `A != B`
        maps: set[str] = set()
        for cname in found:
            cty = sym_types.get(cname)
            if (
                cty is not None
                and cty.get("tag") == "forall"
                and cty["binderType"].get("tag") == "const"
                and cty["body"].get("tag") == "const"
                and cty["binderType"]["name"] != cty["body"]["name"]
            ):
                maps.add(cname)
        return maps

    u_by_map: dict[str, list[ConcreteTheorem]] = {}
    for uh in unary_homs:
        for mname in _extract_map_consts(uh):
            u_by_map.setdefault(mname, []).append(uh)

    b_by_map: dict[str, list[ConcreteTheorem]] = {}
    for bh in binary_homs:
        for mname in _extract_map_consts(bh):
            b_by_map.setdefault(mname, []).append(bh)

    proved: list[ConcreteTheorem] = []
    tid = start_tid
    for mname in sorted(set(u_by_map) & set(b_by_map)):
        for uh in u_by_map[mname]:
            for bh in b_by_map[mname]:
                if len(proved) >= max_theorems:
                    return proved
                goal_ty = apps(const(AND_NAME), uh.type_ast, bh.type_ast)
                pf_val = apps(const(AND_INTRO_NAME), uh.type_ast, bh.type_ast, const(uh.name), const(bh.name))
                thm_name = f"MG.Dyn.TwoOpHom_{tid:04d}"
                while db.get_declaration(thm_name) is not None:
                    tid += 1
                    thm_name = f"MG.Dyn.TwoOpHom_{tid:04d}"
                res = client.check_decl(prove_decl(thm_name, goal_ty, pf_val), commit=True)
                if res.get("ok") and not res.get("used_axioms"):
                    db.record_declaration(
                        "theorem",
                        thm_name,
                        goal_ty,
                        value_ast=pf_val,
                        used_axioms=[],
                        origin="search",
                        dependencies=[(uh.name, "proof_uses"), (bh.name, "proof_uses")],
                    )
                    proved.append(ConcreteTheorem(name=thm_name, type_ast=goal_ty, category="two_op_hom"))
                    tid += 1
                    break  # 1 paired 2-op hom per (map, unary_hom)
    return proved
