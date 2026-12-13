"""Phase 4 (v4.0-final) Cross-Grammar Diversity Study for Null Hypothesis 2 (H0-2).

Tests whether convergence to standard reference varieties in Reality-C is specific
to structural recursion (`T.rec.{1}` with `ih`), or changes under alternative
operator-generation grammar classes on the EXACT SAME infinite carriers:
  SCHEMAS_SIGS = [(0, 1), (0, 1, 1), (0, 1, 2), (0, 2)]

Grammar classes compared (all valid Lean 4 Foundation-1 definitions, zero axioms):
  - Grammar A (`structural_rec`):
      Standard structural recursion (`T.rec.{1}` where recursive branches use `ih_i`).
  - Grammar B (`non_recursive_case`):
      Shallow pattern-matching / non-recursive constructor dispatch (`T.rec.{1}`
      ignoring all recursive hypotheses `ih_i`: depth-1 case-splits, predecessor-like
      unwrappers, constructor-swaps, conditional selectors).
  - Grammar C (`nested_composed_rec`):
      Composed / iterated recursive operations built over a small base pool of
      structural-recursive ops: both nested primitive recursion (`h(c_k(x)) = f(ih, ...)`
      calling base ops inside `T.rec.{1}` branches) and outer composed / swapped-arg /
      diagonal-composed operations (`h(x, y) = f(g(x, y), x)` or `f(x, g(y, x))` etc.,
      expressed via `T.rec.{1}` so generic β/ι reduction + structural induction apply).

For each grammar class, runs equational discovery + Lean F1 proving + 1-op
`TheoryBundler` + `AbstractTheoryProver` + independent `lean` CLI verification +
offline 3-state reference-variety entailment audit (`audit_db_non_reducibility`).

Outputs:
  - runs/v40_cross_grammar/summary.json
  - runs/v40_cross_grammar/report.md
"""
from __future__ import annotations

from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.abstract_prover import AbstractTheoryProver
from engine.ast_types import arrow, const, define_decl
from engine.infinite_inductive import (
    InfiniteSchema,
    ProvedEquation,
    RecursiveOp,
    SymTerm,
    _build_recursor_op_ast,
    _enumerate_branch_terms,
    _sym_reduce,
    declare_infinite_schema,
    discover_infinite_theorems,
    enumerate_closed_samples,
)
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from engine.theory_bundler import TheoryBundler
from evaluator.novelty_pareto import audit_db_non_reducibility

SCHEMAS_SIGS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 1, 1),
    (0, 1, 2),
    (0, 2),
]

GRAMMARS: list[str] = [
    "structural_rec",
    "non_recursive_case",
    "nested_composed_rec",
]


def _has_ih(term: SymTerm, c_ar: int) -> bool:
    s = str(term)
    return any(f"ih{i}" in s for i in range(c_ar))


def _sym_size(term: SymTerm) -> int:
    if term[0] == "var":
        return 1
    return 1 + sum(_sym_size(a) for a in term[2])


def synthesize_structural_rec_ops(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    *,
    max_unary: int = 4,
    max_binary: int = 4,
    start_op_id: int = 1,
) -> list[RecursiveOp]:
    """Grammar A: Standard structural recursion (T.rec.{1} using ih_i)."""
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    T = const(schema.name)
    discovered: list[RecursiveOp] = []
    seen_unary_sigs: set[tuple[SymTerm, ...]] = {tuple(samples)}
    seen_binary_sigs: set[tuple[SymTerm, ...]] = {
        tuple(x for x in samples for _ in samples),
        tuple(y for _ in samples for y in samples),
    }
    next_id = start_op_id

    # Unary recursive ops
    unary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = _enumerate_branch_terms(schema, [], max_size=2)
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            opts = [t for t in opts if _has_ih(t, c_ar)][:12]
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

    # Binary recursive ops
    binary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = [("var", "y")] + _enumerate_branch_terms(schema, [], max_size=1)
        else:
            vnames = [f"ih{i}" for i in range(c_ar)] + ["y"] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            opts = [t for t in opts if _has_ih(t, c_ar)][:16]
        binary_branch_opts.append(opts[:10])

    b_count = 0
    for combo in product(*binary_branch_opts):
        if b_count >= max_binary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 2, combo, const(tmp_name))
        sig = tuple(_sym_reduce(("op", tmp_name, (x, y)), {tmp_name: tmp_op}) for x in samples for y in samples)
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


def synthesize_non_recursive_case_ops(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    *,
    max_unary: int = 4,
    max_binary: int = 4,
    start_op_id: int = 1,
) -> list[RecursiveOp]:
    """Grammar B: Shallow pattern-matching / non-recursive constructor dispatch.

    Uses `T.rec.{1}` strictly WITHOUT referencing any recursive hypothesis `ih_i`.
    Produces depth-1 case-splits, predecessor-like unwrappers, constructor-swaps,
    and conditional selectors — all valid Lean F1 definitions with zero axioms.
    """
    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    T = const(schema.name)
    discovered: list[RecursiveOp] = []
    seen_unary_sigs: set[tuple[SymTerm, ...]] = {tuple(samples)}  # exclude identity
    seen_binary_sigs: set[tuple[SymTerm, ...]] = {
        tuple(x for x in samples for _ in samples),  # exclude proj1
        tuple(y for _ in samples for y in samples),  # exclude proj2
    }
    next_id = start_op_id

    # --- 1. Non-recursive unary ops: T -> T (no ih_i allowed) ---
    unary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = _enumerate_branch_terms(schema, [], max_size=2)
        else:
            vnames = [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
            # Strictly exclude any ih (already absent from vnames)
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

    # --- 2. Non-recursive binary ops: T -> T -> T (case-split on arg 0, no ih_i) ---
    binary_branch_opts: list[list[SymTerm]] = []
    for c_ar in schema.arity_sig:
        if c_ar == 0:
            opts = [("var", "y")] + _enumerate_branch_terms(schema, [], max_size=2)
        else:
            vnames = ["y"] + [f"x{i}" for i in range(c_ar)]
            opts = _enumerate_branch_terms(schema, vnames, max_size=c_ar + 1)
        binary_branch_opts.append(opts[:8])

    b_count = 0
    for combo in product(*binary_branch_opts):
        if b_count >= max_binary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 2, combo, const(tmp_name))
        sig = tuple(_sym_reduce(("op", tmp_name, (x, y)), {tmp_name: tmp_op}) for x in samples for y in samples)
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


def synthesize_nested_composed_rec_ops(
    client: KernelClient,
    db: KnowledgeDB,
    schema: InfiniteSchema,
    *,
    max_unary: int = 4,
    max_binary: int = 4,
    start_op_id: int = 1,
) -> tuple[list[RecursiveOp], list[RecursiveOp]]:
    """Grammar C: Nested / composed recursive operations built atop base ops.

    Step 1: Synthesize a small base pool (2 unary + 2 binary) of structural recursive ops.
    Step 2: Synthesize new unary & binary ops whose `T.rec.{1}` branches invoke the
            base ops (nested primitive recursion like `h(c_k(x), y) = f(ih, y)` or
            `f(ih, x)` and composed-branch forms like `h(c_k(x), y) = f(g(c_k(x), y), c_k(x))`).

    Returns `(base_ops, composed_ops)` so all ops are available for reduction while
    tracking which ops belong to the nested/composed layer.
    """
    base_ops = synthesize_structural_rec_ops(
        client, db, schema, max_unary=2, max_binary=2, start_op_id=start_op_id
    )
    next_id = start_op_id + len(base_ops)
    base_unary = [op for op in base_ops if op.arity == 1]
    base_binary = [op for op in base_ops if op.arity == 2]

    samples = enumerate_closed_samples(schema, max_depth=2, max_samples=6)
    T = const(schema.name)
    ops_map: dict[str, RecursiveOp] = {op.name: op for op in base_ops}

    seen_unary_sigs: set[tuple[SymTerm, ...]] = {tuple(samples)}
    for op in base_unary:
        seen_unary_sigs.add(tuple(_sym_reduce(("op", op.name, (s,)), ops_map) for s in samples))

    seen_binary_sigs: set[tuple[SymTerm, ...]] = {
        tuple(x for x in samples for _ in samples),
        tuple(y for _ in samples for y in samples),
    }
    for op in base_binary:
        seen_binary_sigs.add(
            tuple(_sym_reduce(("op", op.name, (x, y)), ops_map) for x in samples for y in samples)
        )

    composed: list[RecursiveOp] = []
    c0_idx = next(i for i, a in enumerate(schema.arity_sig) if a == 0)
    c0_term: SymTerm = ("ctor", c0_idx, ())

    # --- 1. Nested / composed unary ops ---
    # Direct diagonal / composed unary: u(x) = f(x, x), u1(u2(x)), and linear iterated unary
    unary_candidates: list[tuple[SymTerm, ...]] = []
    for f in base_binary:
        # h(c_k(x0..)) = f(c_k(x0..), c_k(x0..)) (diagonalization)
        combo_diag: list[SymTerm] = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            ck: SymTerm = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
            combo_diag.append(("op", f.name, (ck, ck)))
        unary_candidates.append(tuple(combo_diag))

    for u1 in base_unary:
        # Iterated unary: h(c0) = c0, h(c_k(x)) = u1(ih0)
        combo_iter: list[SymTerm] = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            if c_ar == 0:
                combo_iter.append(c0_term)
            else:
                combo_iter.append(("op", u1.name, (("var", "ih0"),)))
        unary_candidates.append(tuple(combo_iter))
        for u2 in base_unary:
            # Composition: h(x) = u1(u2(x)) via T.rec
            combo_comp: list[SymTerm] = []
            for c_idx, c_ar in enumerate(schema.arity_sig):
                ck = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
                combo_comp.append(("op", u1.name, (("op", u2.name, (ck,)),)))
            unary_candidates.append(tuple(combo_comp))

    u_count = 0
    for combo in unary_candidates:
        if u_count >= max_unary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 1, combo, const(tmp_name))
        local_map = dict(ops_map)
        local_map[tmp_name] = tmp_op
        sig = tuple(_sym_reduce(("op", tmp_name, (s,)), local_map, fuel=48) for s in samples)
        if max(_sym_size(s) for s in sig) > 20:
            continue
        if len(set(sig)) <= 1 or sig in seen_unary_sigs:
            continue
        val_ast = _build_recursor_op_ast(schema, 1, combo)
        ty = arrow(T, T)
        res = client.check_decl(define_decl(tmp_name, ty, val_ast), commit=True)
        if not res.get("ok") or res.get("used_axioms"):
            continue
        db.record_declaration("def", tmp_name, ty, value_ast=val_ast, used_axioms=[], origin="search")
        seen_unary_sigs.add(sig)
        op_obj = RecursiveOp(tmp_name, schema.name, 1, combo, val_ast)
        composed.append(op_obj)
        ops_map[tmp_name] = op_obj
        next_id += 1
        u_count += 1

    # --- 2. Nested / composed binary ops ---
    binary_candidates: list[tuple[SymTerm, ...]] = []
    # (a) Composed binary: h(x, y) = f(g(x, y), x), f(x, g(y, x)), and swapped f(y, x)
    for f in base_binary:
        for g in base_binary:
            combo_fgx: list[SymTerm] = []
            combo_xfgy: list[SymTerm] = []
            for c_idx, c_ar in enumerate(schema.arity_sig):
                ck = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
                combo_fgx.append(("op", f.name, (("op", g.name, (ck, ("var", "y"))), ck)))
                combo_xfgy.append(("op", f.name, (ck, ("op", g.name, (("var", "y"), ck)))))
            binary_candidates.append(tuple(combo_fgx))
            binary_candidates.append(tuple(combo_xfgy))

        # Swapped-arg: h(x, y) = f(y, x)
        combo_swap: list[SymTerm] = []
        for c_idx, c_ar in enumerate(schema.arity_sig):
            ck = ("ctor", c_idx, tuple(("var", f"x{i}") for i in range(c_ar)))
            combo_swap.append(("op", f.name, (("var", "y"), ck)))
        binary_candidates.append(tuple(combo_swap))

    # (b) Linear nested primitive recursion: h(c0, y) = base, h(c_k(x), y) = f(ih0, y) or f(y, ih0)
    for f in base_binary:
        for base_b in (c0_term, ("var", "y")):
            for rhs_kind in ("ih_y", "y_ih"):
                combo_b: list[SymTerm] = []
                for c_idx, c_ar in enumerate(schema.arity_sig):
                    if c_ar == 0:
                        combo_b.append(base_b)
                    elif rhs_kind == "ih_y":
                        combo_b.append(("op", f.name, (("var", "ih0"), ("var", "y"))))
                    else:
                        combo_b.append(("op", f.name, (("var", "y"), ("var", "ih0"))))
                binary_candidates.append(tuple(combo_b))

    b_count = 0
    for combo in binary_candidates:
        if b_count >= max_binary:
            break
        tmp_name = f"MG.Op.{next_id:04d}"
        tmp_op = RecursiveOp(tmp_name, schema.name, 2, combo, const(tmp_name))
        local_map = dict(ops_map)
        local_map[tmp_name] = tmp_op
        sig = tuple(
            _sym_reduce(("op", tmp_name, (x, y)), local_map, fuel=48)
            for x in samples
            for y in samples
        )
        if max(_sym_size(s) for s in sig) > 20:
            continue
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
        op_obj = RecursiveOp(tmp_name, schema.name, 2, combo, val_ast)
        composed.append(op_obj)
        ops_map[tmp_name] = op_obj
        next_id += 1
        b_count += 1

    return base_ops, composed


def run_one_grammar(
    grammar_name: str,
    out_dir: Path,
    *,
    max_unary: int = 4,
    max_binary: int = 4,
    max_bundles: int = 8,
    max_internal_theorems: int = 4,
    verify_cli: bool = True,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "knowledge.db"
    if db_path.exists():
        db_path.unlink()

    t0 = time.perf_counter()
    all_ops: list[RecursiveOp] = []
    target_ops: list[RecursiveOp] = []
    all_theorems: list[ProvedEquation] = []
    total_proposals = 0
    theory_reports: list[dict[str, Any]] = []

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run(
            f"v40_cross_grammar_{grammar_name}",
            "F1",
            classical_axioms=[],
            seed=0,
            reward_weights={},
            lean_version="4.24.0",
        )
        ensure_f1_eq_helpers(client, db)
        db._conn.execute(
            "UPDATE declarations SET origin = 'foundation' WHERE name LIKE 'MG.H.%' OR name LIKE 'MG.Helper.%'"
        )
        db._conn.commit()

        next_op_id = 1
        next_thm_id = 1
        for idx, sig in enumerate(SCHEMAS_SIGS, start=1):
            t_name = f"MG.Type.{idx:04d}"
            schema = declare_infinite_schema(client, db, name=t_name, arity_sig=sig)
            if grammar_name == "structural_rec":
                ops = synthesize_structural_rec_ops(
                    client, db, schema, max_unary=max_unary, max_binary=max_binary, start_op_id=next_op_id
                )
                schema_all_ops = ops
                schema_target_ops = ops
            elif grammar_name == "non_recursive_case":
                ops = synthesize_non_recursive_case_ops(
                    client, db, schema, max_unary=max_unary, max_binary=max_binary, start_op_id=next_op_id
                )
                schema_all_ops = ops
                schema_target_ops = ops
            elif grammar_name == "nested_composed_rec":
                base_ops, comp_ops = synthesize_nested_composed_rec_ops(
                    client, db, schema, max_unary=3, max_binary=3, start_op_id=next_op_id
                )
                schema_all_ops = base_ops + comp_ops
                schema_target_ops = comp_ops
            else:
                raise ValueError(f"Unknown grammar: {grammar_name}")

            next_op_id += len(schema_all_ops)
            all_ops.extend(schema_all_ops)
            target_ops.extend(schema_target_ops)

            thms, num_props = discover_infinite_theorems(
                client,
                db,
                schema,
                schema_all_ops,
                max_rounds=3,
                start_thm_id=next_thm_id,
                allow_induction=True,
                allow_lemma_reuse=True,
                allow_auto_lemmas=True,
                allow_generalization=True,
            )
            next_thm_id += len(thms)
            total_proposals += num_props
            all_theorems.extend(thms)

        bundler = TheoryBundler(structural_only=True, drop_unused_var_laws=True, include_multi_op=False)
        bundles = bundler.discover_bundles(client, db, max_bundles=max_bundles)
        prover = AbstractTheoryProver()
        for theory in bundles:
            theory_reports.append(
                prover.explore_theory(client, db, theory, max_theorems=max_internal_theorems)
            )

        all_decls = db.list_declarations()
        any_axioms = any(d["used_axioms"] for d in all_decls)
        exp = client.export_lean()
        assert exp.get("ok"), exp
        lean_src = exp["source"]
        (out_dir / "exported.lean").write_text(lean_src, encoding="utf-8")

    cli_ok, cli_out = (
        verify_lean_file_cli(lean_src, DEFAULT_LEAN_BACKEND_DIR.resolve())
        if verify_cli
        else (None, "not_run")
    )
    elapsed = round(time.perf_counter() - t0, 3)

    audit_recs = audit_db_non_reducibility(db_path)
    provably_entailed = [r for r in audit_recs if r["entailment_status"] == "provably_entailed"]
    not_entailed = [
        r for r in audit_recs if r["entailment_status"] == "not_entailed_by_tested_reference_varieties"
    ]
    undetermined = [r for r in audit_recs if r["entailment_status"] == "undetermined"]
    eval_errors = [r for r in audit_recs if r["entailment_status"] == "evaluation_error"]

    variety_counts: Counter[str] = Counter()
    for r in provably_entailed:
        for v in r["provably_entailed_by"]:
            variety_counts[v] += 1

    num_auto_lemmas = sum(1 for t in all_theorems if t.method == "auto_subgoal_lemma")
    num_proved_proposals = len(all_theorems) - num_auto_lemmas

    return {
        "grammar": grammar_name,
        "elapsed_sec": elapsed,
        "num_total_ops": len(all_ops),
        "num_target_ops": len(target_ops),
        "num_target_unary": sum(1 for o in target_ops if o.arity == 1),
        "num_target_binary": sum(1 for o in target_ops if o.arity == 2),
        "num_proposals": total_proposals,
        "num_proved_proposals": num_proved_proposals,
        "num_auto_lemmas": num_auto_lemmas,
        "num_infinite_theorems": len(all_theorems),
        "num_bundles": len(bundles),
        "num_internal_theorems": sum(r.get("proved", 0) for r in theory_reports),
        "audit_total_bundles": len(audit_recs),
        "provably_entailed_count": len(provably_entailed),
        "not_entailed_count": len(not_entailed),
        "undetermined_count": len(undetermined),
        "eval_error_count": len(eval_errors),
        "entailed_fraction": round(len(provably_entailed) / max(1, len(audit_recs)), 4),
        "variety_counts": dict(sorted(variety_counts.items())),
        "any_axioms": any_axioms,
        "cli_verified": cli_ok,
        "cli_error": cli_out if cli_ok is False else "",
        "bundles": [
            {
                "theory": r["theory"],
                "arity": r.get("arity"),
                "num_laws": r["num_laws"],
                "matched_standard_laws": r.get("matched_standard_laws", []),
                "novel_laws": r.get("novel_laws", 0),
                "entailment_status": r["entailment_status"],
                "provably_entailed_by": r["provably_entailed_by"],
                "undetermined_in_varieties": r.get("undetermined_in_varieties", []),
                "formula": r.get("formula", ""),
            }
            for r in audit_recs
        ],
    }


def main() -> None:
    out_root = ROOT / "runs" / "v40_cross_grammar"
    out_root.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()

    results: list[dict[str, Any]] = []
    for g in GRAMMARS:
        print(f"[v4.0 Cross-Grammar] Running grammar={g}...", flush=True)
        res = run_one_grammar(g, out_root / g, verify_cli=True)
        results.append(res)
        print(
            f"  -> ops={res['num_target_ops']} (total={res['num_total_ops']}) "
            f"thms={res['num_infinite_theorems']} bundles={res['num_bundles']} "
            f"entailed={res['provably_entailed_count']}/{res['audit_total_bundles']} "
            f"not_entailed={res['not_entailed_count']} varieties={res['variety_counts']} "
            f"CLI={res['cli_verified']} ({res['elapsed_sec']}s)",
            flush=True,
        )

    total_elapsed = round(time.perf_counter() - t_start, 2)
    any_axioms_global = any(r["any_axioms"] for r in results)
    cli_all_passed = all(r["cli_verified"] is True for r in results)

    summary = {
        "experiment": "v40_cross_grammar",
        "schemas": [list(s) for s in SCHEMAS_SIGS],
        "foundation": "F1 (zero Nat, zero axioms)",
        "total_elapsed_sec": total_elapsed,
        "any_axioms": any_axioms_global,
        "cli_all_passed": cli_all_passed,
        "grammars": results,
    }
    (out_root / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    lines = [
        "# Phase 4 (v4.0-final) Cross-Grammar Diversity Study (H0-2)",
        "",
        f"- **Carriers**: `{SCHEMAS_SIGS}` (exact same 4 infinite inductive types across all grammars)",
        f"- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)",
        f"- **Verification**: `any_axioms = {any_axioms_global}`, `cli_all_passed = {cli_all_passed}`",
        f"- **Total Wall Time**: `{total_elapsed}s`",
        "",
        "## Cross-Grammar Comparison",
        "",
        "| Grammar | Target Ops (U/B) | Proposals | Proved Thms | Auto-Lemmas | 1-Op Bundles | Provably Entailed | Not Entailed | Varieties Entailed | CLI | Time (s) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|",
    ]
    for r in results:
        vstr = ", ".join(f"{k}:{v}" for k, v in r["variety_counts"].items()) or "none"
        lines.append(
            f"| `{r['grammar']}` | {r['num_target_ops']} ({r['num_target_unary']}/{r['num_target_binary']}) "
            f"| {r['num_proposals']} | {r['num_infinite_theorems']} | {r['num_auto_lemmas']} "
            f"| {r['num_bundles']} | {r['provably_entailed_count']}/{r['audit_total_bundles']} "
            f"| {r['not_entailed_count']} | {vstr} | {'PASS' if r['cli_verified'] else 'FAIL'} | {r['elapsed_sec']:.2f} |"
        )

    lines.extend(["", "## Discovered Bundles by Grammar", ""])
    for r in results:
        lines.append(f"### `{r['grammar']}`")
        if not r["bundles"]:
            lines.append("- *(No 1-op bundles discovered)*")
        for b in r["bundles"]:
            lines.append(
                f"- **`{b['theory']}`** (arity={b['arity']}, laws={b['num_laws']}, matched_std={b['matched_standard_laws']}, novel={b['novel_laws']}): "
                f"status=`{b['entailment_status']}`, entailed_by=`{b['provably_entailed_by']}`"
            )
            if b.get("formula"):
                lines.append(f"  - `{b['formula']}`")
        lines.append("")

    (out_root / "report.md").write_text("\n".join(lines), encoding="utf-8")
    print(f"[v4.0 Cross-Grammar] Done in {total_elapsed}s. Saved to {out_root}", flush=True)


if __name__ == "__main__":
    main()
