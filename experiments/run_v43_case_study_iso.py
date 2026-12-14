r"""MathGenesis v4.3 Phase B Case Study:
Zero-Axiom Lean 4 Formal Proof of the Infinite Quotient Monoid Isomorphism
  (BinTree / ~_phi, f_bar)  ≅  (Nat, +, 0)
discovered autonomously on MG.T004 (0, 2) non-associative binary op MG.Op.0403.

All theorems are proved in prelude-only Foundation-1 (used_axioms == []) and
independently verified by the external `lean` CLI.

Usage:
  uv run python experiments/run_v43_case_study_iso.py --out-dir runs/v43_case_study_iso
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import Term, app, apps, arrow, bvar, const, define_decl, forall_, lam, prove_decl
from engine.concept_invention import detect_behavioral_partition, formalize_and_prove_concept
from engine.infinite_inductive import (
    _build_eq_goal_ast,
    _build_recursor_op_ast,
    declare_infinite_schema,
    discover_infinite_theorems,
    prove_equation_by_induction,
    synthesize_grammar_ops,
)
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.quotient_algebra import discover_quotient_algebra
from engine.relation_engine import ensure_f1_eq_helpers
from engine.search import CONGR_ARG_NAME, EQ_NAME, EQ_REFL_NAME, EQ_SYMM_NAME, EQ_TRANS_NAME


def _eq(ty: Term, a: Term, b: Term) -> Term:
    return apps(const(EQ_NAME, [1]), ty, a, b)


def _refl(ty: Term, a: Term) -> Term:
    return apps(const(EQ_REFL_NAME, [1]), ty, a)


def _congr(ty_a: Term, ty_b: Term, fn: Term, a: Term, b: Term, pf: Term) -> Term:
    return apps(const(CONGR_ARG_NAME, [1, 1]), ty_a, ty_b, fn, a, b, pf)


def _trans(ty: Term, a: Term, b: Term, c: Term, p1: Term, p2: Term) -> Term:
    return apps(const(EQ_TRANS_NAME, [1]), ty, a, b, c, p1, p2)


def _symm(ty: Term, a: Term, b: Term, pf: Term) -> Term:
    return apps(const(EQ_SYMM_NAME, [1]), ty, a, b, pf)


def run_case_study(out_dir: Path = Path("runs/v43_case_study_iso")) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    db_path = out_dir / "case_study_iso.db"
    if db_path.exists():
        db_path.unlink()

    t0 = time.perf_counter()
    proved_theorems: list[dict[str, Any]] = []

    with KnowledgeDB(db_path) as db, KernelClient() as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("v43_case_study_iso", "F1", classical_axioms=[], seed=43, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        # 1. Declare Nat = (0, 1) and BinTree = (0, 2)
        nat_schema = declare_infinite_schema(client, db, name="MG.Nat", arity_sig=(0, 1))
        tree_schema = declare_infinite_schema(client, db, name="MG.BinTree", arity_sig=(0, 2))

        NatT = const(nat_schema.name)
        TreeT = const(tree_schema.name)
        Z = const(nat_schema.ctor_names[0])
        S = const(nat_schema.ctor_names[1])
        Leaf = const(tree_schema.ctor_names[0])
        Node = const(tree_schema.ctor_names[1])

        # Define standard Nat addition: add Z y = y; add (S x) y = S (add x y)
        add_name = "MG.Nat.add"
        add_ty = arrow(NatT, arrow(NatT, NatT))
        add_val = _build_recursor_op_ast(nat_schema, 2, (("var", "y"), ("ctor", 1, (("var", "ih0"),))))
        res = client.check_decl(define_decl(add_name, add_ty, add_val), commit=True)
        assert res.get("ok") and not res.get("used_axioms"), res
        db.record_declaration("def", add_name, add_ty, value_ast=add_val, used_axioms=[], origin="search")

        # 2. Autonomously synthesize ops on BinTree and locate the non-associative left-spine op
        tree_ops = synthesize_grammar_ops(client, db, tree_schema, max_unary=1, max_binary=8)
        tree_lemmas, _ = discover_infinite_theorems(client, db, tree_schema, tree_ops)
        target_branches = (("var", "y"), ("ctor", 1, (("var", "ih0"), ("var", "y"))))
        raw_op = next(o for o in tree_ops if o.arity == 2 and o.branch_templates == target_branches)

        # 3. Autonomously discover concept (phi = left-spine comb) and quotient algebra (f_bar)
        part_l = detect_behavioral_partition(tree_schema, raw_op, side="left", max_depth=3, max_samples=12)
        assert part_l.triggered is True
        concept = formalize_and_prove_concept(client, db, tree_schema, raw_op, part_l, concept_id=1)
        assert concept is not None
        qa = discover_quotient_algebra(
            client,
            db,
            concept,
            quot_id=1,
            baseline_lemmas=tree_lemmas,
            extra_ops={o.name: o for o in tree_ops},
            certify_refutations=True,
            certify_degeneracy=True,
        )
        assert qa.classification == "two_sided_quotient_algebra"
        assert qa.degeneracy_certification["is_certified_non_degenerate"] is True
        assert "assoc" in qa.elevated_law_kinds

        phi_c = const(qa.phi.name)
        fbar_c = const(qa.f_bar_name)
        add_c = const(add_name)

        # 4. Define the explicit isomorphism maps:
        #    toNat : BinTree -> Nat   (Leaf => Z, Node l r => S (toNat l))
        #    fromNat : Nat -> BinTree (Z => Leaf, S n => Node (fromNat n) Leaf)
        to_nat_name = "MG.Iso.toNat"
        to_nat_ty = arrow(TreeT, NatT)
        to_nat_val = lam(
            TreeT,
            apps(
                const(f"{tree_schema.name}.rec", [1]),
                lam(TreeT, NatT, name="t"),
                Z,
                lam(
                    TreeT,
                    lam(
                        TreeT,
                        lam(NatT, lam(NatT, app(S, bvar(1)), name="ih_r"), name="ih_l"),
                        name="r",
                    ),
                    name="l",
                ),
                bvar(0),
            ),
            name="x",
        )
        res = client.check_decl(define_decl(to_nat_name, to_nat_ty, to_nat_val), commit=True)
        assert res.get("ok") and not res.get("used_axioms"), res
        db.record_declaration("def", to_nat_name, to_nat_ty, value_ast=to_nat_val, used_axioms=[], origin="abstraction")

        from_nat_name = "MG.Iso.fromNat"
        from_nat_ty = arrow(NatT, TreeT)
        from_nat_val = lam(
            NatT,
            apps(
                const(f"{nat_schema.name}.rec", [1]),
                lam(NatT, TreeT, name="n"),
                Leaf,
                lam(NatT, lam(TreeT, apps(Node, bvar(0), Leaf), name="ih"), name="k"),
                bvar(0),
            ),
            name="n",
        )
        res = client.check_decl(define_decl(from_nat_name, from_nat_ty, from_nat_val), commit=True)
        assert res.get("ok") and not res.get("used_axioms"), res
        db.record_declaration("def", from_nat_name, from_nat_ty, value_ast=from_nat_val, used_axioms=[], origin="abstraction")

        toNat = const(to_nat_name)
        fromNat = const(from_nat_name)

        def _commit_thm(name: str, goal: Term, proof: Term, desc: str) -> None:
            r = client.check_decl(prove_decl(name, goal, proof), commit=True)
            assert r.get("ok") and not r.get("used_axioms"), f"{name} failed: {r}"
            db.record_declaration("theorem", name, goal, value_ast=proof, used_axioms=[], origin="abstraction")
            proved_theorems.append({"name": name, "description": desc, "used_axioms": []})

        # Theorem 1: toNat_fromNat : ∀ n : Nat, toNat (fromNat n) = n
        g_tf = forall_(NatT, _eq(NatT, app(toNat, app(fromNat, bvar(0))), bvar(0)), name="n")
        motive_tf = lam(NatT, _eq(NatT, app(toNat, app(fromNat, bvar(0))), bvar(0)), name="n")
        pf_tf = lam(
            NatT,
            apps(
                const(f"{nat_schema.name}.rec", [0]),
                motive_tf,
                _refl(NatT, Z),
                lam(
                    NatT,
                    lam(
                        _eq(NatT, app(toNat, app(fromNat, bvar(0))), bvar(0)),
                        _congr(NatT, NatT, S, app(toNat, app(fromNat, bvar(1))), bvar(1), bvar(0)),
                        name="ih",
                    ),
                    name="k",
                ),
                bvar(0),
            ),
            name="n",
        )
        _commit_thm("MG.Iso.toNat_fromNat", g_tf, pf_tf, "∀ n : Nat, toNat (fromNat n) = n (surjectivity / right inverse)")

        # Theorem 2: fromNat_toNat : ∀ t : BinTree, fromNat (toNat t) = phi t
        g_ft = forall_(TreeT, _eq(TreeT, app(fromNat, app(toNat, bvar(0))), app(phi_c, bvar(0))), name="t")
        motive_ft = lam(TreeT, _eq(TreeT, app(fromNat, app(toNat, bvar(0))), app(phi_c, bvar(0))), name="t")
        node_leaf_fn = lam(TreeT, apps(Node, bvar(0), Leaf), name="u")
        pf_ft = lam(
            TreeT,
            apps(
                const(f"{tree_schema.name}.rec", [0]),
                motive_ft,
                _refl(TreeT, Leaf),
                lam(
                    TreeT,
                    lam(
                        TreeT,
                        lam(
                            _eq(TreeT, app(fromNat, app(toNat, bvar(1))), app(phi_c, bvar(1))),
                            lam(
                                _eq(TreeT, app(fromNat, app(toNat, bvar(1))), app(phi_c, bvar(1))),
                                _congr(
                                    TreeT,
                                    TreeT,
                                    node_leaf_fn,
                                    app(fromNat, app(toNat, bvar(3))),
                                    app(phi_c, bvar(3)),
                                    bvar(1),
                                ),
                                name="ih_r",
                            ),
                            name="ih_l",
                        ),
                        name="r",
                    ),
                    name="l",
                ),
                bvar(0),
            ),
            name="t",
        )
        _commit_thm("MG.Iso.fromNat_toNat", g_ft, pf_ft, "∀ t : BinTree, fromNat (toNat t) = phi t (bijection on quotient Im(phi))")

        # Theorem 3: toNat_phi : ∀ t : BinTree, toNat (phi t) = toNat t
        g_tp = forall_(TreeT, _eq(NatT, app(toNat, app(phi_c, bvar(0))), app(toNat, bvar(0))), name="t")
        motive_tp = lam(TreeT, _eq(NatT, app(toNat, app(phi_c, bvar(0))), app(toNat, bvar(0))), name="t")
        pf_tp = lam(
            TreeT,
            apps(
                const(f"{tree_schema.name}.rec", [0]),
                motive_tp,
                _refl(NatT, Z),
                lam(
                    TreeT,
                    lam(
                        TreeT,
                        lam(
                            _eq(NatT, app(toNat, app(phi_c, bvar(1))), app(toNat, bvar(1))),
                            lam(
                                _eq(NatT, app(toNat, app(phi_c, bvar(1))), app(toNat, bvar(1))),
                                _congr(
                                    NatT,
                                    NatT,
                                    S,
                                    app(toNat, app(phi_c, bvar(3))),
                                    app(toNat, bvar(3)),
                                    bvar(1),
                                ),
                                name="ih_r",
                            ),
                            name="ih_l",
                        ),
                        name="r",
                    ),
                    name="l",
                ),
                bvar(0),
            ),
            name="t",
        )
        _commit_thm("MG.Iso.toNat_phi", g_tp, pf_tp, "∀ t : BinTree, toNat (phi t) = toNat t (well-defined on quotient)")

        # Theorem 4: toNat_hom : ∀ x y : BinTree, toNat (f_bar x y) = add (toNat x) (toNat y)
        # Proof by induction on x:
        #   Base (x = Leaf): toNat (phi (f Leaf y)) = toNat (phi y) = toNat y = add Z (toNat y)  [via toNat_phi y]
        #   Step (x = Node l r): toNat (phi (Node (f l y) y)) = S (toNat (phi (f l y))) = S (add (toNat l) (toNat y))
        g_hom = forall_(
            TreeT,
            forall_(
                TreeT,
                _eq(NatT, app(toNat, apps(fbar_c, bvar(1), bvar(0))), apps(add_c, app(toNat, bvar(1)), app(toNat, bvar(0)))),
                name="y",
            ),
            name="x",
        )
        # Inside (fun x y => BinTree.rec (fun u => Eq (toNat (f_bar u y)) (add (toNat u) (toNat y))) ... x):
        # y is bvar(0) outside rec; inside motive u is bvar(0), y is bvar(1)
        motive_hom = lam(
            TreeT,
            _eq(NatT, app(toNat, apps(fbar_c, bvar(0), bvar(1))), apps(add_c, app(toNat, bvar(0)), app(toNat, bvar(1)))),
            name="u",
        )
        pf_hom = lam(
            TreeT,
            lam(
                TreeT,
                apps(
                    const(f"{tree_schema.name}.rec", [0]),
                    motive_hom,
                    # base: toNat (phi y) = toNat y
                    app(const("MG.Iso.toNat_phi"), bvar(0)),
                    # step: l=bvar(3), r=bvar(2), ih_l=bvar(1), ih_r=bvar(0), y=bvar(4)
                    lam(
                        TreeT,
                        lam(
                            TreeT,
                            lam(
                                _eq(
                                    NatT,
                                    app(toNat, apps(fbar_c, bvar(1), bvar(2))),
                                    apps(add_c, app(toNat, bvar(1)), app(toNat, bvar(2))),
                                ),
                                lam(
                                    _eq(
                                        NatT,
                                        app(toNat, apps(fbar_c, bvar(1), bvar(3))),
                                        apps(add_c, app(toNat, bvar(1)), app(toNat, bvar(3))),
                                    ),
                                    _congr(
                                        NatT,
                                        NatT,
                                        S,
                                        app(toNat, apps(fbar_c, bvar(3), bvar(4))),
                                        apps(add_c, app(toNat, bvar(3)), app(toNat, bvar(4))),
                                        bvar(1),
                                    ),
                                    name="ih_r",
                                ),
                                name="ih_l",
                            ),
                            name="r",
                        ),
                        name="l",
                    ),
                    bvar(1),
                ),
                name="y",
            ),
            name="x",
        )
        _commit_thm("MG.Iso.toNat_hom", g_hom, pf_hom, "∀ x y : BinTree, toNat (f_bar x y) = add (toNat x) (toNat y) (monoid homomorphism)")

        # Theorem 5: fromNat_hom : ∀ m n : Nat, fromNat (add m n) = f_bar (fromNat m) (fromNat n)
        # Proof: by induction on m:
        #   Base (m = Z): fromNat n = f_bar Leaf (fromNat n) = phi (fromNat n)
        #     Wait: fromNat_toNat (fromNat n) : fromNat (toNat (fromNat n)) = phi (fromNat n)
        #     and toNat_fromNat n : toNat (fromNat n) = n
        #     so symm (congr fromNat (toNat_fromNat n)) : fromNat n = fromNat (toNat (fromNat n))
        #     trans with fromNat_toNat (fromNat n) gives fromNat n = phi (fromNat n) = f_bar Leaf (fromNat n)!
        #   Step (m = S k): Node (fromNat (add k n)) Leaf = Node (f_bar (fromNat k) (fromNat n)) Leaf  [congr (Node . Leaf) ih]
        g_fhom = forall_(
            NatT,
            forall_(
                NatT,
                _eq(
                    TreeT,
                    app(fromNat, apps(add_c, bvar(1), bvar(0))),
                    apps(fbar_c, app(fromNat, bvar(1)), app(fromNat, bvar(0))),
                ),
                name="n",
            ),
            name="m",
        )
        motive_fhom = lam(
            NatT,
            _eq(
                TreeT,
                app(fromNat, apps(add_c, bvar(0), bvar(1))),
                apps(fbar_c, app(fromNat, bvar(0)), app(fromNat, bvar(1))),
            ),
            name="u",
        )
        # Base case with n = bvar(0):
        fn_n = app(fromNat, bvar(0))
        base_fhom = _trans(
            TreeT,
            fn_n,
            app(fromNat, app(toNat, fn_n)),
            app(phi_c, fn_n),
            _symm(
                TreeT,
                app(fromNat, app(toNat, fn_n)),
                fn_n,
                _congr(NatT, TreeT, fromNat, app(toNat, fn_n), bvar(0), app(const("MG.Iso.toNat_fromNat"), bvar(0))),
            ),
            app(const("MG.Iso.fromNat_toNat"), fn_n),
        )
        pf_fhom = lam(
            NatT,
            lam(
                NatT,
                apps(
                    const(f"{nat_schema.name}.rec", [0]),
                    motive_fhom,
                    base_fhom,
                    lam(
                        NatT,
                        lam(
                            _eq(
                                TreeT,
                                app(fromNat, apps(add_c, bvar(0), bvar(1))),
                                apps(fbar_c, app(fromNat, bvar(0)), app(fromNat, bvar(1))),
                            ),
                            _congr(
                                TreeT,
                                TreeT,
                                node_leaf_fn,
                                app(fromNat, apps(add_c, bvar(1), bvar(2))),
                                apps(fbar_c, app(fromNat, bvar(1)), app(fromNat, bvar(2))),
                                bvar(0),
                            ),
                            name="ih",
                        ),
                        name="k",
                    ),
                    bvar(1),
                ),
                name="n",
            ),
            name="m",
        )
        _commit_thm("MG.Iso.fromNat_hom", g_fhom, pf_fhom, "∀ m n : Nat, fromNat (add m n) = f_bar (fromNat m) (fromNat n) (inverse monoid homomorphism)")

        # Export & independently verify with external Lean 4 CLI!
        exp = client.export_lean()
        assert exp.get("ok") is True
        lean_file = out_dir / "bintree_quotient_iso_nat.lean"
        lean_file.write_text(exp["source"], encoding="utf-8")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"])

    elapsed = round(time.perf_counter() - t0, 3)
    summary = {
        "case_study": "BinTree (0,2) Op.0403 / Phi_left_spine Quotient Monoid ≅ (Nat, +, 0)",
        "raw_op_name": raw_op.name,
        "phi_name": qa.phi.name,
        "f_bar_name": qa.f_bar_name,
        "classification": qa.classification,
        "elevated_laws": list(qa.elevated_law_kinds),
        "degeneracy_certification": qa.degeneracy_certification,
        "raw_non_assoc_refutation": qa.algebraic_laws["assoc"].raw_refutation_thm_name,
        "quot_assoc_theorem": qa.algebraic_laws["assoc"].quot_thm_name,
        "isomorphism_theorems": proved_theorems,
        "lean_cli_verified": cli_ok,
        "lean_cli_output": "ok" if cli_ok else cli_out[:1000],
        "elapsed_sec": elapsed,
    }
    (out_dir / "case_study_iso_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="MathGenesis v4.3 Case Study: BinTree Quotient ≅ (Nat, +, 0)")
    parser.add_argument("--out-dir", type=str, default="runs/v43_case_study_iso")
    args = parser.parse_args()
    summary = run_case_study(Path(args.out_dir))
    print(
        f"[v4.3 Case Study] BinTree Quotient ≅ (Nat, +, 0): "
        f"iso_thms={len(summary['isomorphism_theorems'])} "
        f"cert_non_deg={summary['degeneracy_certification']['is_certified_non_degenerate']} "
        f"cli={summary['lean_cli_verified']} elapsed={summary['elapsed_sec']}s"
    )
    if not summary["lean_cli_verified"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
