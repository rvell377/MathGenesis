"""Universal Relation, Existential Solvability (∀∃), and Hindsight Prover (v0.2-Step 1).

Works polymorphically over ANY generated InductiveSpec (zero MG.F2.Nat hardcoding):
  - RelationSynthesizer: defines R_f(a, b) := ∃ k : T, Eq (f a k) b
  - UniversalProver: pure Core Term AST proofs via T.rec.{0}, Eq.refl, Exists.intro/rec
    for finite types (group inverses, involutions, comm/assoc) and recursive types
    (tree involutions, right identity, associativity) + relational Horn clauses
    (reflexivity, transitivity) + Hindsight Relabeling.
"""

from __future__ import annotations

from typing import Any, Sequence

from engine.ast_types import (
    PROP,
    Term,
    app,
    apps,
    arrow,
    bvar,
    const,
    define_decl,
    forall_,
    lam,
    prove_decl,
    shift_bvars,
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
    _build_congr_arg2_decl,
    _build_congr_arg_decl,
    _build_eq_symm_decl,
    _build_eq_trans_decl,
)

EXISTS_NAME = "MG.F1.Exists"
EXISTS_INTRO_NAME = "MG.F1.Exists.intro"
EXISTS_REC_NAME = "MG.F1.Exists.rec"


def ensure_f1_eq_helpers(client: KernelClient, db: KnowledgeDB) -> list[str]:
    """Ensure polymorphic equality helpers (symm, trans, congr_arg, congr_arg2) exist on F1."""
    committed: list[str] = []
    for builder in (
        _build_eq_symm_decl,
        _build_eq_trans_decl,
        _build_congr_arg_decl,
        _build_congr_arg2_decl,
    ):
        decl = builder()
        name = decl["name"]
        if db.get_declaration(name) is not None:
            continue
        res = client.check_decl(decl, commit=True)
        if res.get("ok"):
            db.record_declaration(
                "theorem",
                name,
                decl["type"],
                value_ast=decl["value"],
                level_params=decl.get("levelParams", []),
                used_axioms=res.get("used_axioms", []),
                step_discovered=0,
                origin="foundation",
            )
            committed.append(name)
    return committed


def _eq_t(T: Term, lhs: Term, rhs: Term) -> Term:
    return apps(const(EQ_NAME, [1]), T, lhs, rhs)


def _refl_t(T: Term, x: Term) -> Term:
    return apps(const(EQ_REFL_NAME, [1]), T, x)


def _next_numbered_name(db: KnowledgeDB, prefix: str) -> str:
    max_n = 0
    for d in db.list_declarations():
        n = d["name"]
        if n.startswith(prefix):
            tail = n[len(prefix) :]
            if tail.isdigit():
                max_n = max(max_n, int(tail))
    return f"{prefix}{max_n + 1:04d}"


class RelationSynthesizer:
    """Synthesizes factor/reachability relations R_f(a, b) := ∃ k : T, Eq (f a k) b."""

    def synthesize_factor_relation(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        op: Any,
        *,
        step: int = 0,
    ) -> dict[str, Any] | None:
        T = const(spec.name)
        f = const(op.name)
        # fun (a : T) (b : T) => Exists.{1} T (fun (k : T) => Eq.{1} T (f a k) b)
        # Inside k: a=bvar(2), b=bvar(1), k=bvar(0)
        pred = lam(T, _eq_t(T, apps(f, bvar(2), bvar(0)), bvar(1)), name="k")
        rel_val = lam(T, lam(T, apps(const(EXISTS_NAME, [1]), T, pred), name="b"), name="a")
        rel_ty = arrow(T, arrow(T, PROP))
        rel_name = _next_numbered_name(db, "MG.Rel.")
        decl = define_decl(rel_name, rel_ty, rel_val)
        res = client.check_decl(decl, commit=True)
        if not res.get("ok"):
            return None
        db.record_declaration(
            "def",
            rel_name,
            rel_ty,
            value_ast=rel_val,
            used_axioms=res.get("used_axioms", []),
            step_discovered=step,
            origin="search",
            dependencies=[(spec.name, "type_uses"), (op.name, "proof_uses")],
        )
        return {
            "name": rel_name,
            "type_name": spec.name,
            "op_name": op.name,
            "used_axioms": res.get("used_axioms", []),
        }


class UniversalProver:
    """Pure Core Term AST prover over arbitrary InductiveSpecs (finite & recursive)."""

    def _commit_thm(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        ty: Term,
        val: Term,
        deps: Sequence[tuple[str, str]],
        *,
        step: int = 0,
        prefix: str = "MG.VT.",
        tag: str = "equational",
    ) -> dict[str, Any] | None:
        name = _next_numbered_name(db, prefix)
        decl = prove_decl(name, ty, val)
        res = client.check_decl(decl, commit=True)
        if not res.get("ok"):
            return None
        db.record_declaration(
            "theorem",
            name,
            ty,
            value_ast=val,
            used_axioms=res.get("used_axioms", []),
            step_discovered=step,
            origin="search",
            dependencies=deps,
        )
        return {"name": name, "tag": tag, "used_axioms": res.get("used_axioms", []), "type_ast": ty}

    def _build_finite_case_proof(
        self,
        spec: Any,
        num_vars: int,
        make_body_prop: Any,
        make_leaf_proof: Any,
    ) -> Term:
        """Build nested T.rec.{0} exhaustive case-split proof over `num_vars` variables of finite type `spec`."""
        T = const(spec.name)
        ctors = [const(c) for c in spec.ctor_names]

        def _rec(var_idx: int, bound_ctors: list[Term]) -> Term:
            if var_idx == num_vars:
                return make_leaf_proof(bound_ctors)
            # Build motive: fun (x : T) => ∀ remaining vars, body_prop(bound_ctors + [x] + rem)
            def _rem_prop(cur_depth_args: list[Term], rem: int) -> Term:
                if rem == 0:
                    return make_body_prop(cur_depth_args)
                # Shift existing args by +1 for new forall binder
                shifted = [shift_bvars(a, 1, 0) for a in cur_depth_args]
                return forall_(T, _rem_prop(shifted + [bvar(0)], rem - 1), name="v")

            motive = lam(T, _rem_prop(bound_ctors + [bvar(0)], num_vars - var_idx - 1), name="x")
            branches = [_rec(var_idx + 1, bound_ctors + [c]) for c in ctors]
            return lam(T, apps(const(spec.rec_name, [0]), motive, *branches, bvar(0)), name="x")

        return _rec(0, [])

    def _prove_finite_eq(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        num_vars: int,
        make_lhs: Any,
        make_rhs: Any,
        deps: Sequence[tuple[str, str]],
        *,
        step: int = 0,
        tag: str = "equational",
    ) -> dict[str, Any] | None:
        T = const(spec.name)
        ctors = [const(c) for c in spec.ctor_names]
        # Quick semantic pre-check on all ctor tuples
        from itertools import product

        for tup in product(ctors, repeat=num_vars):
            deq = client.is_def_eq(make_lhs(list(tup)), make_rhs(list(tup)))
            if not (deq.get("ok") and deq.get("is_def_eq")):
                return None

        # Build type: ∀ x0 ... x_{n-1}, Eq T (lhs) (rhs)
        var_terms = [bvar(num_vars - 1 - i) for i in range(num_vars)]
        ty: Term = _eq_t(T, make_lhs(var_terms), make_rhs(var_terms))
        for _ in range(num_vars):
            ty = forall_(T, ty, name="x")

        val = self._build_finite_case_proof(
            spec,
            num_vars,
            lambda args: _eq_t(T, make_lhs(args), make_rhs(args)),
            lambda tup: _refl_t(T, make_lhs(tup)),
        )
        return self._commit_thm(client, db, ty, val, deps, step=step, tag=tag)

    def _prove_finite_inverse_exists(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        op_name: str,
        e_ctor: str,
        *,
        step: int = 0,
    ) -> dict[str, Any] | None:
        """Prove ∀ x : T, Exists.{1} T (fun y => Eq T (f x y) e) via T.rec.{0} + Exists.intro."""
        T = const(spec.name)
        f = const(op_name)
        e = const(e_ctor)
        ctors = [const(c) for c in spec.ctor_names]
        witnesses: list[Term] = []
        for c in ctors:
            found = None
            for w in ctors:
                deq = client.is_def_eq(apps(f, c, w), e)
                if deq.get("ok") and deq.get("is_def_eq"):
                    found = w
                    break
            if found is None:
                return None
            witnesses.append(found)

        # Type: ∀ x : T, Exists.{1} T (fun y : T => Eq T (f x y) e)
        pred_under_x = lam(T, _eq_t(T, apps(f, bvar(1), bvar(0)), e), name="y")
        ty = forall_(T, apps(const(EXISTS_NAME, [1]), T, pred_under_x), name="x")
        motive = lam(T, apps(const(EXISTS_NAME, [1]), T, pred_under_x), name="x")
        branches: list[Term] = []
        for c, w in zip(ctors, witnesses):
            pred_c = lam(T, _eq_t(T, apps(f, c, bvar(0)), e), name="y")
            branches.append(apps(const(EXISTS_INTRO_NAME, [1]), T, pred_c, w, _refl_t(T, e)))
        val = lam(T, apps(const(spec.rec_name, [0]), motive, *branches, bvar(0)), name="x")
        return self._commit_thm(
            client,
            db,
            ty,
            val,
            [(spec.name, "type_uses"), (op_name, "type_uses")],
            step=step,
            tag="exists_inverse",
        )

    def _prove_recursive_involution(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        op_name: str,
        *,
        step: int = 0,
    ) -> dict[str, Any] | None:
        """Prove ∀ t : T, Eq T (u (u t)) t via structural induction T.rec.{0} + congr_arg/congr_arg2."""
        T = const(spec.name)
        u = const(op_name)
        ty = forall_(T, _eq_t(T, app(u, app(u, bvar(0))), bvar(0)), name="t")
        motive = lam(T, _eq_t(T, app(u, app(u, bvar(0))), bvar(0)), name="t")
        branches: list[Term] = []
        for cname, arity in zip(spec.ctor_names, spec.ctor_arities):
            c = const(cname)
            if arity == 0:
                branches.append(_refl_t(T, c))
            elif arity == 1:
                # fun (a : T) (ih : Eq (u (u a)) a) => congr_arg T T c (u (u a)) a ih
                branches.append(
                    lam(
                        T,
                        lam(
                            _eq_t(T, app(u, app(u, bvar(0))), bvar(0)),
                            apps(
                                const(CONGR_ARG_NAME, [1, 1]),
                                T,
                                T,
                                c,
                                app(u, app(u, bvar(1))),
                                bvar(1),
                                bvar(0),
                            ),
                            name="ih",
                        ),
                        name="a",
                    )
                )
            elif arity == 2:
                # fun (l r : T) (ihl : Eq (u (u l)) l) (ihr : Eq (u (u r)) r) =>
                #   congr_arg2 T T T c (u (u l)) l (u (u r)) r ihl ihr
                # Depth inside 4 lams: l=3, r=2, ihl=1, ihr=0
                branches.append(
                    lam(
                        T,
                        lam(
                            T,
                            lam(
                                _eq_t(T, app(u, app(u, bvar(1))), bvar(1)),
                                lam(
                                    _eq_t(T, app(u, app(u, bvar(1))), bvar(1)),
                                    apps(
                                        const(CONGR_ARG2_NAME, [1, 1, 1]),
                                        T,
                                        T,
                                        T,
                                        c,
                                        app(u, app(u, bvar(3))),
                                        bvar(3),
                                        app(u, app(u, bvar(2))),
                                        bvar(2),
                                        bvar(1),
                                        bvar(0),
                                    ),
                                    name="ihr",
                                ),
                                name="ihl",
                            ),
                            name="r",
                        ),
                        name="l",
                    )
                )
            else:
                return None
        val = lam(T, apps(const(spec.rec_name, [0]), motive, *branches, bvar(0)), name="t")
        return self._commit_thm(
            client,
            db,
            ty,
            val,
            [(spec.name, "type_uses"), (op_name, "type_uses")],
            step=step,
            tag="involution",
        )

    def _prove_recursive_right_id_and_assoc(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        op_name: str,
        *,
        step: int = 0,
    ) -> tuple[dict[str, Any] | None, str | None, dict[str, Any] | None]:
        """Try proving right identity (∀ x, f x e = x) and associativity on recursive types (0,1) / (0,2)."""
        T = const(spec.name)
        f = const(op_name)
        id_thm = None
        id_ctor = None
        assoc_thm = None

        # 1. Right identity (direct refl or structural induction on x)
        base_ctors = [c for c, a in zip(spec.ctor_names, spec.ctor_arities) if a == 0]
        for e_name in base_ctors:
            e = const(e_name)
            id_ty = forall_(T, _eq_t(T, apps(f, bvar(0), e), bvar(0)), name="x")
            # Try direct Eq.refl first
            direct = self._commit_thm(
                client,
                db,
                id_ty,
                lam(T, _refl_t(T, bvar(0)), name="x"),
                [(spec.name, "type_uses"), (op_name, "type_uses")],
                step=step,
                tag="right_identity",
            )
            if direct is not None:
                id_thm, id_ctor = direct, e_name
                break
            # Try structural induction on x
            motive = lam(T, _eq_t(T, apps(f, bvar(0), e), bvar(0)), name="x")
            branches: list[Term] = []
            ok_b = True
            for cname, arity in zip(spec.ctor_names, spec.ctor_arities):
                c = const(cname)
                if arity == 0:
                    branches.append(_refl_t(T, c))
                elif arity == 1:
                    branches.append(
                        lam(
                            T,
                            lam(
                                _eq_t(T, apps(f, bvar(0), e), bvar(0)),
                                apps(const(CONGR_ARG_NAME, [1, 1]), T, T, c, apps(f, bvar(1), e), bvar(1), bvar(0)),
                                name="ih",
                            ),
                            name="a",
                        )
                    )
                elif arity == 2:
                    branches.append(
                        lam(
                            T,
                            lam(
                                T,
                                lam(
                                    _eq_t(T, apps(f, bvar(1), e), bvar(1)),
                                    lam(
                                        _eq_t(T, apps(f, bvar(1), e), bvar(1)),
                                        apps(
                                            const(CONGR_ARG2_NAME, [1, 1, 1]),
                                            T, T, T, c,
                                            apps(f, bvar(3), e), bvar(3),
                                            apps(f, bvar(2), e), bvar(2),
                                            bvar(1), bvar(0),
                                        ),
                                        name="ihr",
                                    ),
                                    name="ihl",
                                ),
                                name="r",
                            ),
                            name="l",
                        )
                    )
                else:
                    ok_b = False
            if ok_b:
                val = lam(T, apps(const(spec.rec_name, [0]), motive, *branches, bvar(0)), name="x")
                rec_res = self._commit_thm(
                    client, db, id_ty, val, [(spec.name, "type_uses"), (op_name, "type_uses")], step=step, tag="right_identity"
                )
                if rec_res is not None:
                    id_thm, id_ctor = rec_res, e_name
                    break

        # 2. Associativity: ∀ x y z, Eq (f (f x y) z) (f x (f y z))
        # Try induction on x (for left-recursive ops like tree grafting) and on z (for right-recursive ops like add)
        assoc_ty = forall_(
            T,
            forall_(
                T,
                forall_(T, _eq_t(T, apps(f, apps(f, bvar(2), bvar(1)), bvar(0)), apps(f, bvar(2), apps(f, bvar(1), bvar(0)))), name="z"),
                name="y",
            ),
            name="x",
        )
        # Candidate A: induction on x (for left-recursive ops)
        # Inside x, y, z: x=2, y=1, z=0; motive over t: Eq (f (f t y) z) (f t (f y z)) -> t=0, z=1, y=2
        motive_x = lam(T, _eq_t(T, apps(f, apps(f, bvar(0), bvar(2)), bvar(1)), apps(f, bvar(0), apps(f, bvar(2), bvar(1)))), name="t")
        br_x: list[Term] = []
        ok_x = True
        for cname, arity in zip(spec.ctor_names, spec.ctor_arities):
            c = const(cname)
            if arity == 0:
                br_x.append(_refl_t(T, apps(f, apps(f, c, bvar(1)), bvar(0))))
            elif arity == 1:
                # y=3, z=2, a=1, ih=0
                br_x.append(
                    lam(
                        T,
                        lam(
                            _eq_t(T, apps(f, apps(f, bvar(0), bvar(2)), bvar(1)), apps(f, bvar(0), apps(f, bvar(2), bvar(1)))),
                            apps(
                                const(CONGR_ARG_NAME, [1, 1]), T, T, c,
                                apps(f, apps(f, bvar(1), bvar(3)), bvar(2)),
                                apps(f, bvar(1), apps(f, bvar(3), bvar(2))),
                                bvar(0),
                            ),
                            name="ih",
                        ),
                        name="a",
                    )
                )
            elif arity == 2:
                # y=5, z=4, l=3, r=2, ihl=1, ihr=0
                br_x.append(
                    lam(
                        T,
                        lam(
                            T,
                            lam(
                                _eq_t(T, apps(f, apps(f, bvar(1), bvar(3)), bvar(2)), apps(f, bvar(1), apps(f, bvar(3), bvar(2)))),
                                lam(
                                    _eq_t(T, apps(f, apps(f, bvar(1), bvar(4)), bvar(3)), apps(f, bvar(1), apps(f, bvar(4), bvar(3)))),
                                    apps(
                                        const(CONGR_ARG2_NAME, [1, 1, 1]), T, T, T, c,
                                        apps(f, apps(f, bvar(3), bvar(5)), bvar(4)),
                                        apps(f, bvar(3), apps(f, bvar(5), bvar(4))),
                                        apps(f, apps(f, bvar(2), bvar(5)), bvar(4)),
                                        apps(f, bvar(2), apps(f, bvar(5), bvar(4))),
                                        bvar(1), bvar(0),
                                    ),
                                    name="ihr",
                                ),
                                name="ihl",
                            ),
                            name="r",
                        ),
                        name="l",
                    )
                )
            else:
                ok_x = False
        if ok_x:
            val_x = lam(T, lam(T, lam(T, apps(const(spec.rec_name, [0]), motive_x, *br_x, bvar(2)), name="z"), name="y"), name="x")
            assoc_thm = self._commit_thm(
                client, db, assoc_ty, val_x, [(spec.name, "type_uses"), (op_name, "type_uses")], step=step, tag="associativity"
            )

        # Candidate B: induction on z (for right-recursive ops like Nat addition)
        if assoc_thm is None:
            motive_z = lam(T, _eq_t(T, apps(f, apps(f, bvar(3), bvar(2)), bvar(0)), apps(f, bvar(3), apps(f, bvar(2), bvar(0)))), name="t")
            br_z: list[Term] = []
            ok_z = True
            for cname, arity in zip(spec.ctor_names, spec.ctor_arities):
                c = const(cname)
                if arity == 0:
                    br_z.append(_refl_t(T, apps(f, bvar(2), apps(f, bvar(1), c))))
                elif arity == 1:
                    # x=4, y=3, z=2, a=1, ih=0
                    br_z.append(
                        lam(
                            T,
                            lam(
                                _eq_t(T, apps(f, apps(f, bvar(3), bvar(2)), bvar(0)), apps(f, bvar(3), apps(f, bvar(2), bvar(0)))),
                                apps(
                                    const(CONGR_ARG_NAME, [1, 1]), T, T, c,
                                    apps(f, apps(f, bvar(4), bvar(3)), bvar(1)),
                                    apps(f, bvar(4), apps(f, bvar(3), bvar(1))),
                                    bvar(0),
                                ),
                                name="ih",
                            ),
                            name="a",
                        )
                    )
                else:
                    ok_z = False
            if ok_z:
                val_z = lam(T, lam(T, lam(T, apps(const(spec.rec_name, [0]), motive_z, *br_z, bvar(0)), name="z"), name="y"), name="x")
                assoc_thm = self._commit_thm(
                    client, db, assoc_ty, val_z, [(spec.name, "type_uses"), (op_name, "type_uses")], step=step, tag="associativity"
                )

        return id_thm, id_ctor, assoc_thm

    def _prove_relation_refl(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        rel_name: str,
        op_name: str,
        e_ctor: str,
        id_thm_name: str,
        *,
        step: int = 0,
    ) -> dict[str, Any] | None:
        """Prove ∀ x : T, R_f x x from right-identity theorem `id_thm_name`."""
        T = const(spec.name)
        R = const(rel_name)
        f = const(op_name)
        e = const(e_ctor)
        ty = forall_(T, apps(R, bvar(0), bvar(0)), name="x")
        pred_x = lam(T, _eq_t(T, apps(f, bvar(1), bvar(0)), bvar(1)), name="k")
        val = lam(
            T,
            apps(const(EXISTS_INTRO_NAME, [1]), T, pred_x, e, app(const(id_thm_name), bvar(0))),
            name="x",
        )
        return self._commit_thm(
            client,
            db,
            ty,
            val,
            [(spec.name, "type_uses"), (rel_name, "type_uses"), (id_thm_name, "proof_uses")],
            step=step,
            tag="relation_refl",
        )

    def _prove_relation_trans(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        rel_name: str,
        op_name: str,
        assoc_thm_name: str,
        *,
        step: int = 0,
    ) -> dict[str, Any] | None:
        """Prove ∀ x y z : T, R_f x y → R_f y z → R_f x z via Exists.rec + assoc + congr_arg + eq_trans."""
        T = const(spec.name)
        R = const(rel_name)
        f = const(op_name)
        # Type: ∀ x y z, R x y → R y z → R x z (depth 5: x=4, y=3, z=2, h1=1, h2=0)
        ty = forall_(
            T,
            forall_(
                T,
                forall_(
                    T,
                    arrow(apps(R, bvar(2), bvar(1)), arrow(apps(R, bvar(1), bvar(0)), apps(R, bvar(2), bvar(0)))),
                    name="z",
                ),
                name="y",
            ),
            name="x",
        )
        # Inside outer 5 lams (x=4, y=3, z=2, h1=1, h2=0):
        # Unpack h1 : Exists T (fun k1 => Eq (f x k1) y)
        pred1 = lam(T, _eq_t(T, apps(f, bvar(5), bvar(0)), bvar(4)), name="k1")
        motive1 = lam(apps(const(EXISTS_NAME, [1]), T, pred1), apps(R, bvar(5), bvar(3)), name="_")
        # Inside branch1 (x=6, y=5, z=4, h1=3, h2=2, k1=1, hk1=0):
        # Unpack h2 : Exists T (fun k2 => Eq (f y k2) z)
        pred2 = lam(T, _eq_t(T, apps(f, bvar(6), bvar(0)), bvar(5)), name="k2")
        motive2 = lam(apps(const(EXISTS_NAME, [1]), T, pred2), apps(R, bvar(7), bvar(5)), name="_")
        # Inside branch2 (x=8, y=7, z=6, h1=5, h2=4, k1=3, hk1=2, k2=1, hk2=0):
        # Need Eq (f x (f k1 k2)) z:
        #   step1: Eq (f x (f k1 k2)) (f (f x k1) k2) := eq_symm (assoc x k1 k2)
        #   step2: Eq (f (f x k1) k2) (f y k2) := congr_arg (fun t => f t k2) hk1
        #   step3: Eq (f y k2) z := hk2
        t_a = apps(f, bvar(8), apps(f, bvar(3), bvar(1)))
        t_b = apps(f, apps(f, bvar(8), bvar(3)), bvar(1))
        t_c = apps(f, bvar(7), bvar(1))
        step1 = apps(const(EQ_SYMM_NAME, [1]), T, t_b, t_a, apps(const(assoc_thm_name), bvar(8), bvar(3), bvar(1)))
        step2 = apps(
            const(CONGR_ARG_NAME, [1, 1]), T, T,
            lam(T, apps(f, bvar(0), bvar(2)), name="t"),
            apps(f, bvar(8), bvar(3)), bvar(7), bvar(2),
        )
        step12 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_b, t_c, step1, step2)
        step123 = apps(const(EQ_TRANS_NAME, [1]), T, t_a, t_c, bvar(6), step12, bvar(0))
        pred_goal = lam(T, _eq_t(T, apps(f, bvar(9), bvar(0)), bvar(7)), name="k")
        wit_proof = apps(const(EXISTS_INTRO_NAME, [1]), T, pred_goal, apps(f, bvar(3), bvar(1)), step123)

        branch2 = lam(T, lam(_eq_t(T, apps(f, bvar(6), bvar(0)), bvar(5)), wit_proof, name="hk2"), name="k2")
        inner_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred2, motive2, branch2, bvar(2))
        branch1 = lam(T, lam(_eq_t(T, apps(f, bvar(5), bvar(0)), bvar(4)), inner_elim, name="hk1"), name="k1")
        outer_elim = apps(const(EXISTS_REC_NAME, [1]), T, pred1, motive1, branch1, bvar(1))

        val = lam(
            T,
            lam(
                T,
                lam(
                    T,
                    lam(apps(R, bvar(2), bvar(1)), lam(apps(R, bvar(2), bvar(1)), outer_elim, name="h2"), name="h1"),
                    name="z",
                ),
                name="y",
            ),
            name="x",
        )
        return self._commit_thm(
            client,
            db,
            ty,
            val,
            [(spec.name, "type_uses"), (rel_name, "type_uses"), (assoc_thm_name, "proof_uses")],
            step=step,
            tag="relation_trans",
        )

    def explore_type_theories(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        spec: Any,
        ops: Sequence[Any],
        *,
        step_offset: int = 0,
    ) -> dict[str, Any]:
        """Explore equational, ∀∃ inverse, relational Horn-clause, and hindsight theorems on `spec`."""
        ensure_f1_eq_helpers(client, db)
        rel_synth = RelationSynthesizer()
        T = const(spec.name)
        eq_thms: list[dict[str, Any]] = []
        exists_thms: list[dict[str, Any]] = []
        rel_decls: list[dict[str, Any]] = []
        rel_thms: list[dict[str, Any]] = []
        hindsight_thms: list[dict[str, Any]] = []
        step = step_offset

        unary_ops = [o for o in ops if o.arity == 1]
        binary_ops = [o for o in ops if o.arity == 2]

        # 1. Unary laws (involutions u(u(x)) = x, idempotence u(u(x)) = u(x))
        for uo in unary_ops:
            step += 1
            if spec.is_finite:
                u = const(uo.name)
                inv = self._prove_finite_eq(
                    client, db, spec, 1, lambda a, u=u: app(u, app(u, a[0])), lambda a: a[0],
                    [(spec.name, "type_uses"), (uo.name, "type_uses")], step=step, tag="involution",
                )
                if inv:
                    eq_thms.append(inv)
                idem = self._prove_finite_eq(
                    client, db, spec, 1, lambda a, u=u: app(u, app(u, a[0])), lambda a, u=u: app(u, a[0]),
                    [(spec.name, "type_uses"), (uo.name, "type_uses")], step=step, tag="idempotence",
                )
                if idem:
                    hindsight_thms.append(idem)
            else:
                inv = self._prove_recursive_involution(client, db, spec, uo.name, step=step)
                if inv:
                    eq_thms.append(inv)

        # 2. Binary laws + R_f relations + ∀∃ inverses + Horn-clause preorder proofs
        for bo in binary_ops:
            step += 1
            f = const(bo.name)
            id_thm = None
            id_ctor = None
            assoc_thm = None

            if spec.is_finite:
                for cname in spec.ctor_names:
                    e = const(cname)
                    r_id = self._prove_finite_eq(
                        client, db, spec, 1, lambda a, f=f, e=e: apps(f, a[0], e), lambda a: a[0],
                        [(spec.name, "type_uses"), (bo.name, "type_uses")], step=step, tag="right_identity",
                    )
                    if r_id:
                        eq_thms.append(r_id)
                        id_thm, id_ctor = r_id, cname
                        # Hindsight: check self-inverse f x x = e
                        si = self._prove_finite_eq(
                            client, db, spec, 1, lambda a, f=f: apps(f, a[0], a[0]), lambda a, e=e: e,
                            [(spec.name, "type_uses"), (bo.name, "type_uses")], step=step, tag="hindsight_self_inverse",
                        )
                        if si:
                            hindsight_thms.append(si)
                        break
                comm = self._prove_finite_eq(
                    client, db, spec, 2, lambda a, f=f: apps(f, a[0], a[1]), lambda a, f=f: apps(f, a[1], a[0]),
                    [(spec.name, "type_uses"), (bo.name, "type_uses")], step=step, tag="commutativity",
                )
                if comm:
                    eq_thms.append(comm)
                assoc_thm = self._prove_finite_eq(
                    client, db, spec, 3,
                    lambda a, f=f: apps(f, apps(f, a[0], a[1]), a[2]),
                    lambda a, f=f: apps(f, a[0], apps(f, a[1], a[2])),
                    [(spec.name, "type_uses"), (bo.name, "type_uses")], step=step, tag="associativity",
                )
                if assoc_thm:
                    eq_thms.append(assoc_thm)
                # ∀∃ Inverse solvability on finite types (group inverse!)
                if id_ctor is not None:
                    inv_ex = self._prove_finite_inverse_exists(client, db, spec, bo.name, id_ctor, step=step)
                    if inv_ex:
                        exists_thms.append(inv_ex)
            else:
                id_thm, id_ctor, assoc_thm = self._prove_recursive_right_id_and_assoc(
                    client, db, spec, bo.name, step=step
                )
                if id_thm:
                    eq_thms.append(id_thm)
                if assoc_thm:
                    eq_thms.append(assoc_thm)

            # Synthesize factor relation R_f and prove Horn-clause preorder properties (refl & trans)
            if id_thm is not None or assoc_thm is not None:
                rel = rel_synth.synthesize_factor_relation(client, db, spec, bo, step=step)
                if rel is not None:
                    rel_decls.append(rel)
                    if id_thm is not None and id_ctor is not None:
                        r_refl = self._prove_relation_refl(
                            client, db, spec, rel["name"], bo.name, id_ctor, id_thm["name"], step=step
                        )
                        if r_refl:
                            rel_thms.append(r_refl)
                    if assoc_thm is not None:
                        r_trans = self._prove_relation_trans(
                            client, db, spec, rel["name"], bo.name, assoc_thm["name"], step=step
                        )
                        if r_trans:
                            rel_thms.append(r_trans)

        return {
            "type_name": spec.name,
            "relations": rel_decls,
            "equational_theorems": eq_thms,
            "exists_theorems": exists_thms,
            "relation_theorems": rel_thms,
            "hindsight_theorems": hindsight_thms,
        }
