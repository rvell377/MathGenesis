"""Phase 3 structural anti-unification, abstract structure synthesis, and premise minimization.

Discovers shared equational laws across distinct concrete operations via
anti-unification (Least General Generalization), lifts them into 1-constructor
inductive abstract structures (``MG.Abs.XXXX : Type 1``), packs concrete
instances, synthesizes generic derived theorems, and computes MDL compression.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations
from typing import Any, Mapping, Sequence

from engine.ast_types import (
    PROP,
    TYPE0,
    TYPE1,
    Term,
    app,
    apps,
    arrow,
    ast_size,
    bvar,
    canonical_json,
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

EQ_NAME = "MG.F1.Eq"
EQ_REFL_NAME = "MG.F1.Eq.refl"
EQ_REC_NAME = "MG.F1.Eq.rec"
EQ_SYMM_NAME = "MG.H.eq_symm"
EQ_TRANS_NAME = "MG.H.eq_trans"


# ---------------------------------------------------------------------------
# 1. Anti-unification (Least General Generalization)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AntiUnificationResult:
    """Result of anti-unifying two Core Term ASTs."""

    template: Term
    substitutions: dict[int, tuple[Term, Term]]
    shared_nodes: int
    total_nodes: int
    similarity: float


def anti_unify(t1: Term, t2: Term) -> AntiUnificationResult:
    """Compute the Least General Generalization (LGG) of two Core Term ASTs.

    Reuses the same hole ``{"tag": "hole", "id": k}`` whenever the exact same
    pair ``(canonical_json(sub1), canonical_json(sub2))`` recurs.
    """
    memo: dict[tuple[str, str], int] = {}
    substitutions: dict[int, tuple[Term, Term]] = {}

    def _make_hole(s1: Term, s2: Term) -> tuple[Term, int, int]:
        key = (canonical_json(s1), canonical_json(s2))
        hole_id = memo.get(key)
        if hole_id is None:
            hole_id = len(memo)
            memo[key] = hole_id
            substitutions[hole_id] = (s1, s2)
        return {"tag": "hole", "id": hole_id}, 0, max(ast_size(s1), ast_size(s2))

    def _lgg(a: Term, b: Term) -> tuple[Term, int, int]:
        tag = a.get("tag")
        if tag != b.get("tag"):
            return _make_hole(a, b)

        if tag == "sort":
            if a.get("level") == b.get("level"):
                return dict(a), 1, 1
            return _make_hole(a, b)

        if tag == "bvar":
            if a.get("idx") == b.get("idx"):
                return dict(a), 1, 1
            return _make_hole(a, b)

        if tag == "const":
            if a.get("name") == b.get("name") and a.get("levels", []) == b.get("levels", []):
                return dict(a), 1, 1
            return _make_hole(a, b)

        if tag == "app":
            fn_t, fn_s, fn_n = _lgg(a["fn"], b["fn"])
            arg_t, arg_s, arg_n = _lgg(a["arg"], b["arg"])
            return {"tag": "app", "fn": fn_t, "arg": arg_t}, 1 + fn_s + arg_s, 1 + fn_n + arg_n

        if tag in ("lam", "forall"):
            bt_t, bt_s, bt_n = _lgg(a["binderType"], b["binderType"])
            bd_t, bd_s, bd_n = _lgg(a["body"], b["body"])
            out: Term = {"tag": tag, "binderType": bt_t, "body": bd_t}
            if "name" in a:
                out["name"] = a["name"]
            if "binderInfo" in a:
                out["binderInfo"] = a["binderInfo"]
            return out, 1 + bt_s + bd_s, 1 + bt_n + bd_n

        if tag == "let":
            ty_t, ty_s, ty_n = _lgg(a["type"], b["type"])
            vl_t, vl_s, vl_n = _lgg(a["val"], b["val"])
            bd_t, bd_s, bd_n = _lgg(a["body"], b["body"])
            out = {"tag": "let", "type": ty_t, "val": vl_t, "body": bd_t}
            if "name" in a:
                out["name"] = a["name"]
            return out, 1 + ty_s + vl_s + bd_s, 1 + ty_n + vl_n + bd_n

        return _make_hole(a, b)

    template, shared, total = _lgg(t1, t2)
    sim = (shared / total) if total > 0 else 1.0
    return AntiUnificationResult(
        template=template,
        substitutions=substitutions,
        shared_nodes=shared,
        total_nodes=total,
        similarity=sim,
    )


# ---------------------------------------------------------------------------
# AST inspection & synthesis helpers
# ---------------------------------------------------------------------------


def _uses_bvar(term: Term, target_idx: int = 0) -> bool:
    """Return True if free ``bvar(target_idx)`` appears in ``term``."""
    tag = term.get("tag")
    if tag == "bvar":
        return term["idx"] == target_idx
    if tag in ("sort", "const", "hole"):
        return False
    if tag == "app":
        return _uses_bvar(term["fn"], target_idx) or _uses_bvar(term["arg"], target_idx)
    if tag in ("lam", "forall"):
        return _uses_bvar(term["binderType"], target_idx) or _uses_bvar(
            term["body"], target_idx + 1
        )
    if tag == "let":
        return (
            _uses_bvar(term["type"], target_idx)
            or _uses_bvar(term["val"], target_idx)
            or _uses_bvar(term["body"], target_idx + 1)
        )
    return False


def _parse_binary_op_carrier(type_ast: Term) -> Term | None:
    """If ``type_ast`` is ``C -> C -> C`` for a closed type ``C``, return ``C``."""
    if type_ast.get("tag") != "forall":
        return None
    c0 = type_ast["binderType"]
    if c0.get("tag") != "const":
        return None
    inner = type_ast["body"]
    if inner.get("tag") != "forall":
        return None
    c1 = inner["binderType"]
    c2 = inner["body"]
    c0_key = canonical_json(c0)
    if canonical_json(c1) == c0_key and canonical_json(c2) == c0_key:
        return c0
    return None


def _abstract_law_from_template(
    template: Term,
    carrier_const: Term,
    hole_id: int,
) -> Term:
    """Lift a template over ``carrier_const`` and ``hole_id`` under binders ``(carrier, op)``.

    At top level (depth 0), ``op`` is ``bvar(0)`` and ``carrier`` is ``bvar(1)``.
    """
    carrier_key = canonical_json(carrier_const)

    def _walk(node: Term, depth: int) -> Term:
        tag = node.get("tag")
        if tag == "hole" and node.get("id") == hole_id:
            return bvar(depth)
        if canonical_json(node) == carrier_key:
            return bvar(depth + 1)
        if tag in ("sort", "const", "bvar"):
            return dict(node)
        if tag == "app":
            return {"tag": "app", "fn": _walk(node["fn"], depth), "arg": _walk(node["arg"], depth)}
        if tag in ("lam", "forall"):
            out = dict(node)
            out["binderType"] = _walk(node["binderType"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        if tag == "let":
            out = dict(node)
            out["type"] = _walk(node["type"], depth)
            out["val"] = _walk(node["val"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        raise ValueError(f"Unsupported node in law template: {node!r}")

    return _walk(template, 0)


def _detect_assoc_orientation(law_ast: Term) -> str | None:
    """Return ``'ltr'`` if ``law_ast`` is ``∀ x y z : c, Eq c (op (op x y) z) (op x (op y z))``,
    ``'rtl'`` for the symmetric orientation, or ``None`` otherwise.

    Expects ``law_ast`` at depth 2 under ``(carrier=1, op=0)``.
    """
    # Check 3 forall binders over carrier (bvar(1), bvar(2), bvar(3))
    cur = law_ast
    for expected_carrier_idx in (1, 2, 3):
        if cur.get("tag") != "forall":
            return None
        bt = cur["binderType"]
        if bt.get("tag") != "bvar" or bt.get("idx") != expected_carrier_idx:
            return None
        cur = cur["body"]

    # Inside 3 binders: carrier=4, op=3, x=2, y=1, z=0
    c_var = bvar(4)
    op_var = bvar(3)
    x_var, y_var, z_var = bvar(2), bvar(1), bvar(0)
    left_assoc = apps(op_var, apps(op_var, x_var, y_var), z_var)
    right_assoc = apps(op_var, x_var, apps(op_var, y_var, z_var))

    ltr = apps(const(EQ_NAME, [1]), c_var, left_assoc, right_assoc)
    rtl = apps(const(EQ_NAME, [1]), c_var, right_assoc, left_assoc)
    cur_key = canonical_json(cur)
    if cur_key == canonical_json(ltr):
        return "ltr"
    if cur_key == canonical_json(rtl):
        return "rtl"
    return None


def _eq_symm_term(
    carrier: Term,
    a: Term,
    b: Term,
    h: Term,
    *,
    use_helper: bool,
) -> Term:
    """Build proof of ``Eq.{1} carrier b a`` from ``h : Eq.{1} carrier a b``."""
    if use_helper:
        return apps(const(EQ_SYMM_NAME, [1]), carrier, a, b, h)
    c1 = shift_bvars(carrier, 1, 0)
    c2 = shift_bvars(carrier, 2, 0)
    a1 = shift_bvars(a, 1, 0)
    a2 = shift_bvars(a, 2, 0)
    motive = lam(
        carrier,
        lam(
            apps(const(EQ_NAME, [1]), c1, a1, bvar(0)),
            apps(const(EQ_NAME, [1]), c2, bvar(1), a2),
            name="_",
        ),
        name="x",
    )
    refl_case = apps(const(EQ_REFL_NAME, [1]), carrier, a)
    return apps(const(EQ_REC_NAME, [0, 1]), carrier, a, motive, refl_case, b, h)


def _eq_trans_term(
    carrier: Term,
    a: Term,
    b: Term,
    c: Term,
    h1: Term,
    h2: Term,
    *,
    use_helper: bool,
) -> Term:
    """Build proof of ``Eq.{1} carrier a c`` from ``h1 : Eq a b`` and ``h2 : Eq b c``."""
    if use_helper:
        return apps(const(EQ_TRANS_NAME, [1]), carrier, a, b, c, h1, h2)
    # Inline via MG.F1.Eq.rec.{0, 1}:
    # motive := fun (x : carrier) (_ : Eq carrier b x) => Eq carrier a x
    c1 = shift_bvars(carrier, 1, 0)
    c2 = shift_bvars(carrier, 2, 0)
    b1 = shift_bvars(b, 1, 0)
    a2 = shift_bvars(a, 2, 0)
    motive = lam(
        carrier,
        lam(
            apps(const(EQ_NAME, [1]), c1, b1, bvar(0)),
            apps(const(EQ_NAME, [1]), c2, a2, bvar(1)),
            name="_",
        ),
        name="x",
    )
    return apps(const(EQ_REC_NAME, [0, 1]), carrier, b, motive, h1, c, h2)


def _build_assoc4_prop(carrier: Term, op: Term, orientation: str) -> Term:
    """Build ``∀ a b d e : carrier, Eq carrier (((a*b)*d)*e) (a*(b*(d*e)))`` (or rtl)."""
    c1 = shift_bvars(carrier, 1, 0)
    c2 = shift_bvars(carrier, 2, 0)
    c3 = shift_bvars(carrier, 3, 0)
    c4 = shift_bvars(carrier, 4, 0)
    op4 = shift_bvars(op, 4, 0)
    a, b, d, e = bvar(3), bvar(2), bvar(1), bvar(0)
    lhs = apps(op4, apps(op4, apps(op4, a, b), d), e)
    rhs = apps(op4, a, apps(op4, b, apps(op4, d, e)))
    body = (
        apps(const(EQ_NAME, [1]), c4, lhs, rhs)
        if orientation == "ltr"
        else apps(const(EQ_NAME, [1]), c4, rhs, lhs)
    )
    return forall_(
        carrier,
        forall_(c1, forall_(c2, forall_(c3, body, name="e"), name="d"), name="b"),
        name="a",
    )


def _build_assoc4_proof_body(
    carrier: Term,
    op: Term,
    law: Term,
    orientation: str,
    *,
    use_helper: bool,
) -> Term:
    """Build ``fun a b d e : carrier => <proof of assoc4>`` given ``law``."""
    c1 = shift_bvars(carrier, 1, 0)
    c2 = shift_bvars(carrier, 2, 0)
    c3 = shift_bvars(carrier, 3, 0)
    c4 = shift_bvars(carrier, 4, 0)
    op4 = shift_bvars(op, 4, 0)
    law4 = shift_bvars(law, 4, 0)
    a, b, d, e = bvar(3), bvar(2), bvar(1), bvar(0)

    ab = apps(op4, a, b)
    de = apps(op4, d, e)
    lhs = apps(op4, apps(op4, ab, d), e)
    mid = apps(op4, ab, de)
    rhs = apps(op4, a, apps(op4, b, de))

    if orientation == "ltr":
        h1 = apps(law4, ab, d, e)
        h2 = apps(law4, a, b, de)
        pf = _eq_trans_term(c4, lhs, mid, rhs, h1, h2, use_helper=use_helper)
    else:
        h1 = apps(law4, a, b, de)
        h2 = apps(law4, ab, d, e)
        pf = _eq_trans_term(c4, rhs, mid, lhs, h1, h2, use_helper=use_helper)

    return lam(
        carrier,
        lam(c1, lam(c2, lam(c3, pf, name="e"), name="d"), name="b"),
        name="a",
    )


def measure_compression(
    standalone_proofs: Sequence[Term],
    generic_theorem_proof: Term,
    instantiation_proofs: Sequence[Term],
) -> dict[str, Any]:
    """Compute exact MDL compression ratio comparing standalone vs generic + 1-step proofs."""
    standalone_total = sum(ast_size(p) for p in standalone_proofs)
    generic_size = ast_size(generic_theorem_proof)
    inst_total = sum(ast_size(p) for p in instantiation_proofs)
    abstract_total = generic_size + inst_total
    ratio = (standalone_total / abstract_total) if abstract_total > 0 else 1.0
    return {
        "standalone_total_size": standalone_total,
        "generic_theorem_size": generic_size,
        "instantiation_total_size": inst_total,
        "abstract_total_size": abstract_total,
        "compression_ratio": ratio,
    }


# ---------------------------------------------------------------------------
# 2. Abstract structure extraction & generic theorem synthesis
# ---------------------------------------------------------------------------


def extract_abstract_structure(
    client: KernelClient,
    db: KnowledgeDB,
    thm1_name: str,
    thm2_name: str,
    abs_index: int = 1,
    *,
    step: int = 0,
) -> dict[str, Any] | None:
    """Lift two structurally analogous theorems over binary ops into ``MG.Abs.XXXX``.

    Commits the inductive structure, both concrete instances, and (when the
    generalized law is associative) a generic 4-element derived theorem plus
    1-step concrete instantiations to both ``KernelClient`` and ``KnowledgeDB``.
    """
    thm1 = db.get_declaration(thm1_name)
    thm2 = db.get_declaration(thm2_name)
    if thm1 is None or thm2 is None:
        return None

    au = anti_unify(thm1["type_ast"], thm2["type_ast"])
    if len(au.substitutions) != 1:
        return None

    hole_id, (sub1, sub2) = next(iter(au.substitutions.items()))
    if sub1.get("tag") != "const" or sub2.get("tag") != "const":
        return None
    op1_name, op2_name = sub1["name"], sub2["name"]
    if op1_name == op2_name:
        return None

    op1_decl = db.get_declaration(op1_name)
    op2_decl = db.get_declaration(op2_name)
    if op1_decl is None or op2_decl is None:
        return None

    carrier1 = _parse_binary_op_carrier(op1_decl["type_ast"])
    carrier2 = _parse_binary_op_carrier(op2_decl["type_ast"])
    if carrier1 is None or carrier2 is None:
        return None
    if canonical_json(carrier1) != canonical_json(carrier2):
        return None
    carrier_const = carrier1

    # Build 1-constructor inductive abstract structure MG.Abs.XXXX : Type 1
    abs_name = f"MG.Abs.{abs_index:04d}"
    ctor_name = f"{abs_name}.mk"
    op_binder_ty = arrow(bvar(0), arrow(bvar(0), bvar(0)))
    law_ast = _abstract_law_from_template(au.template, carrier_const, hole_id)
    ctor_type = forall_(
        TYPE0,
        forall_(
            op_binder_ty,
            forall_(law_ast, const(abs_name), name="law"),
            name="op",
        ),
        name="carrier",
    )

    ind_spec = inductive_decl(abs_name, TYPE1, [(ctor_name, ctor_type)], num_params=0)
    ind_res = client.check_decl(ind_spec, commit=True)
    if not ind_res.get("ok"):
        return None

    db.record_declaration(
        "inductive",
        abs_name,
        TYPE1,
        value_ast={"ctors": [{"name": ctor_name, "type": ctor_type}]},
        used_axioms=ind_res.get("used_axioms", []),
        step_discovered=step,
        origin="abstraction",
        dependencies=[(thm1_name, "generalizes"), (thm2_name, "generalizes")],
    )

    # Pack concrete instances MG.Inst.XXXX_1 and MG.Inst.XXXX_2
    instances: list[dict[str, Any]] = []
    for idx, (op_name, thm_name) in enumerate(((op1_name, thm1_name), (op2_name, thm2_name)), 1):
        inst_name = f"MG.Inst.{abs_index:04d}_{idx}"
        inst_val = apps(const(ctor_name), carrier_const, const(op_name), const(thm_name))
        inst_res = client.check_decl(define_decl(inst_name, const(abs_name), inst_val), commit=True)
        if not inst_res.get("ok"):
            return None
        db.record_declaration(
            "def",
            inst_name,
            const(abs_name),
            value_ast=inst_val,
            used_axioms=inst_res.get("used_axioms", []),
            step_discovered=step,
            origin="abstraction",
            dependencies=[
                (abs_name, "instance_of"),
                (op_name, "proof_uses"),
                (thm_name, "proof_uses"),
            ],
        )
        instances.append(
            {
                "name": inst_name,
                "op": op_name,
                "theorem": thm_name,
                "used_axioms": inst_res.get("used_axioms", []),
            }
        )

    result: dict[str, Any] = {
        "name": abs_name,
        "ctor": ctor_name,
        "carrier": carrier_const["name"],
        "source_theorems": [thm1_name, thm2_name],
        "ops": [op1_name, op2_name],
        "similarity": au.similarity,
        "used_axioms": ind_res.get("used_axioms", []),
        "instances": instances,
        "derived_theorems": [],
        "compression": None,
    }

    # If the generalized law is associative-shaped, synthesize MG.AbsT.XXXX_assoc4
    orientation = _detect_assoc_orientation(law_ast)
    if orientation is not None:
        use_helper = db.get_declaration(EQ_TRANS_NAME) is not None
        rec_name = f"{abs_name}.rec"
        abs_thm_name = f"MG.AbsT.{abs_index:04d}_assoc4"

        # Type: ∀ s : Abs, Abs.rec.{1} (fun _ => Prop) (fun c op _ => Assoc4 c op) s
        type_motive = lam(const(abs_name), PROP, name="_")
        type_minor = lam(
            TYPE0,
            lam(
                op_binder_ty,
                lam(law_ast, _build_assoc4_prop(bvar(2), bvar(1), orientation), name="law"),
                name="op",
            ),
            name="carrier",
        )
        abs_thm_body_ty = apps(const(rec_name, [1]), type_motive, type_minor, bvar(0))
        abs_thm_ty = forall_(const(abs_name), abs_thm_body_ty, name="s")

        # Proof: fun s : Abs => Abs.rec.{0} (fun s' => <body_ty>) (fun c op law => <pf>) s
        pf_motive = lam(const(abs_name), abs_thm_body_ty, name="s")
        pf_minor = lam(
            TYPE0,
            lam(
                op_binder_ty,
                lam(
                    law_ast,
                    _build_assoc4_proof_body(
                        bvar(2), bvar(1), bvar(0), orientation, use_helper=use_helper
                    ),
                    name="law",
                ),
                name="op",
            ),
            name="carrier",
        )
        abs_thm_val = lam(
            const(abs_name),
            apps(const(rec_name, [0]), pf_motive, pf_minor, bvar(0)),
            name="s",
        )

        abs_thm_res = client.check_decl(
            prove_decl(abs_thm_name, abs_thm_ty, abs_thm_val), commit=True
        )
        if abs_thm_res.get("ok"):
            abs_deps: list[tuple[str, str]] = [(abs_name, "type_uses")]
            if use_helper:
                abs_deps.append((EQ_TRANS_NAME, "proof_uses"))
            db.record_declaration(
                "theorem",
                abs_thm_name,
                abs_thm_ty,
                value_ast=abs_thm_val,
                used_axioms=abs_thm_res.get("used_axioms", []),
                step_discovered=step,
                origin="abstraction",
                dependencies=abs_deps,
            )
            result["derived_theorems"].append(
                {
                    "name": abs_thm_name,
                    "kind": "generic",
                    "used_axioms": abs_thm_res.get("used_axioms", []),
                }
            )

            # Instantiate to both concrete instances as 1-step applications
            inst_proofs: list[Term] = []
            standalone_proofs: list[Term] = []
            for idx, inst in enumerate(instances, 1):
                inst_thm_name = f"MG.InstT.{abs_index:04d}_{idx}"
                op_c = const(inst["op"])
                inst_thm_ty = _build_assoc4_prop(carrier_const, op_c, orientation)
                inst_thm_val = app(const(abs_thm_name), const(inst["name"]))
                inst_thm_res = client.check_decl(
                    prove_decl(inst_thm_name, inst_thm_ty, inst_thm_val), commit=True
                )
                if inst_thm_res.get("ok"):
                    db.record_declaration(
                        "theorem",
                        inst_thm_name,
                        inst_thm_ty,
                        value_ast=inst_thm_val,
                        used_axioms=inst_thm_res.get("used_axioms", []),
                        step_discovered=step,
                        origin="abstraction",
                        dependencies=[
                            (abs_thm_name, "proof_uses"),
                            (inst["name"], "proof_uses"),
                        ],
                    )
                    inst_proofs.append(inst_thm_val)
                    standalone_proofs.append(
                        _build_assoc4_proof_body(
                            carrier_const,
                            op_c,
                            const(inst["theorem"]),
                            orientation,
                            use_helper=use_helper,
                        )
                    )
                    result["derived_theorems"].append(
                        {
                            "name": inst_thm_name,
                            "kind": "instantiated",
                            "instance": inst["name"],
                            "used_axioms": inst_thm_res.get("used_axioms", []),
                        }
                    )

            if inst_proofs:
                result["compression"] = measure_compression(
                    standalone_proofs, abs_thm_val, inst_proofs
                )

    return result


# ---------------------------------------------------------------------------
# 3. Premise minimization
# ---------------------------------------------------------------------------


def minimize_premises(
    client: KernelClient,
    db: KnowledgeDB,
    thm_name: str,
    *,
    step: int = 0,
) -> dict[str, Any] | None:
    """Strip unused leading ``forall``/``lam`` binders and verify via ``KernelClient``."""
    thm = db.get_declaration(thm_name)
    if thm is None or thm["kind"] != "theorem" or thm["value_ast"] is None:
        return None

    def _strip(ty: Term, val: Term) -> tuple[Term, Term, int]:
        if ty.get("tag") != "forall" or val.get("tag") != "lam":
            return ty, val, 0
        # First recursively strip any unused binders deeper in the leading prefix
        inner_ty, inner_val, inner_count = _strip(ty["body"], val["body"])
        if not _uses_bvar(inner_ty, 0) and not _uses_bvar(inner_val, 0):
            return (
                shift_bvars(inner_ty, -1, cutoff=0),
                shift_bvars(inner_val, -1, cutoff=0),
                inner_count + 1,
            )
        new_ty = dict(ty)
        new_ty["body"] = inner_ty
        new_val = dict(val)
        new_val["body"] = inner_val
        return new_ty, new_val, inner_count

    new_ty, new_val, stripped = _strip(thm["type_ast"], thm["value_ast"])
    if stripped == 0:
        return {
            "minimized": False,
            "stripped": 0,
            "name": thm_name,
            "original_size": ast_size(thm["type_ast"]) + ast_size(thm["value_ast"]),
        }

    min_name = f"{thm_name}_min"
    suffix = 1
    while db.get_declaration(min_name) is not None:
        suffix += 1
        min_name = f"{thm_name}_min{suffix}"

    res = client.check_decl(
        prove_decl(min_name, new_ty, new_val, level_params=thm["level_params"]),
        commit=True,
    )
    if not res.get("ok"):
        return {
            "minimized": False,
            "stripped": 0,
            "name": thm_name,
            "error": res.get("error", "kernel rejected minimized theorem"),
        }

    db.record_declaration(
        "theorem",
        min_name,
        new_ty,
        value_ast=new_val,
        level_params=thm["level_params"],
        used_axioms=res.get("used_axioms", []),
        step_discovered=step,
        origin="abstraction",
        dependencies=[(thm_name, "generalizes")],
    )
    return {
        "minimized": True,
        "stripped": stripped,
        "name": min_name,
        "original_name": thm_name,
        "original_size": ast_size(thm["type_ast"]) + ast_size(thm["value_ast"]),
        "minimized_size": ast_size(new_ty) + ast_size(new_val),
        "used_axioms": res.get("used_axioms", []),
    }


# ---------------------------------------------------------------------------
# 3b. Structure composition (associative structure + identity laws)
# ---------------------------------------------------------------------------


def _unpack_apps(term: Term) -> tuple[Term, list[Term]]:
    """Unpack left-nested ``app`` spine into ``(head, [arg1, ..., argN])``."""
    args: list[Term] = []
    cur = term
    while cur.get("tag") == "app":
        args.append(cur["arg"])
        cur = cur["fn"]
    args.reverse()
    return cur, args


def _has_free_bvar(term: Term, depth: int = 0) -> bool:
    """Return True if ``term`` contains any free de Bruijn variable (``idx >= depth``)."""
    tag = term.get("tag")
    if tag == "bvar":
        return term["idx"] >= depth
    if tag in ("sort", "const", "hole"):
        return False
    if tag == "app":
        return _has_free_bvar(term["fn"], depth) or _has_free_bvar(term["arg"], depth)
    if tag in ("lam", "forall"):
        return _has_free_bvar(term["binderType"], depth) or _has_free_bvar(
            term["body"], depth + 1
        )
    if tag == "let":
        return (
            _has_free_bvar(term["type"], depth)
            or _has_free_bvar(term["val"], depth)
            or _has_free_bvar(term["body"], depth + 1)
        )
    return True


def _detect_identity_law(type_ast: Term) -> tuple[str, Term, str, Term, str] | None:
    """Detect ``∀ x : C, Eq.{1} C (op x e) x`` (right) or ``(op e x) x`` (left).

    Returns ``(side, carrier, op_name, identity_term, orientation)`` or ``None``.
    """
    if type_ast.get("tag") != "forall":
        return None
    carrier = type_ast["binderType"]
    if carrier.get("tag") != "const":
        return None

    head, args = _unpack_apps(type_ast["body"])
    if (
        head.get("tag") != "const"
        or head.get("name") != EQ_NAME
        or head.get("levels", []) != [1]
        or len(args) != 3
    ):
        return None
    if canonical_json(args[0]) != canonical_json(carrier):
        return None

    x_var = bvar(0)
    if args[2] == x_var:
        orient = "ltr"
        op_app = args[1]
    elif args[1] == x_var:
        orient = "rtl"
        op_app = args[2]
    else:
        return None

    op_head, op_args = _unpack_apps(op_app)
    if op_head.get("tag") != "const" or len(op_args) != 2:
        return None
    op_name = op_head["name"]

    if op_args[0] == x_var and not _has_free_bvar(op_args[1]):
        return ("right", carrier, op_name, op_args[1], orient)
    if op_args[1] == x_var and not _has_free_bvar(op_args[0]):
        return ("left", carrier, op_name, op_args[0], orient)
    return None


def _build_id_law_binder(
    carrier_idx: int,
    op_idx: int,
    e_idx: int,
    side: str,
    orient: str,
) -> Term:
    """Build ``∀ x : carrier, Eq.{1} carrier (op x e) x`` (or left / rtl) at binder depth."""
    c_inner = bvar(carrier_idx + 1)
    op_inner = bvar(op_idx + 1)
    e_inner = bvar(e_idx + 1)
    x_inner = bvar(0)
    op_term = apps(op_inner, x_inner, e_inner) if side == "right" else apps(op_inner, e_inner, x_inner)
    body = (
        apps(const(EQ_NAME, [1]), c_inner, op_term, x_inner)
        if orient == "ltr"
        else apps(const(EQ_NAME, [1]), c_inner, x_inner, op_term)
    )
    return forall_(bvar(carrier_idx), body, name="x")


def _build_id_unique_prop(carrier: Term, op: Term, e: Term) -> Term:
    """Build ``∀ (e' : carrier), (∀ x : carrier, Eq.{1} carrier (op e' x) x) → Eq.{1} carrier e' e``."""
    c1 = shift_bvars(carrier, 1, 0)
    c2 = shift_bvars(carrier, 2, 0)
    op2 = shift_bvars(op, 2, 0)
    e2 = shift_bvars(e, 2, 0)
    h_left_ty = forall_(
        c1,
        apps(const(EQ_NAME, [1]), c2, apps(op2, bvar(1), bvar(0)), bvar(0)),
        name="x",
    )
    concl = apps(const(EQ_NAME, [1]), c2, bvar(1), e2)
    return forall_(carrier, forall_(h_left_ty, concl, name="h_left"), name="e'")


def _build_id_unique_proof_body(
    carrier: Term,
    op: Term,
    e: Term,
    id_right: Term,
    right_orient: str,
    *,
    use_trans_helper: bool,
    use_symm_helper: bool,
) -> Term:
    """Build ``fun (e' : carrier) (h_left : ∀ x, Eq (op e' x) x) => <proof of Eq e' e>``."""
    c1 = shift_bvars(carrier, 1, 0)
    c2 = shift_bvars(carrier, 2, 0)
    op2 = shift_bvars(op, 2, 0)
    e2 = shift_bvars(e, 2, 0)
    id_right2 = shift_bvars(id_right, 2, 0)
    h_left_ty = forall_(
        c1,
        apps(const(EQ_NAME, [1]), c2, apps(op2, bvar(1), bvar(0)), bvar(0)),
        name="x",
    )
    e_prime = bvar(1)
    h_left_prime = bvar(0)
    mid = apps(op2, e_prime, e2)
    h_right_inst = app(id_right2, e_prime)
    step1 = (
        _eq_symm_term(c2, mid, e_prime, h_right_inst, use_helper=use_symm_helper)
        if right_orient == "ltr"
        else h_right_inst
    )
    step2 = app(h_left_prime, e2)
    pf = _eq_trans_term(c2, e_prime, mid, e2, step1, step2, use_helper=use_trans_helper)
    return lam(carrier, lam(h_left_ty, pf, name="h_left"), name="e'")


def compose_monoid_structures(
    client: KernelClient,
    db: KnowledgeDB,
    step: int = 0,
) -> list[dict[str, Any]]:
    """Compose associative structures ``MG.Abs.XXXX`` with proved left/right identity laws.

    Lifts ``(carrier, op, e, assoc, id_right, id_left)`` into ``MG.Comp.XXXX : Type 1``,
    packs concrete instances ``MG.CompInst.XXXX_k``, proves generic identity uniqueness
    ``MG.CompT.XXXX_id_unique``, and instantiates ``MG.CompInstT.XXXX_k``.
    """
    # 1. Index proved right/left identity theorems by (carrier_key, op_name, e_key)
    right_ids: dict[tuple[str, str, str], tuple[str, Term, str]] = {}
    left_ids: dict[tuple[str, str, str], tuple[str, Term, str]] = {}
    for thm in db.list_declarations(kind="theorem"):
        if thm["origin"] == "abstraction" or thm["name"].startswith("MG.H."):
            continue
        parsed = _detect_identity_law(thm["type_ast"])
        if parsed is None:
            continue
        side, carrier, op_name, e_term, orient = parsed
        key = (canonical_json(carrier), op_name, canonical_json(e_term))
        if side == "right" and key not in right_ids:
            right_ids[key] = (thm["name"], e_term, orient)
        elif side == "left" and key not in left_ids:
            left_ids[key] = (thm["name"], e_term, orient)

    if not right_ids or not left_ids:
        return []

    # 2. Scan existing associative MG.Abs.XXXX structures and their concrete MG.Inst.XXXX_k
    all_defs = db.list_declarations(kind="def")
    existing_comps = [
        d for d in db.list_declarations(kind="inductive") if d["name"].startswith("MG.Comp.")
    ]
    seen_comp_keys: set[str] = set()
    for comp_d in existing_comps:
        val = comp_d.get("value_ast") or {}
        ctors = val.get("ctors") or []
        if ctors:
            seen_comp_keys.add(canonical_json(ctors[0]["type"]).replace(comp_d["name"], "_"))
    next_comp_idx = len(existing_comps) + 1

    use_trans_helper = db.get_declaration(EQ_TRANS_NAME) is not None
    use_symm_helper = db.get_declaration(EQ_SYMM_NAME) is not None
    composed_results: list[dict[str, Any]] = []

    for abs_d in db.list_declarations(kind="inductive"):
        abs_name = abs_d["name"]
        if not abs_name.startswith("MG.Abs."):
            continue
        ctors = (abs_d.get("value_ast") or {}).get("ctors") or []
        if len(ctors) != 1:
            continue
        abs_ctor_name = ctors[0]["name"]
        abs_ctor_ty = ctors[0]["type"]
        try:
            law_ast = abs_ctor_ty["body"]["body"]["binderType"]
        except (KeyError, TypeError):
            continue
        if _detect_assoc_orientation(law_ast) is None:
            continue

        # Collect concrete instances of abs_name that also have both right & left identity
        # Grouped by (right_orient, left_orient) so all instances share one constructor type.
        grouped: dict[tuple[str, str], list[dict[str, Any]]] = {}
        for inst_d in all_defs:
            if not inst_d["name"].startswith("MG.Inst."):
                continue
            inst_ty = inst_d.get("type_ast") or {}
            if inst_ty.get("tag") != "const" or inst_ty.get("name") != abs_name:
                continue
            inst_val = inst_d.get("value_ast")
            if inst_val is None:
                continue
            head, args = _unpack_apps(inst_val)
            if head.get("tag") != "const" or head.get("name") != abs_ctor_name or len(args) != 3:
                continue
            carrier_const, op_const, assoc_const = args
            if (
                carrier_const.get("tag") != "const"
                or op_const.get("tag") != "const"
                or assoc_const.get("tag") != "const"
            ):
                continue
            c_key = canonical_json(carrier_const)
            op_name = op_const["name"]
            assoc_thm = assoc_const["name"]

            for (rk_c, rk_op, rk_e), (r_thm, e_term, r_orient) in right_ids.items():
                if rk_c != c_key or rk_op != op_name:
                    continue
                left_match = left_ids.get((rk_c, rk_op, rk_e))
                if left_match is None:
                    continue
                l_thm, _e_term_l, l_orient = left_match
                grouped.setdefault((r_orient, l_orient), []).append(
                    {
                        "carrier": carrier_const,
                        "op": op_name,
                        "e": e_term,
                        "assoc_thm": assoc_thm,
                        "id_right_thm": r_thm,
                        "id_left_thm": l_thm,
                    }
                )

        # 3. Synthesize MG.Comp.XXXX for each matched orientation group
        for (r_orient, l_orient), matches in grouped.items():
            comp_name = f"MG.Comp.{next_comp_idx:04d}"
            comp_ctor_name = f"{comp_name}.mk"
            op_binder_ty = arrow(bvar(0), arrow(bvar(0), bvar(0)))
            assoc_binder_ty = shift_bvars(law_ast, 1, cutoff=0)
            id_right_binder_ty = _build_id_law_binder(3, 2, 1, "right", r_orient)
            id_left_binder_ty = _build_id_law_binder(4, 3, 2, "left", l_orient)
            comp_ctor_ty = forall_(
                TYPE0,
                forall_(
                    op_binder_ty,
                    forall_(
                        bvar(1),
                        forall_(
                            assoc_binder_ty,
                            forall_(
                                id_right_binder_ty,
                                forall_(id_left_binder_ty, const(comp_name), name="id_left"),
                                name="id_right",
                            ),
                            name="assoc",
                        ),
                        name="e",
                    ),
                    name="op",
                ),
                name="carrier",
            )
            # Check structural signature (replacing comp_name with placeholder) for idempotence
            sig_key = canonical_json(
                forall_(
                    TYPE0,
                    forall_(
                        op_binder_ty,
                        forall_(
                            bvar(1),
                            forall_(
                                assoc_binder_ty,
                                forall_(
                                    id_right_binder_ty,
                                    forall_(id_left_binder_ty, const("_"), name="id_left"),
                                    name="id_right",
                                ),
                                name="assoc",
                            ),
                            name="e",
                        ),
                        name="op",
                    ),
                    name="carrier",
                )
            )
            if sig_key in seen_comp_keys:
                continue

            ind_spec = inductive_decl(
                comp_name, TYPE1, [(comp_ctor_name, comp_ctor_ty)], num_params=0
            )
            ind_res = client.check_decl(ind_spec, commit=True)
            if not ind_res.get("ok"):
                continue

            gen_deps: list[tuple[str, str]] = [(abs_name, "generalizes")]
            seen_dep_names: set[str] = {abs_name}
            for m in matches:
                for thm_n in (m["id_right_thm"], m["id_left_thm"]):
                    if thm_n not in seen_dep_names:
                        seen_dep_names.add(thm_n)
                        gen_deps.append((thm_n, "generalizes"))

            db.record_declaration(
                "inductive",
                comp_name,
                TYPE1,
                value_ast={"ctors": [{"name": comp_ctor_name, "type": comp_ctor_ty}]},
                used_axioms=ind_res.get("used_axioms", []),
                step_discovered=step,
                origin="abstraction",
                dependencies=gen_deps,
            )
            seen_comp_keys.add(sig_key)

            # 4. Pack concrete instances MG.CompInst.XXXX_k
            comp_instances: list[dict[str, Any]] = []
            for idx, m in enumerate(matches, 1):
                inst_name = f"MG.CompInst.{next_comp_idx:04d}_{idx}"
                inst_val = apps(
                    const(comp_ctor_name),
                    m["carrier"],
                    const(m["op"]),
                    m["e"],
                    const(m["assoc_thm"]),
                    const(m["id_right_thm"]),
                    const(m["id_left_thm"]),
                )
                inst_res = client.check_decl(
                    define_decl(inst_name, const(comp_name), inst_val), commit=True
                )
                if not inst_res.get("ok"):
                    continue
                db.record_declaration(
                    "def",
                    inst_name,
                    const(comp_name),
                    value_ast=inst_val,
                    used_axioms=inst_res.get("used_axioms", []),
                    step_discovered=step,
                    origin="abstraction",
                    dependencies=[
                        (comp_name, "instance_of"),
                        (m["op"], "proof_uses"),
                        (m["assoc_thm"], "proof_uses"),
                        (m["id_right_thm"], "proof_uses"),
                        (m["id_left_thm"], "proof_uses"),
                    ],
                )
                comp_instances.append(
                    {
                        "name": inst_name,
                        "carrier": m["carrier"],
                        "op": m["op"],
                        "e": m["e"],
                        "assoc_thm": m["assoc_thm"],
                        "id_right_thm": m["id_right_thm"],
                        "id_left_thm": m["id_left_thm"],
                        "used_axioms": inst_res.get("used_axioms", []),
                    }
                )

            # 5. Synthesize generic identity-uniqueness theorem MG.CompT.XXXX_id_unique
            comp_derived: list[dict[str, Any]] = []
            rec_name = f"{comp_name}.rec"
            comp_thm_name = f"MG.CompT.{next_comp_idx:04d}_id_unique"

            type_motive = lam(const(comp_name), PROP, name="_")
            type_minor = lam(
                TYPE0,
                lam(
                    op_binder_ty,
                    lam(
                        bvar(1),
                        lam(
                            assoc_binder_ty,
                            lam(
                                id_right_binder_ty,
                                lam(
                                    id_left_binder_ty,
                                    _build_id_unique_prop(bvar(5), bvar(4), bvar(3)),
                                    name="_",
                                ),
                                name="_",
                            ),
                            name="_",
                        ),
                        name="e",
                    ),
                    name="op",
                ),
                name="carrier",
            )
            comp_thm_body_ty = apps(const(rec_name, [1]), type_motive, type_minor, bvar(0))
            comp_thm_ty = forall_(const(comp_name), comp_thm_body_ty, name="m")

            pf_motive = lam(const(comp_name), comp_thm_body_ty, name="m")
            pf_minor = lam(
                TYPE0,
                lam(
                    op_binder_ty,
                    lam(
                        bvar(1),
                        lam(
                            assoc_binder_ty,
                            lam(
                                id_right_binder_ty,
                                lam(
                                    id_left_binder_ty,
                                    _build_id_unique_proof_body(
                                        bvar(5),
                                        bvar(4),
                                        bvar(3),
                                        bvar(1),
                                        r_orient,
                                        use_trans_helper=use_trans_helper,
                                        use_symm_helper=use_symm_helper,
                                    ),
                                    name="id_left",
                                ),
                                name="id_right",
                            ),
                            name="assoc",
                        ),
                        name="e",
                    ),
                    name="op",
                ),
                name="carrier",
            )
            comp_thm_val = lam(
                const(comp_name),
                apps(const(rec_name, [0]), pf_motive, pf_minor, bvar(0)),
                name="m",
            )

            comp_thm_res = client.check_decl(
                prove_decl(comp_thm_name, comp_thm_ty, comp_thm_val), commit=True
            )
            if comp_thm_res.get("ok"):
                thm_deps: list[tuple[str, str]] = [(comp_name, "type_uses")]
                if use_trans_helper:
                    thm_deps.append((EQ_TRANS_NAME, "proof_uses"))
                if use_symm_helper and r_orient == "ltr":
                    thm_deps.append((EQ_SYMM_NAME, "proof_uses"))
                db.record_declaration(
                    "theorem",
                    comp_thm_name,
                    comp_thm_ty,
                    value_ast=comp_thm_val,
                    used_axioms=comp_thm_res.get("used_axioms", []),
                    step_discovered=step,
                    origin="abstraction",
                    dependencies=thm_deps,
                )
                comp_derived.append(
                    {
                        "name": comp_thm_name,
                        "kind": "generic",
                        "used_axioms": comp_thm_res.get("used_axioms", []),
                    }
                )

                # 6. Instantiate MG.CompInstT.XXXX_k := MG.CompT.XXXX_id_unique MG.CompInst.XXXX_k
                for idx, inst in enumerate(comp_instances, 1):
                    inst_thm_name = f"MG.CompInstT.{next_comp_idx:04d}_{idx}"
                    inst_thm_ty = _build_id_unique_prop(
                        inst["carrier"], const(inst["op"]), inst["e"]
                    )
                    inst_thm_val = app(const(comp_thm_name), const(inst["name"]))
                    inst_thm_res = client.check_decl(
                        prove_decl(inst_thm_name, inst_thm_ty, inst_thm_val), commit=True
                    )
                    if inst_thm_res.get("ok"):
                        db.record_declaration(
                            "theorem",
                            inst_thm_name,
                            inst_thm_ty,
                            value_ast=inst_thm_val,
                            used_axioms=inst_thm_res.get("used_axioms", []),
                            step_discovered=step,
                            origin="abstraction",
                            dependencies=[
                                (comp_thm_name, "proof_uses"),
                                (inst["name"], "proof_uses"),
                            ],
                        )
                        comp_derived.append(
                            {
                                "name": inst_thm_name,
                                "kind": "instantiated",
                                "instance": inst["name"],
                                "used_axioms": inst_thm_res.get("used_axioms", []),
                            }
                        )

            composed_results.append(
                {
                    "name": comp_name,
                    "ctor": comp_ctor_name,
                    "source_abstraction": abs_name,
                    "carrier": matches[0]["carrier"]["name"],
                    "used_axioms": ind_res.get("used_axioms", []),
                    "instances": [
                        {
                            "name": inst["name"],
                            "op": inst["op"],
                            "assoc_thm": inst["assoc_thm"],
                            "id_right_thm": inst["id_right_thm"],
                            "id_left_thm": inst["id_left_thm"],
                            "used_axioms": inst["used_axioms"],
                        }
                        for inst in comp_instances
                    ],
                    "derived_theorems": comp_derived,
                }
            )
            next_comp_idx += 1

    return composed_results


# ---------------------------------------------------------------------------
# 4. AbstractionEngine
# ---------------------------------------------------------------------------


class AbstractionEngine:
    """Discovers abstract structures across proved theorems in a KnowledgeDB."""

    def __init__(self, *, min_similarity: float = 0.7) -> None:
        self.min_similarity = min_similarity

    def discover_abstractions(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        max_abstractions: int = 3,
        *,
        step: int = 0,
    ) -> dict[str, Any]:
        """Scan proved theorem pairs and extract up to ``max_abstractions`` structures."""
        theorems = [
            d
            for d in db.list_declarations(kind="theorem")
            if d["origin"] != "abstraction" and not d["name"].startswith("MG.H.")
        ]

        # Collect candidate pairs with a single differing binary-op hole
        candidates: list[tuple[int, float, str, str, str]] = []
        for i in range(len(theorems)):
            for j in range(i + 1, len(theorems)):
                t1, t2 = theorems[i], theorems[j]
                au = anti_unify(t1["type_ast"], t2["type_ast"])
                if au.similarity < self.min_similarity or len(au.substitutions) != 1:
                    continue
                hole_id, (sub1, sub2) = next(iter(au.substitutions.items()))
                if sub1.get("tag") != "const" or sub2.get("tag") != "const":
                    continue
                if sub1["name"] == sub2["name"]:
                    continue
                op1_d = db.get_declaration(sub1["name"])
                op2_d = db.get_declaration(sub2["name"])
                if op1_d is None or op2_d is None:
                    continue
                c1 = _parse_binary_op_carrier(op1_d["type_ast"])
                c2 = _parse_binary_op_carrier(op2_d["type_ast"])
                if c1 is None or c2 is None or canonical_json(c1) != canonical_json(c2):
                    continue
                law_ast = _abstract_law_from_template(au.template, c1, hole_id)
                is_assoc = 1 if _detect_assoc_orientation(law_ast) is not None else 0
                law_key = canonical_json(law_ast)
                candidates.append((is_assoc, au.similarity, t1["name"], t2["name"], law_key))

        # Prioritize associative laws, then highest similarity
        candidates.sort(key=lambda item: (item[0], item[1]), reverse=True)

        existing_abs = [
            d for d in db.list_declarations(kind="inductive") if d["name"].startswith("MG.Abs.")
        ]
        next_idx = len(existing_abs) + 1

        seen_laws: set[str] = set()
        abstractions: list[dict[str, Any]] = []
        instances: list[dict[str, Any]] = []
        derived_theorems: list[dict[str, Any]] = []
        compression_ratios: dict[str, dict[str, Any]] = {}

        for _is_assoc, _sim, name1, name2, law_key in candidates:
            if len(abstractions) >= max_abstractions:
                break
            if law_key in seen_laws:
                continue
            extracted = extract_abstract_structure(
                client, db, name1, name2, abs_index=next_idx, step=step
            )
            if extracted is None:
                continue
            seen_laws.add(law_key)
            next_idx += 1
            abstractions.append(extracted)
            instances.extend(extracted["instances"])
            derived_theorems.extend(extracted["derived_theorems"])
            if extracted["compression"] is not None:
                compression_ratios[extracted["name"]] = extracted["compression"]

        composed_structures = compose_monoid_structures(client, db, step=step)

        return {
            "abstractions": abstractions,
            "instances": instances,
            "derived_theorems": derived_theorems,
            "compression_ratios": compression_ratios,
            "composed_structures": composed_structures,
        }


# ---------------------------------------------------------------------------
# 5. Schema-agnostic generic anti-unification clustering & law pretty-printer
# ---------------------------------------------------------------------------

NAT_NAME = "MG.F2.Nat"
NAT_ZERO_NAME = "MG.F2.Nat.zero"
NAT_SUCC_NAME = "MG.F2.Nat.succ"


def _parse_op_arity_and_carrier(type_ast: Term) -> tuple[int, Term] | None:
    """If ``type_ast`` is unary ``C -> C`` or binary ``C -> C -> C``, return ``(arity, C)``."""
    if type_ast.get("tag") != "forall":
        return None
    c0 = type_ast["binderType"]
    if c0.get("tag") != "const":
        return None
    c0_key = canonical_json(c0)
    body1 = type_ast["body"]

    # Unary: C -> C
    if body1.get("tag") == "const" and canonical_json(body1) == c0_key:
        return (1, c0)

    # Binary: C -> C -> C
    if body1.get("tag") == "forall":
        c1 = body1["binderType"]
        body2 = body1["body"]
        if (
            c1.get("tag") == "const"
            and body2.get("tag") == "const"
            and canonical_json(c1) == c0_key
            and canonical_json(body2) == c0_key
        ):
            return (2, c0)

    return None


def _lookup_op_arity_and_carrier(db: KnowledgeDB, term: Term) -> tuple[int, Term] | None:
    """Resolve a constant term to ``(arity, carrier_const)`` for nullary/unary/binary ops."""
    if term.get("tag") != "const" or term.get("levels"):
        return None
    name = term["name"]
    decl = db.get_declaration(name)
    if decl is not None:
        parsed = _parse_op_arity_and_carrier(decl["type_ast"])
        if parsed is not None:
            return parsed
        if decl["type_ast"].get("tag") == "const" and not decl["type_ast"].get("levels"):
            return (0, decl["type_ast"])
        return None
    if name == NAT_ZERO_NAME:
        return (0, const(NAT_NAME))
    if name == NAT_SUCC_NAME:
        return (1, const(NAT_NAME))
    return None


def _op_binder_type_for_arity(carrier_idx: int, arity: int) -> Term:
    """Build ``C`` (arity 0), ``C -> C`` (arity 1), or ``C -> C -> C`` (arity 2) where ``C = bvar(carrier_idx)``."""
    c = bvar(carrier_idx)
    if arity == 0:
        return c
    if arity == 1:
        return arrow(c, c)
    if arity == 2:
        return arrow(c, arrow(c, c))
    raise ValueError(f"Unsupported operator arity: {arity}")


def _classify_op_binder_type(binder_type: Term, carrier_idx: int) -> int | None:
    """Return arity ``k >= 0`` if ``binder_type`` is ``C -> ... -> C`` (``k`` arrows) for ``C = bvar(carrier_idx)``."""
    cur = binder_type
    arity = 0
    while cur.get("tag") == "forall":
        bt = cur["binderType"]
        if bt.get("tag") != "bvar" or bt["idx"] != carrier_idx + arity:
            return None
        cur = cur["body"]
        arity += 1
    if cur.get("tag") == "bvar" and cur["idx"] == carrier_idx + arity:
        return arity
    return None


def _collect_shared_carrier_consts(
    template: Term,
    carrier_const: Term,
    db: KnowledgeDB,
) -> list[tuple[Term, int]]:
    """Collect distinct carrier-typed concrete constants (0/1/2-ary) still present in ``template``."""
    carrier_key = canonical_json(carrier_const)
    seen: dict[str, tuple[Term, int]] = {}

    def _scan(node: Term) -> None:
        tag = node.get("tag")
        if tag == "const":
            key = canonical_json(node)
            if key == carrier_key or node.get("name", "").startswith("MG.F1."):
                return
            if key not in seen:
                info = _lookup_op_arity_and_carrier(db, node)
                if info is not None and canonical_json(info[1]) == carrier_key:
                    seen[key] = (node, info[0])
            return
        if tag == "app":
            _scan(node["fn"])
            _scan(node["arg"])
        elif tag in ("lam", "forall"):
            _scan(node["binderType"])
            _scan(node["body"])
        elif tag == "let":
            _scan(node["type"])
            _scan(node["val"])
            _scan(node["body"])

    _scan(template)
    return list(seen.values())


def _abstract_law_from_multi_hole_template(
    template: Term,
    carrier_const: Term,
    hole_ids: Sequence[int],
    extra_consts: Sequence[Term] = (),
) -> Term:
    """Lift a template over ``carrier_const``, ``hole_ids``, and ``extra_consts`` under ``(carrier, op_0, ..., op_{k-1})``.

    At depth 0: ``carrier`` is ``bvar(k)`` and ``op_i`` is ``bvar(k - 1 - i)``.
    """
    k = len(hole_ids) + len(extra_consts)
    hole_to_bvar = {hid: k - 1 - i for i, hid in enumerate(hole_ids)}
    const_to_bvar = {
        canonical_json(c): k - 1 - (len(hole_ids) + j) for j, c in enumerate(extra_consts)
    }
    carrier_key = canonical_json(carrier_const)

    def _walk(node: Term, depth: int) -> Term:
        tag = node.get("tag")
        if tag == "hole":
            hid = node["id"]
            if hid not in hole_to_bvar:
                raise ValueError(f"Unexpected hole id {hid} in template")
            return bvar(depth + hole_to_bvar[hid])
        nkey = canonical_json(node)
        if nkey == carrier_key:
            return bvar(depth + k)
        if nkey in const_to_bvar:
            return bvar(depth + const_to_bvar[nkey])
        if tag in ("sort", "const", "bvar"):
            return dict(node)
        if tag == "app":
            return {"tag": "app", "fn": _walk(node["fn"], depth), "arg": _walk(node["arg"], depth)}
        if tag in ("lam", "forall"):
            out = dict(node)
            out["binderType"] = _walk(node["binderType"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        if tag == "let":
            out = dict(node)
            out["type"] = _walk(node["type"], depth)
            out["val"] = _walk(node["val"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        raise ValueError(f"Unsupported node in law template: {node!r}")

    return _walk(template, 0)


def _match_lifted_law(
    law_ast: Term,
    op_arities: Sequence[int],
    thm_type: Term,
    db: KnowledgeDB,
) -> tuple[Term, list[Term]] | None:
    """Match a concrete theorem ``thm_type`` against ``law_ast`` (under ``carrier, op_0, ..., op_{k-1}``).

    Returns ``(carrier_const, [op_0_const, ...])`` if matched and all concrete ops
    have the required arities over ``carrier_const``, else ``None``.
    """
    k = len(op_arities)
    bound_carrier: Term | None = None
    bound_ops: list[Term | None] = [None] * k

    def _match(pat: Term, tgt: Term, depth: int) -> bool:
        nonlocal bound_carrier
        ptag = pat.get("tag")
        if ptag == "bvar":
            idx = pat["idx"]
            if idx < depth:
                return tgt.get("tag") == "bvar" and tgt.get("idx") == idx
            if idx == depth + k:
                if tgt.get("tag") != "const" or _has_free_bvar(tgt):
                    return False
                if bound_carrier is None:
                    bound_carrier = tgt
                    return True
                return canonical_json(bound_carrier) == canonical_json(tgt)
            if depth <= idx < depth + k:
                op_slot = (k - 1) - (idx - depth)
                if tgt.get("tag") != "const" or _has_free_bvar(tgt):
                    return False
                if bound_ops[op_slot] is None:
                    bound_ops[op_slot] = tgt
                    return True
                return canonical_json(bound_ops[op_slot]) == canonical_json(tgt)
            return False

        if ptag != tgt.get("tag"):
            return False
        if ptag == "sort":
            return pat.get("level") == tgt.get("level")
        if ptag == "const":
            return pat.get("name") == tgt.get("name") and pat.get("levels", []) == tgt.get("levels", [])
        if ptag == "app":
            return _match(pat["fn"], tgt["fn"], depth) and _match(pat["arg"], tgt["arg"], depth)
        if ptag in ("lam", "forall"):
            return _match(pat["binderType"], tgt["binderType"], depth) and _match(
                pat["body"], tgt["body"], depth + 1
            )
        if ptag == "let":
            return (
                _match(pat["type"], tgt["type"], depth)
                and _match(pat["val"], tgt["val"], depth)
                and _match(pat["body"], tgt["body"], depth + 1)
            )
        return False

    if not _match(law_ast, thm_type, 0):
        return None
    if bound_carrier is None or any(op is None for op in bound_ops):
        return None

    carrier_key = canonical_json(bound_carrier)
    resolved_ops: list[Term] = []
    for i, op_term in enumerate(bound_ops):
        assert op_term is not None
        info = _lookup_op_arity_and_carrier(db, op_term)
        if info is None:
            return None
        arity, c_term = info
        if arity != op_arities[i] or canonical_json(c_term) != carrier_key:
            return None
        resolved_ops.append(op_term)

    return bound_carrier, resolved_ops


def _unpack_gabs_ctor(ctor_type: Term) -> tuple[list[int], Term] | None:
    """Unpack ``MG.GAbs.XXXX.mk`` type into ``(op_arities, law_ast)``."""
    if ctor_type.get("tag") != "forall":
        return None
    if ctor_type["binderType"] != TYPE0:
        return None

    cur = ctor_type["body"]
    op_arities: list[int] = []
    pos = 1
    while cur.get("tag") == "forall":
        arity = _classify_op_binder_type(cur["binderType"], carrier_idx=pos - 1)
        if arity is not None and arity in (0, 1, 2):
            op_arities.append(arity)
            cur = cur["body"]
            pos += 1
        else:
            break

    if not op_arities or cur.get("tag") != "forall":
        return None
    law_ast = cur["binderType"]
    return op_arities, law_ast


def _pick_fresh_name(candidates: Sequence[str], used: set[str], fallback_prefix: str) -> str:
    for c in candidates:
        if c not in used:
            used.add(c)
            return c
    idx = 1
    while f"{fallback_prefix}{idx}" in used:
        idx += 1
    name = f"{fallback_prefix}{idx}"
    used.add(name)
    return name


def format_abstract_law(ctor_type: Term) -> str:
    """Pretty-print a 1-constructor abstract structure's ``ctor_type`` into readable math notation.

    Examples:
    - ``⟨A, f : A→A→A | ∀ x y z, f(f(x, y), z) = f(x, f(y, z))⟩``
    - ``⟨A, u : A→A, f : A→A→A | ∀ x y, u(f(x, y)) = f(u(x), y)⟩``
    - ``⟨A, u : A→A | ∀ x, u(u(x)) = x⟩``
    """
    # 1. Peel all outer forall binders
    binders: list[Term] = []
    cur = ctor_type
    while cur.get("tag") == "forall":
        binders.append(cur["binderType"])
        cur = cur["body"]

    if not binders or binders[0] != TYPE0:
        return canonical_json(ctor_type)

    env: list[str] = ["A"]
    used_names: set[str] = {"A"}
    sig_parts: list[str] = ["A"]
    law_entries: list[tuple[Term, list[str]]] = []

    for pos in range(1, len(binders)):
        bt = binders[pos]
        arity = _classify_op_binder_type(bt, carrier_idx=pos - 1)
        if arity is not None and not law_entries:
            if arity == 0:
                name = _pick_fresh_name(("e", "c"), used_names, "c")
                sig_parts.append(f"{name} : A")
            elif arity == 1:
                name = _pick_fresh_name(("u", "v", "w"), used_names, "u")
                sig_parts.append(f"{name} : A→A")
            elif arity == 2:
                name = _pick_fresh_name(("f", "g", "h"), used_names, "f")
                sig_parts.append(f"{name} : A→A→A")
            else:
                name = _pick_fresh_name(("f", "g", "h"), used_names, "f")
                sig_parts.append(f"{name} : {'→'.join(['A'] * (arity + 1))}")
            env.append(name)
        else:
            law_entries.append((bt, list(env)))
            env.append(f"_law{len(law_entries)}")

    def _pp_const(name: str) -> str:
        if name == NAT_ZERO_NAME:
            return "0"
        if name == NAT_SUCC_NAME:
            return "succ"
        if name == NAT_NAME:
            return "Nat"
        return name

    def _pp_term(term: Term, local_env: list[str], local_used: set[str]) -> str:
        tag = term.get("tag")
        if tag == "bvar":
            idx = term["idx"]
            if 0 <= idx < len(local_env):
                return local_env[-1 - idx]
            return f"#{idx}"
        if tag == "const":
            return _pp_const(term["name"])
        if tag == "sort":
            lvl = term.get("level", 0)
            if lvl == 0:
                return "Prop"
            if lvl == 1:
                return "Type"
            return f"Type {lvl - 1}" if isinstance(lvl, int) else f"Sort {lvl}"
        if tag == "app":
            head, args = _unpack_apps(term)
            if head.get("tag") == "const" and head.get("name") == EQ_NAME and len(args) == 3:
                lhs_s = _pp_term(args[1], local_env, local_used)
                rhs_s = _pp_term(args[2], local_env, local_used)
                return f"{lhs_s} = {rhs_s}"
            head_s = _pp_term(head, local_env, local_used)
            arg_ss = [_pp_term(a, local_env, local_used) for a in args]
            return f"{head_s}({', '.join(arg_ss)})"
        if tag == "forall":
            # Group consecutive universal quantifiers over carrier A
            quant_vars: list[str] = []
            cur_t = term
            cur_env = list(local_env)
            cur_used = set(local_used)
            while cur_t.get("tag") == "forall":
                bt_t = cur_t["binderType"]
                if (
                    bt_t.get("tag") == "bvar"
                    and 0 <= bt_t["idx"] < len(cur_env)
                    and cur_env[-1 - bt_t["idx"]] == "A"
                    and _uses_bvar(cur_t["body"], 0)
                ):
                    v = _pick_fresh_name(("x", "y", "z", "w", "v"), cur_used, "x")
                    quant_vars.append(v)
                    cur_env.append(v)
                    cur_t = cur_t["body"]
                else:
                    break
            if quant_vars:
                body_s = _pp_term(cur_t, cur_env, cur_used)
                return f"∀ {' '.join(quant_vars)}, {body_s}"

            bt_s = _pp_term(term["binderType"], local_env, local_used)
            if not _uses_bvar(term["body"], 0):
                body_s = _pp_term(term["body"], local_env + ["_"], local_used)
                return f"({bt_s}) → {body_s}"
            v = _pick_fresh_name(("x", "y", "z", "w", "v"), set(local_used), "x")
            next_used = set(local_used) | {v}
            body_s = _pp_term(term["body"], local_env + [v], next_used)
            return f"∀ ({v} : {bt_s}), {body_s}"
        if tag == "lam":
            v = _pick_fresh_name(("x", "y", "z", "w", "v"), set(local_used), "x")
            next_used = set(local_used) | {v}
            body_s = _pp_term(term["body"], local_env + [v], next_used)
            return f"fun {v} => {body_s}"
        return canonical_json(term)

    law_parts = [_pp_term(lt, lenv, set(used_names)) for lt, lenv in law_entries]
    return f"⟨{', '.join(sig_parts)} | {'; '.join(law_parts)}⟩"


def _permute_op_bvars(law_ast: Term, perm: Sequence[int]) -> Term:
    """Remap the ``k`` operator bvars at outer depth according to ``perm`` (old_slot -> new_slot)."""
    k = len(perm)

    def _walk(node: Term, depth: int) -> Term:
        tag = node.get("tag")
        if tag == "bvar":
            idx = node["idx"]
            if depth <= idx < depth + k:
                old_slot = (k - 1) - (idx - depth)
                new_slot = perm[old_slot]
                return bvar(depth + (k - 1 - new_slot))
            return dict(node)
        if tag in ("sort", "const"):
            return dict(node)
        if tag == "app":
            return {"tag": "app", "fn": _walk(node["fn"], depth), "arg": _walk(node["arg"], depth)}
        if tag in ("lam", "forall"):
            out = dict(node)
            out["binderType"] = _walk(node["binderType"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        if tag == "let":
            out = dict(node)
            out["type"] = _walk(node["type"], depth)
            out["val"] = _walk(node["val"], depth)
            out["body"] = _walk(node["body"], depth + 1)
            return out
        return dict(node)

    return _walk(law_ast, 0)


def _canonical_gabs_signature(op_arities: Sequence[int], law_ast: Term) -> str:
    """Permutation-invariant canonical signature over the ``k`` operator fields (k <= 4)."""
    k = len(op_arities)
    if k <= 1 or k > 4:
        return canonical_json({"op_arities": list(op_arities), "law": law_ast})
    best: str | None = None
    for perm in permutations(range(k)):
        # perm maps old_slot -> new_slot; new_arities[new_slot] = op_arities[old_slot]
        new_arities = [0] * k
        for old_slot, new_slot in enumerate(perm):
            new_arities[new_slot] = op_arities[old_slot]
        permuted_law = _permute_op_bvars(law_ast, perm)
        cand = canonical_json({"op_arities": new_arities, "law": permuted_law})
        if best is None or cand < best:
            best = cand
    assert best is not None
    return best


def is_trivial_corollary_law(law_ast: Term) -> bool:
    """Detect domain-agnostic trivial equational corollaries (outer wraps or uniform unary specializations).

    Returns True if ``law_ast`` is:
    1. An outer congruence wrap: ``∀ ..., h(a) = h(b)`` or ``h(a, c) = h(b, c)`` / ``h(c, a) = h(c, b)``
       where both sides share the exact same outer head and unchanged sibling argument.
    2. A uniform unary specialization: some quantified variable ``x`` ONLY ever appears inside the
       exact same unary application ``u(x)`` everywhere in ``lhs`` and ``rhs``.
    """
    num_vars = 0
    cur = law_ast
    while cur.get("tag") == "forall":
        num_vars += 1
        cur = cur["body"]
    head, args = _unpack_apps(cur)
    if head.get("tag") != "const" or head.get("name") != EQ_NAME or len(args) != 3:
        return False
    lhs, rhs = args[1], args[2]

    # 1. Outer congruence wrap check
    lh, la = _unpack_apps(lhs)
    rh, ra = _unpack_apps(rhs)
    if canonical_json(lh) == canonical_json(rh) and len(la) == len(ra) and len(la) >= 1:
        if len(la) == 1:
            return True
        if len(la) == 2 and (
            canonical_json(la[0]) == canonical_json(ra[0])
            or canonical_json(la[1]) == canonical_json(ra[1])
        ):
            return True

    # 2. Uniform unary variable specialization check:
    # For each quantified variable idx in 0..num_vars-1, check all parent wrappers of bvar(idx).
    for target_idx in range(num_vars):
        wrappers: list[str | None] = []

        def _collect_parents(node: Term, parent_unary_key: str | None) -> None:
            tag = node.get("tag")
            if tag == "bvar":
                if node["idx"] == target_idx:
                    wrappers.append(parent_unary_key)
                return
            if tag == "app":
                h, a = _unpack_apps(node)
                if len(a) == 1 and a[0].get("tag") == "bvar" and a[0]["idx"] == target_idx:
                    wrappers.append(canonical_json(h))
                    return
                _collect_parents(node["fn"], None)
                _collect_parents(node["arg"], None)
            elif tag in ("lam", "forall"):
                _collect_parents(node["binderType"], None)
                # inner binders shift indices; ignore for flat equational bodies
            elif tag == "let":
                _collect_parents(node["type"], None)
                _collect_parents(node["val"], None)

        _collect_parents(lhs, None)
        _collect_parents(rhs, None)
        if wrappers and all(w is not None for w in wrappers) and len(set(wrappers)) == 1:
            return True

    return False


def discover_generic_abstractions(
    client: KernelClient,
    db: KnowledgeDB,
    *,
    max_abstractions: int = 6,
    min_similarity: float = 0.70,
    step: int = 0,
) -> dict[str, Any]:
    """Schema-agnostic anti-unification clustering over all proved non-helper theorems.

    Supports 1-op and 2-op laws over unary (``C -> C``) and/or binary (``C -> C -> C``)
    operators over a shared carrier ``C``. Commits ``MG.GAbs.XXXX`` and multi-instance
    ``MG.GInst.XXXX_k`` declarations to ``KernelClient`` and ``KnowledgeDB``.
    """
    theorems = [
        d
        for d in db.list_declarations(kind="theorem")
        if d["origin"] != "abstraction" and not d["name"].startswith("MG.H.")
    ]

    # 1. Index existing MG.GAbs.XXXX structures and their already-attached instances
    existing_gabs = [
        d for d in db.list_declarations(kind="inductive") if d["name"].startswith("MG.GAbs.")
    ]
    all_defs = db.list_declarations(kind="def")

    existing_by_sig: dict[str, dict[str, Any]] = {}
    max_gabs_idx = 0
    for gabs_d in existing_gabs:
        abs_name = gabs_d["name"]
        try:
            idx_num = int(abs_name.rsplit(".", 1)[-1])
            if idx_num > max_gabs_idx:
                max_gabs_idx = idx_num
        except ValueError:
            pass
        ctors = (gabs_d.get("value_ast") or {}).get("ctors") or []
        if len(ctors) != 1:
            continue
        ctor_name = ctors[0]["name"]
        ctor_type = ctors[0]["type"]
        unpacked = _unpack_gabs_ctor(ctor_type)
        if unpacked is None:
            continue
        op_arities, law_ast = unpacked
        sig_key = _canonical_gabs_signature(op_arities, law_ast)

        attached_thms: set[str] = set()
        max_inst_k = 0
        idx_str = abs_name.rsplit(".", 1)[-1]
        inst_prefix = f"MG.GInst.{idx_str}_"
        for inst_d in all_defs:
            inst_ty = inst_d.get("type_ast") or {}
            if inst_ty.get("tag") != "const" or inst_ty.get("name") != abs_name:
                continue
            if inst_d["name"].startswith(inst_prefix):
                try:
                    k_val = int(inst_d["name"][len(inst_prefix) :])
                    if k_val > max_inst_k:
                        max_inst_k = k_val
                except ValueError:
                    pass
            inst_val = inst_d.get("value_ast")
            if inst_val is not None:
                _h, args = _unpack_apps(inst_val)
                if args and args[-1].get("tag") == "const":
                    attached_thms.add(args[-1]["name"])

        existing_by_sig[sig_key] = {
            "name": abs_name,
            "idx_str": idx_str,
            "ctor": ctor_name,
            "ctor_type": ctor_type,
            "op_arities": op_arities,
            "law_ast": law_ast,
            "attached_thms": attached_thms,
            "next_inst_k": max_inst_k + 1,
        }

    generic_abstractions: list[dict[str, Any]] = []
    generic_instances: list[dict[str, Any]] = []

    def _commit_instance(
        abs_name: str,
        idx_str: str,
        ctor_name: str,
        next_k: int,
        carrier_const: Term,
        op_terms: Sequence[Term],
        thm_name: str,
    ) -> tuple[dict[str, Any] | None, int]:
        k = next_k
        inst_name = f"MG.GInst.{idx_str}_{k}"
        while db.get_declaration(inst_name) is not None:
            k += 1
            inst_name = f"MG.GInst.{idx_str}_{k}"

        inst_val = apps(const(ctor_name), carrier_const, *op_terms, const(thm_name))
        inst_res = client.check_decl(define_decl(inst_name, const(abs_name), inst_val), commit=True)
        if not inst_res.get("ok"):
            return None, k

        op_names = [op["name"] for op in op_terms]
        deps: list[tuple[str, str]] = [(abs_name, "instance_of")]
        seen_ops: set[str] = set()
        for op_n in op_names:
            if op_n not in seen_ops:
                seen_ops.add(op_n)
                deps.append((op_n, "proof_uses"))
        deps.append((thm_name, "proof_uses"))

        inst_axioms = inst_res.get("used_axioms", [])
        db.record_declaration(
            "def",
            inst_name,
            const(abs_name),
            value_ast=inst_val,
            used_axioms=inst_axioms,
            step_discovered=step,
            origin="abstraction",
            dependencies=deps,
        )
        return (
            {
                "name": inst_name,
                "abstraction": abs_name,
                "ops": op_names,
                "theorem": thm_name,
                "used_axioms": inst_axioms,
            },
            k + 1,
        )

    # 2. Attach any NEW proved theorems as additional MG.GInst.XXXX_k to existing MG.GAbs.XXXX
    for info in existing_by_sig.values():
        for thm in theorems:
            thm_name = thm["name"]
            if thm_name in info["attached_thms"]:
                continue
            matched = _match_lifted_law(info["law_ast"], info["op_arities"], thm["type_ast"], db)
            if matched is None:
                continue
            carrier_const, op_terms = matched
            inst_rec, next_k = _commit_instance(
                info["name"],
                info["idx_str"],
                info["ctor"],
                info["next_inst_k"],
                carrier_const,
                op_terms,
                thm_name,
            )
            info["next_inst_k"] = next_k
            if inst_rec is not None:
                info["attached_thms"].add(thm_name)
                generic_instances.append(inst_rec)

    # 3. Scan theorem pairs via anti-unification for new 1-op and 2-op candidate laws
    candidate_laws: dict[str, dict[str, Any]] = {}
    for i in range(len(theorems)):
        for j in range(i + 1, len(theorems)):
            t1, t2 = theorems[i], theorems[j]
            au = anti_unify(t1["type_ast"], t2["type_ast"])
            if au.similarity < min_similarity:
                continue
            num_holes = len(au.substitutions)
            if num_holes < 1 or num_holes > 2:
                continue

            hole_ids = sorted(au.substitutions.keys())
            op_arities: list[int] = []
            shared_carrier: Term | None = None
            shared_carrier_key: str | None = None
            valid_pair = True

            for hid in hole_ids:
                sub1, sub2 = au.substitutions[hid]
                if sub1.get("tag") != "const" or sub2.get("tag") != "const":
                    valid_pair = False
                    break
                if sub1["name"] == sub2["name"]:
                    valid_pair = False
                    break
                info1 = _lookup_op_arity_and_carrier(db, sub1)
                info2 = _lookup_op_arity_and_carrier(db, sub2)
                if info1 is None or info2 is None:
                    valid_pair = False
                    break
                arity1, c1 = info1
                arity2, c2 = info2
                c1_key = canonical_json(c1)
                if arity1 != arity2 or c1_key != canonical_json(c2):
                    valid_pair = False
                    break
                if shared_carrier is None:
                    shared_carrier = c1
                    shared_carrier_key = c1_key
                elif c1_key != shared_carrier_key:
                    valid_pair = False
                    break
                op_arities.append(arity1)

            if not valid_pair or shared_carrier is None:
                continue

            extra_const_pairs = _collect_shared_carrier_consts(au.template, shared_carrier, db)
            if len(op_arities) + len(extra_const_pairs) > 4:
                continue
            extra_consts = [c for c, _ in extra_const_pairs]
            full_arities = op_arities + [ar for _, ar in extra_const_pairs]

            law_ast = _abstract_law_from_multi_hole_template(
                au.template, shared_carrier, hole_ids, extra_consts=extra_consts
            )
            if is_trivial_corollary_law(law_ast):
                continue
            sig_key = _canonical_gabs_signature(full_arities, law_ast)
            if sig_key in existing_by_sig:
                continue

            prev = candidate_laws.get(sig_key)
            if prev is None or au.similarity > prev["similarity"]:
                candidate_laws[sig_key] = {
                    "sig_key": sig_key,
                    "op_arities": full_arities,
                    "law_ast": law_ast,
                    "similarity": au.similarity,
                }

    # 4. Multi-instance clustering: match ALL proved theorems against each candidate law
    ranked_candidates: list[tuple[int, float, int, dict[str, Any]]] = []
    for cand in candidate_laws.values():
        matches: list[tuple[str, Term, list[Term]]] = []
        for thm in theorems:
            m = _match_lifted_law(cand["law_ast"], cand["op_arities"], thm["type_ast"], db)
            if m is not None:
                carrier_const, op_terms = m
                matches.append((thm["name"], carrier_const, op_terms))
        if len(matches) < 2:
            continue
        cand["matches"] = matches
        ranked_candidates.append((len(matches), cand["similarity"], -len(cand["op_arities"]), cand))

    # Prioritize largest multi-instance clusters, then highest similarity, then simpler signatures
    ranked_candidates.sort(key=lambda item: (item[0], item[1], item[2]), reverse=True)

    # 5. Commit up to max_abstractions new MG.GAbs.XXXX structures and all their instances
    next_gabs_idx = max_gabs_idx + 1
    for _match_count, _sim, _neg_k, cand in ranked_candidates:
        if len(generic_abstractions) >= max_abstractions:
            break

        op_arities = cand["op_arities"]
        law_ast = cand["law_ast"]
        matches = cand["matches"]
        sig_key = cand["sig_key"]

        abs_name = f"MG.GAbs.{next_gabs_idx:04d}"
        while db.get_declaration(abs_name) is not None:
            next_gabs_idx += 1
            abs_name = f"MG.GAbs.{next_gabs_idx:04d}"
        idx_str = f"{next_gabs_idx:04d}"
        ctor_name = f"{abs_name}.mk"

        # Build constructor type:
        # ∀ (carrier : Type 0) (op_0 : <arity_0>) ... (law : law_ast), abs_name
        ctor_body: Term = forall_(law_ast, const(abs_name), name="law")
        for i in range(len(op_arities) - 1, -1, -1):
            op_ty = _op_binder_type_for_arity(carrier_idx=i, arity=op_arities[i])
            ctor_body = forall_(op_ty, ctor_body, name=f"op_{i}")
        ctor_type = forall_(TYPE0, ctor_body, name="carrier")

        ind_spec = inductive_decl(abs_name, TYPE1, [(ctor_name, ctor_type)], num_params=0)
        ind_res = client.check_decl(ind_spec, commit=True)
        if not ind_res.get("ok"):
            continue

        ind_axioms = ind_res.get("used_axioms", [])
        gen_deps: list[tuple[str, str]] = []
        seen_dep_thms: set[str] = set()
        for thm_name, _c, _ops in matches:
            if thm_name not in seen_dep_thms:
                seen_dep_thms.add(thm_name)
                gen_deps.append((thm_name, "generalizes"))

        db.record_declaration(
            "inductive",
            abs_name,
            TYPE1,
            value_ast={"ctors": [{"name": ctor_name, "type": ctor_type}]},
            used_axioms=ind_axioms,
            step_discovered=step,
            origin="abstraction",
            dependencies=gen_deps,
        )
        existing_by_sig[sig_key] = {"name": abs_name}
        next_gabs_idx += 1

        inst_entries: list[dict[str, Any]] = []
        next_k = 1
        for thm_name, carrier_const, op_terms in matches:
            inst_rec, next_k = _commit_instance(
                abs_name, idx_str, ctor_name, next_k, carrier_const, op_terms, thm_name
            )
            if inst_rec is not None:
                generic_instances.append(inst_rec)
                inst_entries.append(
                    {
                        "name": inst_rec["name"],
                        "ops": inst_rec["ops"],
                        "theorem": inst_rec["theorem"],
                    }
                )

        generic_abstractions.append(
            {
                "name": abs_name,
                "ctor": ctor_name,
                "num_ops": len(op_arities),
                "op_arities": list(op_arities),
                "law_formula": format_abstract_law(ctor_type),
                "instances": inst_entries,
                "used_axioms": ind_axioms,
            }
        )

    return {
        "generic_abstractions": generic_abstractions,
        "generic_instances": generic_instances,
    }
