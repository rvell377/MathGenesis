"""Restricted Core Term AST types, constructors, canonical serialization, and validation.

Matches the exact JSON schema parsed by ``lean_backend/MathGenesisKernel/Ast.lean``.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, Mapping, Sequence

Level = int | str | dict[str, Any]
Term = dict[str, Any]
DeclSpec = dict[str, Any]

ALLOWED_EXPR_TAGS: frozenset[str] = frozenset(
    {"sort", "bvar", "const", "app", "lam", "forall", "let"}
)
ALLOWED_LEVEL_TAGS: frozenset[str] = frozenset(
    {"zero", "param", "succ", "max", "imax"}
)
ALLOWED_DECL_OPS: frozenset[str] = frozenset({"inductive", "define", "prove"})
ALLOWED_BINDER_INFOS: frozenset[str] = frozenset(
    {"default", "implicit", "strictImplicit", "instImplicit"}
)


class ASTValidationError(ValueError):
    """Raised when a Term AST, Level, or DeclSpec violates the restricted schema."""


# ---------------------------------------------------------------------------
# Universe level helpers
# ---------------------------------------------------------------------------


def level_zero() -> dict[str, Any]:
    return {"tag": "zero"}


def level_param(name: str) -> dict[str, Any]:
    return {"tag": "param", "name": name}


def level_succ(inner: Level) -> dict[str, Any]:
    return {"tag": "succ", "inner": inner}


def level_max(lhs: Level, rhs: Level) -> dict[str, Any]:
    return {"tag": "max", "lhs": lhs, "rhs": rhs}


def level_imax(lhs: Level, rhs: Level) -> dict[str, Any]:
    return {"tag": "imax", "lhs": lhs, "rhs": rhs}


# ---------------------------------------------------------------------------
# Core Term AST constructors
# ---------------------------------------------------------------------------


def sort(level: Level = 0) -> Term:
    """Universe sort: ``Prop`` is ``sort(0)``, ``Type 0`` is ``sort(1)``, etc."""
    return {"tag": "sort", "level": level}


PROP: Term = sort(0)
TYPE0: Term = sort(1)
TYPE1: Term = sort(2)


def bvar(idx: int) -> Term:
    """de Bruijn bound variable (0 = innermost binder)."""
    if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0:
        raise ASTValidationError(f"bvar idx must be a non-negative int, got {idx!r}")
    return {"tag": "bvar", "idx": idx}


def const(name: str, levels: Sequence[Level] | None = None) -> Term:
    """Reference to an allowed/discovered constant with optional universe levels."""
    return {"tag": "const", "name": name, "levels": list(levels) if levels else []}


def app(fn: Term, arg: Term) -> Term:
    """Function application."""
    return {"tag": "app", "fn": fn, "arg": arg}


def apps(fn: Term, *args: Term) -> Term:
    """Left-associative iterated application: ``apps(f, a, b) == app(app(f, a), b)``."""
    cur = fn
    for a in args:
        cur = app(cur, a)
    return cur


def lam(
    binder_type: Term,
    body: Term,
    *,
    name: str | None = None,
    binder_info: str = "default",
) -> Term:
    """Lambda abstraction."""
    node: Term = {"tag": "lam", "binderType": binder_type, "body": body}
    if name is not None:
        node["name"] = name
    if binder_info != "default":
        node["binderInfo"] = binder_info
    return node


def forall_(
    binder_type: Term,
    body: Term,
    *,
    name: str | None = None,
    binder_info: str = "default",
) -> Term:
    """Dependent product (Pi / forall type)."""
    node: Term = {"tag": "forall", "binderType": binder_type, "body": body}
    if name is not None:
        node["name"] = name
    if binder_info != "default":
        node["binderInfo"] = binder_info
    return node


def let_(
    type_: Term,
    val: Term,
    body: Term,
    *,
    name: str | None = None,
) -> Term:
    """Local let-binding."""
    node: Term = {"tag": "let", "type": type_, "val": val, "body": body}
    if name is not None:
        node["name"] = name
    return node


def shift_bvars(term: Term, delta: int, cutoff: int = 0) -> Term:
    """Shift free de Bruijn indices ``>= cutoff`` by ``delta``."""
    tag = term.get("tag")
    if tag == "bvar":
        idx = term["idx"]
        if idx >= cutoff:
            new_idx = idx + delta
            if new_idx < 0:
                raise ASTValidationError(f"Negative de Bruijn index after shift: {new_idx}")
            return {"tag": "bvar", "idx": new_idx}
        return dict(term)
    if tag in ("sort", "const"):
        return dict(term)
    if tag == "app":
        return {
            "tag": "app",
            "fn": shift_bvars(term["fn"], delta, cutoff),
            "arg": shift_bvars(term["arg"], delta, cutoff),
        }
    if tag in ("lam", "forall"):
        out = dict(term)
        out["binderType"] = shift_bvars(term["binderType"], delta, cutoff)
        out["body"] = shift_bvars(term["body"], delta, cutoff + 1)
        return out
    if tag == "let":
        out = dict(term)
        out["type"] = shift_bvars(term["type"], delta, cutoff)
        out["val"] = shift_bvars(term["val"], delta, cutoff)
        out["body"] = shift_bvars(term["body"], delta, cutoff + 1)
        return out
    raise ASTValidationError(f"Unknown AST tag during shift_bvars: {tag!r}")


def arrow(dom: Term, cod: Term, *, shift_cod: bool = True) -> Term:
    """Non-dependent function type ``dom -> cod``.

    By default ``shift_cod=True`` lifts free de Bruijn indices in ``cod`` by +1
    so that ``dom`` and ``cod`` can both be written at the same binder depth.
    """
    body = shift_bvars(cod, 1, cutoff=0) if shift_cod else cod
    return forall_(dom, body)


# ---------------------------------------------------------------------------
# Declaration specification constructors
# ---------------------------------------------------------------------------


def inductive_decl(
    name: str,
    type_: Term,
    ctors: Sequence[tuple[str, Term] | Mapping[str, Any]],
    *,
    num_params: int = 0,
    level_params: Sequence[str] | None = None,
) -> DeclSpec:
    """Construct an ``inductive`` declaration spec."""
    ctor_list: list[dict[str, Any]] = []
    for c in ctors:
        if isinstance(c, tuple) and len(c) == 2:
            ctor_list.append({"name": c[0], "type": c[1]})
        elif isinstance(c, Mapping):
            ctor_list.append({"name": c["name"], "type": c["type"]})
        else:
            raise ASTValidationError(f"Invalid constructor spec: {c!r}")
    return {
        "op": "inductive",
        "name": name,
        "levelParams": list(level_params) if level_params else [],
        "numParams": num_params,
        "type": type_,
        "ctors": ctor_list,
    }


def define_decl(
    name: str,
    type_: Term,
    value: Term,
    *,
    level_params: Sequence[str] | None = None,
) -> DeclSpec:
    """Construct a ``define`` declaration spec."""
    return {
        "op": "define",
        "name": name,
        "levelParams": list(level_params) if level_params else [],
        "type": type_,
        "value": value,
    }


def prove_decl(
    name: str,
    type_: Term,
    value: Term,
    *,
    level_params: Sequence[str] | None = None,
) -> DeclSpec:
    """Construct a ``prove`` (theorem) declaration spec."""
    return {
        "op": "prove",
        "name": name,
        "levelParams": list(level_params) if level_params else [],
        "type": type_,
        "value": value,
    }


# ---------------------------------------------------------------------------
# Client-side validation
# ---------------------------------------------------------------------------


def validate_level(level: Any) -> None:
    """Validate a universe level JSON value."""
    if isinstance(level, bool):
        raise ASTValidationError(f"Invalid universe level (bool): {level!r}")
    if isinstance(level, int):
        if level < 0:
            raise ASTValidationError(f"Universe level must be >= 0, got {level}")
        return
    if isinstance(level, str):
        if not level:
            raise ASTValidationError("Universe level parameter name cannot be empty")
        return
    if isinstance(level, Mapping):
        tag = level.get("tag")
        if tag not in ALLOWED_LEVEL_TAGS:
            raise ASTValidationError(f"Disallowed or unknown level tag: {tag!r}")
        if tag == "zero":
            return
        if tag == "param":
            name = level.get("name")
            if not isinstance(name, str) or not name:
                raise ASTValidationError("level.param requires non-empty string 'name'")
            return
        if tag == "succ":
            if "inner" not in level:
                raise ASTValidationError("level.succ requires 'inner'")
            validate_level(level["inner"])
            return
        if tag in ("max", "imax"):
            if "lhs" not in level or "rhs" not in level:
                raise ASTValidationError(f"level.{tag} requires 'lhs' and 'rhs'")
            validate_level(level["lhs"])
            validate_level(level["rhs"])
            return
    raise ASTValidationError(f"Invalid universe level: {level!r}")


def validate_expr(expr: Any) -> None:
    """Validate a restricted Core Term AST node recursively."""
    if not isinstance(expr, Mapping):
        raise ASTValidationError(f"Expr must be a dict, got {type(expr).__name__}")
    tag = expr.get("tag")
    if tag not in ALLOWED_EXPR_TAGS:
        raise ASTValidationError(f"Disallowed or unknown AST tag: {tag!r}")

    if tag == "sort":
        if "level" not in expr:
            raise ASTValidationError("sort requires 'level'")
        validate_level(expr["level"])
    elif tag == "bvar":
        idx = expr.get("idx")
        if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0:
            raise ASTValidationError(f"bvar.idx must be a non-negative int, got {idx!r}")
    elif tag == "const":
        name = expr.get("name")
        if not isinstance(name, str) or not name:
            raise ASTValidationError("const.name must be a non-empty string")
        levels = expr.get("levels", [])
        if not isinstance(levels, list):
            raise ASTValidationError("const.levels must be a list")
        for lvl in levels:
            validate_level(lvl)
    elif tag == "app":
        if "fn" not in expr or "arg" not in expr:
            raise ASTValidationError("app requires 'fn' and 'arg'")
        validate_expr(expr["fn"])
        validate_expr(expr["arg"])
    elif tag in ("lam", "forall"):
        if "binderType" not in expr or "body" not in expr:
            raise ASTValidationError(f"{tag} requires 'binderType' and 'body'")
        if "name" in expr and not isinstance(expr["name"], str):
            raise ASTValidationError(f"{tag}.name must be a string")
        bi = expr.get("binderInfo", "default")
        if bi not in ALLOWED_BINDER_INFOS:
            raise ASTValidationError(f"Unknown binderInfo: {bi!r}")
        validate_expr(expr["binderType"])
        validate_expr(expr["body"])
    elif tag == "let":
        if "type" not in expr or "val" not in expr or "body" not in expr:
            raise ASTValidationError("let requires 'type', 'val', and 'body'")
        if "name" in expr and not isinstance(expr["name"], str):
            raise ASTValidationError("let.name must be a string")
        validate_expr(expr["type"])
        validate_expr(expr["val"])
        validate_expr(expr["body"])


def validate_decl(decl: Any) -> None:
    """Validate a restricted declaration specification."""
    if not isinstance(decl, Mapping):
        raise ASTValidationError(f"DeclSpec must be a dict, got {type(decl).__name__}")
    op = decl.get("op")
    if op not in ALLOWED_DECL_OPS:
        raise ASTValidationError(f"Disallowed or unknown declaration op: {op!r}")
    name = decl.get("name")
    if not isinstance(name, str) or not name:
        raise ASTValidationError("DeclSpec.name must be a non-empty string")
    lparams = decl.get("levelParams", [])
    if not isinstance(lparams, list) or not all(isinstance(p, str) and p for p in lparams):
        raise ASTValidationError("DeclSpec.levelParams must be a list of non-empty strings")

    if op == "inductive":
        num_params = decl.get("numParams")
        if not isinstance(num_params, int) or isinstance(num_params, bool) or num_params < 0:
            raise ASTValidationError("inductive.numParams must be a non-negative int")
        if "type" not in decl:
            raise ASTValidationError("inductive requires 'type'")
        validate_expr(decl["type"])
        ctors = decl.get("ctors")
        if not isinstance(ctors, list):
            raise ASTValidationError("inductive.ctors must be a list")
        for c in ctors:
            if not isinstance(c, Mapping):
                raise ASTValidationError("Each inductive constructor must be a dict")
            cname = c.get("name")
            if not isinstance(cname, str) or not cname:
                raise ASTValidationError("Constructor name must be a non-empty string")
            if "type" not in c:
                raise ASTValidationError("Constructor requires 'type'")
            validate_expr(c["type"])
    else:
        if "type" not in decl or "value" not in decl:
            raise ASTValidationError(f"{op} requires 'type' and 'value'")
        validate_expr(decl["type"])
        validate_expr(decl["value"])


# ---------------------------------------------------------------------------
# Canonical serialization, hashing, and AST size
# ---------------------------------------------------------------------------


def _strip_binder_metadata(obj: Any) -> Any:
    """Recursively strip display-only binder names for alpha-invariant hashing."""
    if isinstance(obj, Mapping):
        tag = obj.get("tag")
        if tag in ("lam", "forall", "let"):
            return {
                k: _strip_binder_metadata(v)
                for k, v in obj.items()
                if k != "name" and not (k == "binderInfo" and v == "default")
            }
        return {k: _strip_binder_metadata(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_strip_binder_metadata(x) for x in obj]
    return obj


def canonical_json(obj: Any) -> str:
    """Deterministic compact JSON serialization (sorted keys, no extra whitespace)."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def ast_hash(obj: Any, *, ignore_binder_names: bool = True) -> str:
    """Compute SHA-256 hex digest of a Term AST or DeclSpec."""
    normalized = _strip_binder_metadata(obj) if ignore_binder_names else obj
    data = canonical_json(normalized).encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def ast_size(obj: Mapping[str, Any]) -> int:
    """Count AST nodes in a Term AST or DeclSpec."""
    if "tag" in obj:
        tag = obj["tag"]
        if tag in ("sort", "bvar", "const"):
            return 1
        if tag == "app":
            return 1 + ast_size(obj["fn"]) + ast_size(obj["arg"])
        if tag in ("lam", "forall"):
            return 1 + ast_size(obj["binderType"]) + ast_size(obj["body"])
        if tag == "let":
            return 1 + ast_size(obj["type"]) + ast_size(obj["val"]) + ast_size(obj["body"])
        raise ASTValidationError(f"Unknown AST tag in ast_size: {tag!r}")

    if "op" in obj:
        op = obj["op"]
        if op == "inductive":
            total = ast_size(obj["type"])
            for c in obj.get("ctors", []):
                total += ast_size(c["type"])
            return total
        if op in ("define", "prove"):
            return ast_size(obj["type"]) + ast_size(obj["value"])
        raise ASTValidationError(f"Unknown declaration op in ast_size: {op!r}")

    raise ASTValidationError("Object is neither a Term AST nor a DeclSpec")
