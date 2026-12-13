"""Multi-law Theory Bundling (Step 2A) for Project MathGenesis.

Discovers recurring bundles of >= 2 laws over unified carrier + field signatures
across distinct generated inductive types, lifts them into 1-constructor bundled
inductive theories (``MG.Theory.XXXX : Type 1``), and commits concrete instances
(``MG.TInst.XXXX_k``) to the Lean 4 kernel and KnowledgeDB.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from itertools import permutations, product
from typing import Any

from engine.abstraction import EQ_NAME, format_abstract_law
from engine.ast_types import (
    PROP,
    TYPE0,
    TYPE1,
    Term,
    apps,
    arrow,
    bvar,
    canonical_json,
    const,
    define_decl,
    forall_,
    inductive_decl,
    shift_bvars,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import EXISTS_NAME

_KIND_ORDER: dict[str, int] = {"b2": 0, "rel2": 1, "u1": 2, "c0": 3}
_TAG_ORDER: dict[str, int] = {
    "assoc": 0,
    "lid": 1,
    "rid": 2,
    "comm": 3,
    "exists_inv": 4,
    "linv": 5,
    "rinv": 6,
    "involution": 7,
    "idempotence": 8,
    "rel_refl": 9,
    "rel_symm": 10,
    "rel_trans": 11,
    "law": 99,
}


@dataclass
class BundledTheory:
    """A kernel-verified multi-law abstract theory and its concrete instances."""

    name: str
    ctor_name: str
    rec_name: str
    field_kinds: list[str]
    law_asts: list[Term]
    law_tags: list[str]
    distinct_types: list[str]
    instances: list[dict[str, Any]]
    ctor_type: Term
    formula: str


def _strip_binder_names(obj: Any) -> Any:
    if isinstance(obj, dict):
        tag = obj.get("tag")
        if tag in ("lam", "forall", "let"):
            return {
                k: _strip_binder_names(v)
                for k, v in obj.items()
                if k != "name" and not (k == "binderInfo" and v == "default")
            }
        return {k: _strip_binder_names(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_strip_binder_names(x) for x in obj]
    return obj


def alpha_canonical_json(term: Term) -> str:
    """Return canonical JSON for ``term`` with binder display names stripped."""
    return canonical_json(_strip_binder_names(term))


def _classify_const_kind(db: KnowledgeDB, name: str, carrier_name: str) -> str | None:
    if name == carrier_name:
        return "carrier"
    carrier_d = db.get_declaration(carrier_name)
    if carrier_d is not None and carrier_d["kind"] == "inductive":
        for ctor in (carrier_d.get("value_ast") or {}).get("ctors", []):
            if ctor["name"] == name:
                return "c0" if ctor["type"] == const(carrier_name) else None
    d = db.get_declaration(name)
    if d is None:
        return None
    ty = d["type_ast"]
    c = const(carrier_name)
    if ty == c:
        return "c0"
    if ty == arrow(c, c):
        return "u1"
    if ty == arrow(c, arrow(c, c)):
        return "b2"
    if ty == arrow(c, arrow(c, PROP)):
        return "rel2"
    return None


def _binder_type_for_kind(kind: str, carrier_idx: int) -> Term:
    c = bvar(carrier_idx)
    if kind == "c0":
        return c
    if kind == "u1":
        return arrow(c, c)
    if kind == "b2":
        return arrow(c, arrow(c, c))
    if kind == "rel2":
        return arrow(c, arrow(c, PROP))
    raise ValueError(f"Unsupported field kind: {kind}")


def _collect_consts(term: Term, out: set[str]) -> None:
    tag = term.get("tag")
    if tag == "const":
        if not term.get("levels"):
            out.add(term["name"])
    elif tag == "app":
        _collect_consts(term["fn"], out)
        _collect_consts(term["arg"], out)
    elif tag in ("lam", "forall"):
        _collect_consts(term["binderType"], out)
        _collect_consts(term["body"], out)
    elif tag == "let":
        _collect_consts(term["type"], out)
        _collect_consts(term["val"], out)
        _collect_consts(term["body"], out)


def _lift_concrete_law(term: Term, carrier: str, fields: tuple[str, ...]) -> Term:
    """Lift ``carrier -> bvar(depth + k)`` and ``fields[i] -> bvar(depth + k - 1 - i)``."""
    k = len(fields)
    slot_map = {fn: k - 1 - i for i, fn in enumerate(fields)}

    def _walk(node: Term, depth: int) -> Term:
        tag = node.get("tag")
        if tag == "const" and not node.get("levels"):
            name = node["name"]
            if name == carrier:
                return bvar(depth + k)
            if name in slot_map:
                return bvar(depth + slot_map[name])
            return dict(node)
        if tag in ("sort", "bvar", "const"):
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

    return _walk(term, 0)


def _used_field_slots(law_ast: Term, k: int) -> set[int]:
    used: set[int] = set()

    def _walk(node: Term, depth: int) -> None:
        tag = node.get("tag")
        if tag == "bvar":
            idx = node["idx"]
            if depth <= idx < depth + k:
                used.add((k - 1) - (idx - depth))
        elif tag == "app":
            _walk(node["fn"], depth)
            _walk(node["arg"], depth)
        elif tag in ("lam", "forall"):
            _walk(node["binderType"], depth)
            _walk(node["body"], depth + 1)
        elif tag == "let":
            _walk(node["type"], depth)
            _walk(node["val"], depth)
            _walk(node["body"], depth + 1)

    _walk(law_ast, 0)
    return used


def _unpack_eq(term: Term) -> tuple[Term, Term] | None:
    if (
        term.get("tag") == "app"
        and term["fn"].get("tag") == "app"
        and term["fn"]["fn"].get("tag") == "app"
        and term["fn"]["fn"]["fn"].get("tag") == "const"
        and term["fn"]["fn"]["fn"].get("name") == EQ_NAME
    ):
        return term["fn"]["arg"], term["arg"]
    return None


def _infer_law_tag(law_ast: Term, field_kinds: list[str]) -> str:
    """Infer a short structural semantic tag for a lifted law."""
    k = len(field_kinds)
    if EXISTS_NAME in canonical_json(law_ast):
        return "exists_inv"

    cur = law_ast
    n = 0
    while cur.get("tag") == "forall" and cur["binderType"] == bvar(n + k):
        cur = cur["body"]
        n += 1

    def fvar(slot: int, extra: int = 0) -> Term:
        return bvar(n + extra + (k - 1 - slot))

    rel_slots = [i for i, fk in enumerate(field_kinds) if fk == "rel2"]
    for r in rel_slots:
        if n == 1 and alpha_canonical_json(cur) == alpha_canonical_json(apps(fvar(r), bvar(0), bvar(0))):
            return "rel_refl"
        if n == 2 and cur.get("tag") == "forall":
            hyp = apps(fvar(r), bvar(1), bvar(0))
            concl = apps(fvar(r, 1), bvar(1), bvar(2))
            if alpha_canonical_json(cur["binderType"]) == alpha_canonical_json(hyp) and alpha_canonical_json(
                cur["body"]
            ) == alpha_canonical_json(concl):
                return "rel_symm"
        if n == 3 and cur.get("tag") == "forall" and cur["body"].get("tag") == "forall":
            h1 = apps(fvar(r), bvar(2), bvar(1))
            h2 = apps(fvar(r, 1), bvar(2), bvar(1))
            concl = apps(fvar(r, 2), bvar(4), bvar(2))
            if (
                alpha_canonical_json(cur["binderType"]) == alpha_canonical_json(h1)
                and alpha_canonical_json(cur["body"]["binderType"]) == alpha_canonical_json(h2)
                and alpha_canonical_json(cur["body"]["body"]) == alpha_canonical_json(concl)
            ):
                return "rel_trans"

    eq_sides = _unpack_eq(cur)
    if eq_sides is None:
        return "law"
    sides = {alpha_canonical_json(eq_sides[0]), alpha_canonical_json(eq_sides[1])}
    b2_slots = [i for i, fk in enumerate(field_kinds) if fk == "b2"]
    u1_slots = [i for i, fk in enumerate(field_kinds) if fk == "u1"]
    c0_slots = [i for i, fk in enumerate(field_kinds) if fk == "c0"]

    if n == 3:
        x, y, z = bvar(2), bvar(1), bvar(0)
        for f in b2_slots:
            fv = fvar(f)
            if sides == {
                alpha_canonical_json(apps(fv, apps(fv, x, y), z)),
                alpha_canonical_json(apps(fv, x, apps(fv, y, z))),
            }:
                return "assoc"
    if n == 2:
        x, y = bvar(1), bvar(0)
        for f in b2_slots:
            fv = fvar(f)
            if sides == {alpha_canonical_json(apps(fv, x, y)), alpha_canonical_json(apps(fv, y, x))}:
                return "comm"
    if n == 1:
        x = bvar(0)
        for f in b2_slots:
            fv = fvar(f)
            if sides == {alpha_canonical_json(apps(fv, x, x)), alpha_canonical_json(x)}:
                return "idempotence"
            for e in c0_slots:
                ev = fvar(e)
                if sides == {alpha_canonical_json(apps(fv, x, ev)), alpha_canonical_json(x)}:
                    return "rid"
                if sides == {alpha_canonical_json(apps(fv, ev, x)), alpha_canonical_json(x)}:
                    return "lid"
                for u in u1_slots:
                    uv = fvar(u)
                    if sides == {alpha_canonical_json(apps(fv, x, apps(uv, x))), alpha_canonical_json(ev)}:
                        return "rinv"
                    if sides == {alpha_canonical_json(apps(fv, apps(uv, x), x)), alpha_canonical_json(ev)}:
                        return "linv"
        for u in u1_slots:
            uv = fvar(u)
            if sides == {alpha_canonical_json(apps(uv, apps(uv, x))), alpha_canonical_json(x)}:
                return "involution"
            if sides == {alpha_canonical_json(apps(uv, apps(uv, x))), alpha_canonical_json(apps(uv, x))}:
                return "idempotence"
    return "law"


def _field_orderings(field_set: frozenset[str], kind_map: dict[str, str]) -> list[tuple[str, ...]]:
    by_kind: dict[int, list[str]] = defaultdict(list)
    for fn in sorted(field_set):
        by_kind[_KIND_ORDER[kind_map[fn]]].append(fn)
    groups = [list(permutations(by_kind[k])) for k in sorted(by_kind)]
    return [tuple(x for grp in combo for x in grp) for combo in product(*groups)]


def _has_unused_quantifier(term: Term) -> bool:
    """Return True if any leading forall binder is never referenced in its body."""
    cur = term
    while cur.get("tag") == "forall":
        body = cur["body"]
        used = False

        def _walk(node: Term, depth: int) -> None:
            nonlocal used
            if used:
                return
            tag = node["tag"]
            if tag == "bvar":
                if node["idx"] == depth:
                    used = True
            elif tag == "app":
                _walk(node["fn"], depth)
                _walk(node["arg"], depth)
            elif tag in ("lam", "forall"):
                _walk(node["binderType"], depth)
                _walk(node["body"], depth + 1)

        _walk(body, 0)
        if not used:
            return True
        cur = body
    return False


class TheoryBundler:
    """Discovers and commits multi-law abstract theories across concrete types."""

    def __init__(
        self,
        *,
        structural_only: bool = True,
        drop_unused_var_laws: bool = False,
        include_multi_op: bool = False,
    ) -> None:
        self.structural_only = structural_only
        self.drop_unused_var_laws = drop_unused_var_laws
        self.include_multi_op = include_multi_op

    def discover_bundles(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        min_laws: int = 2,
        min_types: int = 2,
        max_bundles: int = 12,
        step: int = 100,
    ) -> list[BundledTheory]:
        """Find recurring multi-law bundles over ``MG.VT.*`` and commit ``MG.Theory.*``."""
        prefixes = ("MG.VT.", "MG.VMOp.") if self.include_multi_op else ("MG.VT.",)
        theorems = sorted(
            (
                d
                for d in db.list_declarations(kind="theorem")
                if d["name"].startswith(prefixes) and d["origin"] != "abstraction"
            ),
            key=lambda d: d["name"],
        )

        # 1. Index concrete theorems by carrier type and referenced field set
        inductive_types = {
            d["name"] for d in db.list_declarations(kind="inductive") if d["name"].startswith("MG.Type.")
        }
        by_carrier: dict[str, list[tuple[str, Term, frozenset[str]]]] = defaultdict(list)
        kind_by_carrier: dict[str, dict[str, str]] = defaultdict(dict)
        for thm in theorems:
            if self.drop_unused_var_laws and _has_unused_quantifier(thm["type_ast"]):
                continue
            consts: set[str] = set()
            _collect_consts(thm["type_ast"], consts)
            carriers = [c for c in consts if c in inductive_types]
            if len(carriers) != 1:
                continue
            carrier = carriers[0]
            fields: set[str] = set()
            for cname in consts:
                if cname == carrier:
                    continue
                fk = kind_by_carrier[carrier].get(cname)
                if fk is None:
                    fk = _classify_const_kind(db, cname, carrier)
                    if fk is not None:
                        kind_by_carrier[carrier][cname] = fk
                if fk in _KIND_ORDER:
                    fields.add(cname)
            if 1 <= len(fields) <= 3:
                by_carrier[carrier].append((thm["name"], thm["type_ast"], frozenset(fields)))

        # 2. Build unified concrete (carrier, fields) instances with aligned lifted laws
        records_by_kinds: dict[tuple[str, ...], list[tuple[str, tuple[str, ...], dict[str, tuple[Term, str]]]]] = (
            defaultdict(list)
        )
        for carrier, entries in by_carrier.items():
            kmap = kind_by_carrier[carrier]
            base_sets = sorted({fs for _, _, fs in entries}, key=lambda s: (len(s), sorted(s)))
            cand_sets: set[frozenset[str]] = set(base_sets)
            for i in range(len(base_sets)):
                for j in range(i + 1, len(base_sets)):
                    if base_sets[i] & base_sets[j]:
                        u = base_sets[i] | base_sets[j]
                        if len(u) <= 3:
                            cand_sets.add(u)
            for fset in sorted(cand_sets, key=lambda fs: tuple(sorted(fs))):
                for ordered in _field_orderings(fset, kmap):
                    law_map: dict[str, tuple[Term, str]] = {}
                    for thm_name, thm_ast, thm_fset in entries:
                        if thm_fset <= fset:
                            lifted = _lift_concrete_law(thm_ast, carrier, ordered)
                            akey = alpha_canonical_json(lifted)
                            law_map.setdefault(akey, (lifted, thm_name))
                    if len(law_map) >= min_laws:
                        fk_tuple = tuple(kmap[fn] for fn in ordered)
                        records_by_kinds[fk_tuple].append((carrier, ordered, law_map))

        # 3. Closed itemset mining per field_kinds signature
        raw_bundles: list[dict[str, Any]] = []
        for fk_tuple, recs in records_by_kinds.items():
            k = len(fk_tuple)
            unique_sets = sorted({frozenset(lm.keys()) for _, _, lm in recs}, key=lambda x: tuple(sorted(x)))
            closed: set[frozenset[str]] = set()
            for lset in unique_sets[:60]:
                additions = {lset}
                for existing in closed:
                    inter = existing & lset
                    if len(inter) >= min_laws:
                        additions.add(inter)
                closed |= additions
                if len(closed) >= 300:
                    break

            for lset in sorted(closed, key=lambda x: tuple(sorted(x))):
                matched_map: dict[tuple[str, tuple[str, ...]], dict[str, tuple[Term, str]]] = {}
                for carrier, ordered, lm in recs:
                    if lset <= lm.keys():
                        matched_map.setdefault((carrier, ordered), lm)
                distinct_types = sorted({c for c, _ in matched_map})
                if len(distinct_types) < min_types:
                    continue
                sample_lm = next(iter(matched_map.values()))
                used_slots: set[int] = set()
                for akey in lset:
                    used_slots |= _used_field_slots(sample_lm[akey][0], k)
                if used_slots != set(range(k)):
                    continue
                raw_bundles.append(
                    {
                        "field_kinds": list(fk_tuple),
                        "law_keys": lset,
                        "distinct_types": distinct_types,
                        "matched": sorted(matched_map.items(), key=lambda kv: kv[0]),
                    }
                )

        # 4. Keep maximal / non-redundant bundles and rank
        kept: list[dict[str, Any]] = []
        for i, a in enumerate(raw_bundles):
            a_types = set(a["distinct_types"])
            dominated = any(
                i != j
                and b["field_kinds"] == a["field_kinds"]
                and a_types <= set(b["distinct_types"])
                and a["law_keys"] < b["law_keys"]
                for j, b in enumerate(raw_bundles)
            )
            if not dominated:
                kept.append(a)
        kept.sort(
            key=lambda b: (
                len(b["law_keys"]) * len(b["distinct_types"]),
                len(b["matched"]),
                len(b["distinct_types"]),
                len(b["law_keys"]),
            ),
            reverse=True,
        )

        # 5. Commit top bundles as MG.Theory.XXXX and instances as MG.TInst.XXXX_k
        # Use signature-diverse round-robin across field_kinds so one arity-tuple
        # (e.g. ['u1','u1','u1']) cannot monopolize all bundle slots.
        by_fk: dict[tuple[str, ...], list[dict[str, Any]]] = defaultdict(list)
        fk_order: list[tuple[str, ...]] = []
        for cand in kept:
            fk = tuple(cand["field_kinds"])
            if fk not in by_fk:
                fk_order.append(fk)
            by_fk[fk].append(cand)
        diverse_kept: list[dict[str, Any]] = []
        while len(diverse_kept) < len(kept):
            progressed = False
            for fk in fk_order:
                if by_fk[fk]:
                    diverse_kept.append(by_fk[fk].pop(0))
                    progressed = True
            if not progressed:
                break

        discovered: list[BundledTheory] = []
        next_idx = 1
        for cand in diverse_kept:
            if len(discovered) >= max_bundles:
                break
            while db.get_declaration(f"MG.Theory.{next_idx:04d}") is not None:
                next_idx += 1
            theory_name = f"MG.Theory.{next_idx:04d}"
            ctor_name = f"{theory_name}.mk"
            rec_name = f"{theory_name}.rec"
            field_kinds: list[str] = cand["field_kinds"]
            sample_lm = cand["matched"][0][1]

            ordered_laws = sorted(
                (("structural" if self.structural_only else _infer_law_tag(sample_lm[ak][0], field_kinds), ak, sample_lm[ak][0]) for ak in cand["law_keys"]),
                key=lambda item: (_TAG_ORDER.get(item[0], 50), item[1]),
            )
            law_tags = [t for t, _, _ in ordered_laws]
            law_keys = [ak for _, ak, _ in ordered_laws]
            law_asts = [ast for _, _, ast in ordered_laws]

            # Build ctor_type with shifted laws: h_i sees h_0 .. h_{i-1} in scope
            body: Term = const(theory_name)
            for i in range(len(law_asts) - 1, -1, -1):
                shifted = shift_bvars(law_asts[i], i, 0) if i > 0 else law_asts[i]
                body = forall_(shifted, body, name=f"h{i}")
            for slot in range(len(field_kinds) - 1, -1, -1):
                body = forall_(_binder_type_for_kind(field_kinds[slot], carrier_idx=slot), body, name=f"f{slot}")
            ctor_type = forall_(TYPE0, body, name="A")

            ind_decl = inductive_decl(theory_name, TYPE1, [(ctor_name, ctor_type)], num_params=0)
            res = client.check_decl(ind_decl, commit=True)
            if not res.get("ok"):
                continue

            all_thm_deps = sorted({lm[ak][1] for _, lm in cand["matched"] for ak in law_keys})
            db.record_declaration(
                "inductive",
                theory_name,
                TYPE1,
                value_ast={"ctors": [{"name": ctor_name, "type": ctor_type}]},
                used_axioms=res.get("used_axioms", []),
                step_discovered=step,
                origin="abstraction",
                dependencies=[(tn, "generalizes") for tn in all_thm_deps],
            )

            instances: list[dict[str, Any]] = []
            for inst_i, ((carrier, fields), lm) in enumerate(cand["matched"], 1):
                thm_names = [lm[ak][1] for ak in law_keys]
                inst_name = f"MG.TInst.{next_idx:04d}_{inst_i}"
                inst_val = apps(
                    const(ctor_name),
                    const(carrier),
                    *[const(fn) for fn in fields],
                    *[const(tn) for tn in thm_names],
                )
                i_res = client.check_decl(define_decl(inst_name, const(theory_name), inst_val), commit=True)
                if not i_res.get("ok"):
                    continue
                db.record_declaration(
                    "def",
                    inst_name,
                    const(theory_name),
                    value_ast=inst_val,
                    used_axioms=i_res.get("used_axioms", []),
                    step_discovered=step,
                    origin="abstraction",
                    dependencies=[(theory_name, "instance_of"), (carrier, "proof_uses")]
                    + [(tn, "proof_uses") for tn in thm_names],
                )
                instances.append(
                    {"name": inst_name, "carrier": carrier, "fields": list(fields), "theorems": thm_names}
                )

            discovered.append(
                BundledTheory(
                    name=theory_name,
                    ctor_name=ctor_name,
                    rec_name=rec_name,
                    field_kinds=field_kinds,
                    law_asts=law_asts,
                    law_tags=law_tags,
                    distinct_types=cand["distinct_types"],
                    instances=instances,
                    ctor_type=ctor_type,
                    formula=format_abstract_law(ctor_type),
                )
            )
            next_idx += 1

        return discovered
