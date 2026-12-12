"""v0.2-Step 1 Runner: Data-Free Foundation-1 -> Inductive Type Generation, Generic Ops,
Factor Relations (R_f), ∀∃ Group Inverses, Cross-Type Abstraction (MG.XAbs.*), and
v0.2 Reward / MAP-Elites Niche Archive.

Usage:
    uv run python experiments/run_v02_open.py --config experiments/configs/V02_f0_open.yaml --out-dir runs/v02_open_v0.1
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from engine.abstraction import anti_unify, format_abstract_law
from engine.ast_types import (
    PROP,
    TYPE0,
    TYPE1,
    Term,
    apps,
    arrow,
    ast_size,
    bvar,
    canonical_json,
    const,
    define_decl,
    forall_,
    inductive_decl,
)
from engine.inductive_synth import GenericRecursorOpSynthesizer, InductiveTypeSynthesizer
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import EXISTS_NAME, UniversalProver
from experiments.run import load_config


def _classify_const_kind(db: KnowledgeDB, term: Term, carrier_name: str) -> str | None:
    """Classify a constant over `carrier_name` as 'c0' (T), 'u1' (T->T), 'b2' (T->T->T), or 'rel2' (T->T->Prop)."""
    if term.get("tag") != "const" or term.get("levels"):
        return None
    name = term["name"]
    if name == carrier_name:
        return "carrier"
    # Check constructors of carrier_name
    carrier_d = db.get_declaration(carrier_name)
    if carrier_d is not None and carrier_d["kind"] == "inductive":
        for ctor in (carrier_d.get("value_ast") or {}).get("ctors", []):
            if ctor["name"] == name:
                if ctor["type"] == const(carrier_name):
                    return "c0"
                return None
    d = db.get_declaration(name)
    if d is None:
        return None
    ty = d["type_ast"]
    C = const(carrier_name)
    if ty == C:
        return "c0"
    if ty == arrow(C, C):
        return "u1"
    if ty == arrow(C, arrow(C, C)):
        return "b2"
    if ty == arrow(C, arrow(C, PROP)):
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


def _lift_cross_type_template(template: Term, carrier_hid: int, field_hids: list[int]) -> Term:
    """Lift template where `carrier_hid` -> `bvar(depth + k)` and `field_hids[i]` -> `bvar(depth + k - 1 - i)`."""
    k = len(field_hids)
    slot_map = {hid: k - 1 - i for i, hid in enumerate(field_hids)}

    def _walk(node: Term, depth: int) -> Term:
        tag = node.get("tag")
        if tag == "hole":
            hid = node["id"]
            if hid == carrier_hid:
                return bvar(depth + k)
            if hid in slot_map:
                return bvar(depth + slot_map[hid])
            raise ValueError(f"Unmapped hole {hid}")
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
        return dict(node)

    return _walk(template, 0)


def _match_cross_law(
    law_ast: Term,
    field_kinds: list[str],
    thm_type: Term,
    db: KnowledgeDB,
) -> tuple[str, list[str]] | None:
    """Match a concrete theorem against a lifted cross-type `law_ast`."""
    k = len(field_kinds)
    bound_carrier: str | None = None
    bound_fields: list[str | None] = [None] * k

    def _m(pat: Term, tgt: Term, depth: int) -> bool:
        nonlocal bound_carrier
        ptag = pat.get("tag")
        if ptag == "bvar":
            idx = pat["idx"]
            if idx < depth:
                return tgt.get("tag") == "bvar" and tgt.get("idx") == idx
            if idx == depth + k:
                if tgt.get("tag") != "const" or tgt.get("levels"):
                    return False
                cname = tgt["name"]
                if not cname.startswith("MG.Type."):
                    return False
                if bound_carrier is None:
                    bound_carrier = cname
                    return True
                return bound_carrier == cname
            if depth <= idx < depth + k:
                slot = (k - 1) - (idx - depth)
                if tgt.get("tag") != "const" or tgt.get("levels"):
                    return False
                fname = tgt["name"]
                if bound_fields[slot] is None:
                    bound_fields[slot] = fname
                    return True
                return bound_fields[slot] == fname
            return False
        if ptag != tgt.get("tag"):
            return False
        if ptag == "sort":
            return pat.get("level") == tgt.get("level")
        if ptag == "const":
            return pat.get("name") == tgt.get("name") and pat.get("levels", []) == tgt.get("levels", [])
        if ptag == "app":
            return _m(pat["fn"], tgt["fn"], depth) and _m(pat["arg"], tgt["arg"], depth)
        if ptag in ("lam", "forall"):
            return _m(pat["binderType"], tgt["binderType"], depth) and _m(pat["body"], tgt["body"], depth + 1)
        return False

    if not _m(law_ast, thm_type, 0):
        return None
    if bound_carrier is None or any(f is None for f in bound_fields):
        return None
    resolved = [f for f in bound_fields if f is not None]
    for f_name, req_kind in zip(resolved, field_kinds):
        if _classify_const_kind(db, const(f_name), bound_carrier) != req_kind:
            return None
    return bound_carrier, resolved


def _classify_framework_niche(law_ast: Term, field_kinds: list[str]) -> str:
    s = canonical_json(law_ast)
    if "rel2" in field_kinds:
        return "relational_horn"
    if EXISTS_NAME in s:
        return "exists_solvability"
    return "equational"


def discover_cross_type_abstractions(
    client: KernelClient,
    db: KnowledgeDB,
    *,
    max_abstractions: int = 12,
    step: int = 100,
    existing_sigs: set[str] | None = None,
    start_idx: int = 1,
) -> list[dict[str, Any]]:
    """Anti-unify theorems across DIFFERENT generated inductive types (T1 != T2) into MG.XAbs.XXXX."""
    seen_sigs = existing_sigs if existing_sigs is not None else set()
    theorems = [
        d
        for d in db.list_declarations(kind="theorem")
        if d["name"].startswith("MG.VT.") and d["origin"] != "abstraction"
    ]
    candidates: dict[str, dict[str, Any]] = {}

    for i in range(len(theorems)):
        for j in range(i + 1, len(theorems)):
            t1, t2 = theorems[i], theorems[j]
            au = anti_unify(t1["type_ast"], t2["type_ast"])
            if au.similarity < 0.60 or len(au.substitutions) < 2 or len(au.substitutions) > 4:
                continue

            # Identify the carrier hole (MG.Type.XXXX vs MG.Type.YYYY with T1 != T2)
            carrier_hid = None
            c1_name = c2_name = None
            for hid, (s1, s2) in au.substitutions.items():
                if (
                    s1.get("tag") == "const"
                    and s2.get("tag") == "const"
                    and s1["name"].startswith("MG.Type.")
                    and s2["name"].startswith("MG.Type.")
                    and s1["name"] != s2["name"]
                ):
                    carrier_hid = hid
                    c1_name, c2_name = s1["name"], s2["name"]
                    break
            if carrier_hid is None or c1_name is None or c2_name is None:
                continue

            field_hids: list[int] = []
            field_kinds: list[str] = []
            valid = True
            for hid in sorted(au.substitutions.keys()):
                if hid == carrier_hid:
                    continue
                s1, s2 = au.substitutions[hid]
                k1 = _classify_const_kind(db, s1, c1_name)
                k2 = _classify_const_kind(db, s2, c2_name)
                if k1 is None or k1 != k2 or k1 == "carrier":
                    valid = False
                    break
                field_hids.append(hid)
                field_kinds.append(k1)
            if not valid or not field_hids:
                continue

            law_ast = _lift_cross_type_template(au.template, carrier_hid, field_hids)
            sig_key = canonical_json({"kinds": field_kinds, "law": law_ast})
            if sig_key in seen_sigs:
                continue
            if sig_key not in candidates:
                candidates[sig_key] = {
                    "sig_key": sig_key,
                    "field_kinds": field_kinds,
                    "law_ast": law_ast,
                    "similarity": au.similarity,
                }

    # Match all theorems across ALL types for each candidate
    ranked: list[tuple[int, int, float, dict[str, Any]]] = []
    for cand in candidates.values():
        matches: list[tuple[str, str, list[str]]] = []
        distinct_types: set[str] = set()
        for thm in theorems:
            m = _match_cross_law(cand["law_ast"], cand["field_kinds"], thm["type_ast"], db)
            if m is not None:
                cname, fnames = m
                matches.append((thm["name"], cname, fnames))
                distinct_types.add(cname)
        if len(distinct_types) >= 2:
            cand["matches"] = matches
            cand["distinct_types"] = sorted(distinct_types)
            ranked.append((len(distinct_types), len(matches), cand["similarity"], cand))

    ranked.sort(key=lambda x: (x[0], x[1], x[2]), reverse=True)

    discovered: list[dict[str, Any]] = []
    next_idx = start_idx
    for _nt, _nm, _sim, cand in ranked[:max_abstractions]:
        idx = next_idx
        abs_name = f"MG.XAbs.{idx:04d}"
        ctor_name = f"{abs_name}.mk"
        field_kinds = cand["field_kinds"]
        law_ast = cand["law_ast"]

        # Build ctor type: ∀ (A : Type 0) (f0 : ...) ... (law : law_ast), MG.XAbs.XXXX
        body: Term = forall_(law_ast, const(abs_name), name="law")
        for slot in range(len(field_kinds) - 1, -1, -1):
            bty = _binder_type_for_kind(field_kinds[slot], carrier_idx=slot)
            body = forall_(bty, body, name=f"f{slot}")
        ctor_type = forall_(TYPE0, body, name="carrier")

        ind_decl = inductive_decl(abs_name, TYPE1, [(ctor_name, ctor_type)], num_params=0)
        res = client.check_decl(ind_decl, commit=True)
        if not res.get("ok"):
            continue
        db.record_declaration(
            "inductive",
            abs_name,
            TYPE1,
            value_ast={"ctors": [{"name": ctor_name, "type": ctor_type}]},
            used_axioms=res.get("used_axioms", []),
            step_discovered=step,
            origin="abstraction",
            dependencies=[(m[0], "generalizes") for m in cand["matches"]],
        )

        inst_list: list[dict[str, Any]] = []
        for k_i, (thm_name, cname, fnames) in enumerate(cand["matches"], 1):
            inst_name = f"MG.XInst.{idx:04d}_{k_i}"
            inst_val = apps(const(ctor_name), const(cname), *[const(fn) for fn in fnames], const(thm_name))
            i_res = client.check_decl(define_decl(inst_name, const(abs_name), inst_val), commit=True)
            if not i_res.get("ok"):
                continue
            db.record_declaration(
                "def",
                inst_name,
                const(abs_name),
                value_ast=inst_val,
                used_axioms=i_res.get("used_axioms", []),
                step_discovered=step,
                origin="abstraction",
                dependencies=[(abs_name, "instance_of"), (cname, "proof_uses"), (thm_name, "proof_uses")],
            )
            inst_list.append({"name": inst_name, "carrier": cname, "fields": fnames, "theorem": thm_name})

        # v0.2 reward score: Cross-Type Multiplier X(d) + Logical Depth
        m_types = len(cand["distinct_types"])
        x_mult = 1.0 + 0.6 * (m_types - 1)
        g_score = min(1.0, 0.4 + 0.15 * len(inst_list)) * x_mult
        c_score = min(1.0, (len(inst_list) - 1) / max(1.0, len(inst_list) + 1.0))
        r_v02 = round(0.45 * g_score + 0.35 * c_score, 4)

        seen_sigs.add(cand["sig_key"])
        next_idx += 1
        discovered.append(
            {
                "name": abs_name,
                "sig_key": cand["sig_key"],
                "niche": _classify_framework_niche(law_ast, field_kinds),
                "field_kinds": field_kinds,
                "distinct_types": cand["distinct_types"],
                "num_instances": len(inst_list),
                "formula": format_abstract_law(ctor_type),
                "R_v02": r_v02,
                "instances": inst_list,
                "used_axioms": res.get("used_axioms", []),
            }
        )
    return discovered


def run_v02_open_experiment(
    config: dict[str, Any],
    *,
    run_dir: Path,
    verify_cli: bool = True,
    lean_backend_dir: Path = DEFAULT_LEAN_BACKEND_DIR,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    run_dir.mkdir(parents=True, exist_ok=True)
    db_path = run_dir / "knowledge.db"
    sigs = [tuple(s) for s in config.get("inductive_signatures", [(0, 0), (0, 0, 0), (0, 1), (0, 2)])]
    max_unary = int(config.get("max_unary_per_type", 4))
    max_binary = int(config.get("max_binary_per_type", 5))
    max_xabs = int(config.get("max_cross_abstractions", 12))

    type_summaries: list[dict[str, Any]] = []
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=lean_backend_dir) as client:
        db.create_run("V02_f0_open", "F1", classical_axioms=[], seed=int(config.get("seed", 42)), lean_version="4.24.0")
        init_r = client.init("F1", classical_axioms=[])
        if not init_r.get("ok"):
            raise RuntimeError(f"Init F1 failed: {init_r}")

        specs = InductiveTypeSynthesizer().synthesize_types(client, db, signatures=sigs, max_types=len(sigs))
        op_synth = GenericRecursorOpSynthesizer()
        prover = UniversalProver()

        for idx, sp in enumerate(specs):
            ops = op_synth.synthesize_ops_for_type(client, db, sp, max_unary=max_unary, max_binary=max_binary, step_offset=idx * 20)
            res = prover.explore_type_theories(client, db, sp, ops, step_offset=idx * 50)
            type_summaries.append(
                {
                    "type_name": sp.name,
                    "signature": list(sp.signature),
                    "is_finite": sp.is_finite,
                    "num_ops": len(ops),
                    "equational_theorems": len(res["equational_theorems"]),
                    "exists_theorems": len(res["exists_theorems"]),
                    "relations": len(res["relations"]),
                    "relation_theorems": len(res["relation_theorems"]),
                    "hindsight_theorems": len(res["hindsight_theorems"]),
                }
            )

        cross_abs = discover_cross_type_abstractions(client, db, max_abstractions=max_xabs, step=500)

        # Build MAP-Elites niche archive
        map_elites: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for item in cross_abs:
            map_elites[item["niche"]].append(item)

        export_resp = client.export_lean()
        if not export_resp.get("ok"):
            raise RuntimeError(f"export_lean failed: {export_resp}")
        exported_path = run_dir / "exported_theory.lean"
        exported_path.write_text(export_resp["source"], encoding="utf-8")

        cli_ok = None
        cli_out = ""
        if verify_cli:
            cli_ok, cli_out = verify_lean_file_cli(export_resp["source"], lean_backend_dir.resolve())

    elapsed = round(time.perf_counter() - t0, 3)

    # Generate Markdown report
    lines = [
        "# Project MathGenesis v0.2-Step 1: Data-Free Open-Ended Discovery Report",
        "",
        f"- **Foundation**: `F1` (ZERO pre-given data types, ZERO `Nat`, ZERO axioms)",
        f"- **Elapsed**: `{elapsed}s`",
        f"- **Independent `lean` CLI Verification**: `{'PASS' if cli_ok else 'FAIL'}`",
        "",
        "## 1. Autonomously Generated Inductive Types & Discovered Theories",
        "",
        "| Type | Signature | Finite? | Ops | Eq Thms | `∀∃` Inverse Thms | `R_f` Rels | Preorder Thms | Hindsight |",
        "|---|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for ts in type_summaries:
        lines.append(
            f"| `{ts['type_name']}` | `{tuple(ts['signature'])}` | {ts['is_finite']} | {ts['num_ops']} "
            f"| {ts['equational_theorems']} | {ts['exists_theorems']} | {ts['relations']} "
            f"| {ts['relation_theorems']} | {ts['hindsight_theorems']} |"
        )

    lines.extend(["", "## 2. Cross-Type Abstractions (`MG.XAbs.*`) & MAP-Elites Niches", ""])
    lines.append("| Structure | Niche | Distinct Types | Instances | $R_{\\text{v0.2}}$ | Formal Abstract Law |")
    lines.append("|---|---|---:|---:|---:|---|")
    for item in cross_abs:
        lines.append(
            f"| `{item['name']}` | `{item['niche']}` | {len(item['distinct_types'])} (`{','.join(item['distinct_types'])}`) "
            f"| {item['num_instances']} | {item['R_v02']:.3f} | `{item['formula']}` |"
        )

    report_md = "\n".join(lines)
    (run_dir / "v02_open_report.md").write_text(report_md, encoding="utf-8")

    summary = {
        "foundation": "F1",
        "elapsed_sec": elapsed,
        "cli_verified": cli_ok,
        "type_summaries": type_summaries,
        "cross_type_abstractions": cross_abs,
        "map_elites_niches": {k: len(v) for k, v in map_elites.items()},
        "exported_lean_path": str(exported_path),
        "db_path": str(db_path),
    }
    if cli_ok is False:
        summary["cli_error"] = cli_out
    (run_dir / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run v0.2-Step 1 data-free open-ended discovery.")
    parser.add_argument("--config", type=Path, default=REPO_ROOT / "experiments" / "configs" / "V02_f0_open.yaml")
    parser.add_argument("--out-dir", type=Path, default=REPO_ROOT / "runs" / "v02_open_v0.1")
    args = parser.parse_args()
    cfg = load_config(args.config)
    run_v02_open_experiment(cfg, run_dir=args.out_dir, verify_cli=True)
    print((args.out_dir / "v02_open_report.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
