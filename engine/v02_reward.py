"""v0.2 Evaluation Function & MAP-Elites Niche Archive (docs/PLAN_REWARD_v0.2.md).

Purely information-theoretic & structural (zero human-math hardcoding):
  - Non-degeneracy multiplier D(d) in [0.25, 1.0] via output image entropy
  - Logical depth L_depth(d) = log(1 + proof_size / type_size) * rec/exists bonus
  - Cross-type multiplier X(d) = 1 + 0.6 * (num_distinct_carrier_types - 1)
  - Cross-framework bridge bonus B(d) for relations, ∀∃ laws, and cross-type morphisms
  - MAP-Elites niche archive protecting diversity across frameworks and cross-type depth
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from engine.ast_types import Term, app, ast_size, canonical_json
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB


@dataclass(frozen=True)
class V02RewardBreakdown:
    D_nondeg: float
    G_eff: float
    C_comp: float
    L_depth: float
    B_bridge: float
    U_reuse: float
    X_mult: float
    isolated: bool
    R_v02: float
    niche: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "D_nondeg": round(self.D_nondeg, 4),
            "G_eff": round(self.G_eff, 4),
            "C_comp": round(self.C_comp, 4),
            "L_depth": round(self.L_depth, 4),
            "B_bridge": round(self.B_bridge, 4),
            "U_reuse": round(self.U_reuse, 4),
            "X_mult": round(self.X_mult, 4),
            "isolated": self.isolated,
            "R_v02": round(self.R_v02, 4),
            "niche": self.niche,
        }


def compute_image_entropy_multiplier(
    client: KernelClient,
    op_term: Term,
    closed_terms: Sequence[Term],
    arity: int,
) -> float:
    """Compute D(d) in [0.25, 1.0] from output diversity over small closed test terms."""
    if not closed_terms or len(closed_terms) < 2:
        return 1.0
    sample = list(closed_terms[:4])
    outputs: list[Term] = []
    if arity == 1:
        for t in sample:
            outputs.append(app(op_term, t))
    elif arity == 2:
        for a in sample[:3]:
            for b in sample[:3]:
                outputs.append(app(app(op_term, a), b))
    else:
        return 1.0

    # Cluster outputs by kernel definitional equality to count distinct equivalence classes
    reps: list[Term] = []
    counts: list[int] = []
    for out in outputs:
        matched = False
        for idx, rep in enumerate(reps):
            r = client.is_def_eq(out, rep)
            if r.get("ok") and r.get("is_def_eq"):
                counts[idx] += 1
                matched = True
                break
        if not matched:
            reps.append(out)
            counts.append(1)

    total = sum(counts)
    if total <= 1 or len(reps) <= 1:
        return 0.25  # Constant-collapsing degenerate operation
    entropy = -sum((c / total) * math.log(c / total) for c in counts if c > 0)
    max_ent = math.log(min(len(sample), total))
    norm_ent = min(1.0, entropy / max(max_ent, 1e-9))
    return 0.25 + 0.75 * norm_ent


def compute_logical_depth(type_ast: Mapping[str, Any], value_ast: Mapping[str, Any] | None) -> float:
    """Bennett-inspired logical depth: rewards concise statements with non-trivial proofs."""
    t_sz = max(1, ast_size(type_ast))
    if value_ast is None or not isinstance(value_ast, Mapping) or "tag" not in value_ast:
        return 0.2
    v_sz = max(1, ast_size(value_ast))
    s = canonical_json(value_ast)
    uses_deep = (".rec" in s) or ("MG.F1.Exists" in s) or ("MG.H." in s)
    raw = math.log1p(v_sz / float(t_sz)) * (1.5 if uses_deep else 0.7)
    return min(1.0, raw / 2.2)


def classify_niche(
    name: str,
    kind: str,
    type_ast: Mapping[str, Any],
    *,
    num_distinct_types: int = 1,
    explicit_niche: str | None = None,
) -> str:
    if explicit_niche:
        fw = explicit_niche
    else:
        s = canonical_json(type_ast)
        if "MG.Rel." in s:
            fw = "relational_horn"
        elif "MG.F1.Exists" in s:
            fw = "exists_solvability"
        elif "MG.Morph." in s or name.startswith("MG.Morph"):
            fw = "morphism"
        else:
            fw = "equational"
    scope = "cross_type" if num_distinct_types >= 2 else "single_type"
    return f"{fw}:{scope}"


class MAPElitesArchive:
    """Maintains top-K elite declarations per (framework:scope) niche to prevent mode collapse."""

    def __init__(self, max_per_niche: int = 8) -> None:
        self.max_per_niche = max_per_niche
        self._buckets: dict[str, list[tuple[float, str, dict[str, Any]]]] = defaultdict(list)

    def add(self, niche: str, score: float, name: str, meta: dict[str, Any]) -> None:
        bucket = self._buckets[niche]
        # Replace if name already present
        bucket[:] = [item for item in bucket if item[1] != name]
        bucket.append((float(score), name, meta))
        bucket.sort(key=lambda x: x[0], reverse=True)
        if len(bucket) > self.max_per_niche:
            del bucket[self.max_per_niche :]

    def summary(self) -> dict[str, dict[str, Any]]:
        out: dict[str, dict[str, Any]] = {}
        for niche, items in sorted(self._buckets.items()):
            out[niche] = {
                "count": len(items),
                "top_score": round(items[0][0], 4) if items else 0.0,
                "top_name": items[0][1] if items else "",
            }
        return out


class V02RewardEvaluator:
    """Computes and logs v0.2 rewards against KnowledgeDB and updates a MAPElitesArchive."""

    def __init__(
        self,
        weights: Mapping[str, float] | None = None,
        archive: MAPElitesArchive | None = None,
    ) -> None:
        default = {
            "G": 0.30,
            "C": 0.25,
            "L": 0.15,
            "B": 0.15,
            "U": 0.15,
            "iso": 0.25,
            "K": 0.05,
        }
        if weights:
            default.update({k: float(v) for k, v in weights.items()})
        self.weights = default
        self.archive = archive if archive is not None else MAPElitesArchive()

    def score_declaration(
        self,
        db: KnowledgeDB,
        decl_name: str,
        *,
        step: int = 0,
        nondeg_multiplier: float = 1.0,
        num_instances: int = 0,
        num_distinct_types: int = 1,
        explicit_niche: str | None = None,
        record: bool = True,
    ) -> V02RewardBreakdown:
        d = db.get_declaration(decl_name)
        if d is None:
            raise KeyError(f"Declaration not found: {decl_name}")

        g = db.get_dependency_graph()
        kind = d["kind"]
        type_ast = d["type_ast"]
        value_ast = d.get("value_ast")
        in_deg = g.in_degree(decl_name) if decl_name in g else 0
        out_deg = g.out_degree(decl_name) if decl_name in g else 0

        x_mult = 1.0 + 0.6 * max(0, num_distinct_types - 1)
        if kind == "inductive" and decl_name.startswith("MG.XAbs."):
            g_base = min(1.0, 0.45 + 0.12 * max(2, num_instances))
            c_val = min(1.0, (max(2, num_instances) - 1) / float(max(2, num_instances) + 1))
            iso = False
        elif kind == "theorem":
            g_base = 0.5 if in_deg > 0 else 0.2
            c_val = 0.3 if in_deg > 0 else 0.0
            # Isolated only if no abstraction or other theorem references it and it uses no prior theorem
            has_thm_edge = any(
                (src.startswith("MG.X") or src.startswith("MG.VT.")) for src, _ in (g.in_edges(decl_name) if decl_name in g else [])
            ) or any(
                dst.startswith("MG.VT.") for _, dst in (g.out_edges(decl_name) if decl_name in g else [])
            )
            iso = not has_thm_edge
        else:
            g_base = 0.2
            c_val = 0.0
            iso = False

        g_eff = g_base * x_mult
        l_depth = compute_logical_depth(type_ast, value_ast)
        u_reuse = min(1.0, math.log1p(in_deg + 0.5 * out_deg) / 2.5)
        niche = classify_niche(
            decl_name,
            kind,
            type_ast,
            num_distinct_types=num_distinct_types,
            explicit_niche=explicit_niche,
        )
        fw_prefix = niche.split(":")[0]
        b_bridge = 1.0 if fw_prefix in ("relational_horn", "exists_solvability", "morphism") else (0.5 if num_distinct_types >= 2 else 0.0)
        k_pen = min(1.0, math.log1p(max(1, int(d.get("ast_size", 1)))) / 6.0)

        w = self.weights
        raw_r = (
            nondeg_multiplier
            * (w["G"] * g_eff + w["C"] * c_val + w["L"] * l_depth + w["B"] * b_bridge + w["U"] * u_reuse)
            - (w["iso"] if iso else 0.0)
            - w["K"] * k_pen
        )
        r_v02 = max(0.0, raw_r)

        if record:
            db.record_reward(
                d["decl_id"],
                step=step,
                N=b_bridge,
                C=c_val,
                U=u_reuse,
                G=g_eff,
                F=l_depth,
                K=k_pen,
                R_total=r_v02,
                metadata={
                    "v": "0.2",
                    "D_nondeg": round(nondeg_multiplier, 4),
                    "X_mult": round(x_mult, 4),
                    "niche": niche,
                    "isolated": iso,
                    "raw_r": round(raw_r, 4),
                },
            )

        if kind in ("theorem", "inductive") and not decl_name.startswith("MG.H."):
            self.archive.add(niche, r_v02, decl_name, {"kind": kind, "distinct_types": num_distinct_types})

        return V02RewardBreakdown(
            D_nondeg=nondeg_multiplier,
            G_eff=g_eff,
            C_comp=c_val,
            L_depth=l_depth,
            B_bridge=b_bridge,
            U_reuse=u_reuse,
            X_mult=x_mult,
            isolated=iso,
            R_v02=r_v02,
            niche=niche,
        )
