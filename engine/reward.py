"""Reward function R(d) = w1*N + w2*C + w3*U + w4*G + w5*F - w6*K for Project MathGenesis.

Implements all 6 metrics from docs/DESIGN_v0.1.md §6 with rolling Z-score + sigmoid
normalization to [0, 1] and experiment weight presets E00..E06.
"""

from __future__ import annotations

import math
from collections import Counter, deque
from dataclasses import dataclass
from typing import Any, Mapping, Sequence

import networkx as nx

from engine.ast_types import ast_size, canonical_json
from engine.knowledge_db import KnowledgeDB

REWARD_PRESETS: dict[str, dict[str, float]] = {
    "E00": {"N": 0.0, "C": 0.0, "U": 0.0, "G": 0.0, "F": 0.0, "K": 0.0},
    "E01": {"N": 0.20, "C": 0.0, "U": 0.0, "G": 0.0, "F": 0.0, "K": 0.01},
    "E02": {"N": 0.10, "C": 0.10, "U": 0.10, "G": 0.60, "F": 0.10, "K": 0.05},
    "E03": {"N": 0.10, "C": 0.60, "U": 0.10, "G": 0.10, "F": 0.10, "K": 0.05},
    "E04": {"N": 0.10, "C": 0.10, "U": 0.10, "G": 0.10, "F": 0.60, "K": 0.05},
    "E05": {"N": 0.0, "C": 0.35, "U": 0.30, "G": 0.35, "F": 0.0, "K": 0.05},
    "E06": {"N": 0.105, "C": 0.211, "U": 0.158, "G": 0.263, "F": 0.263, "K": 0.05},
}


def _sigmoid(x: float) -> float:
    if x >= 0:
        z = math.exp(-min(x, 60.0))
        return 1.0 / (1.0 + z)
    z = math.exp(max(x, -60.0))
    return z / (1.0 + z)


def _extract_subtree_hashes(term: Mapping[str, Any], out: list[str]) -> None:
    if not isinstance(term, Mapping):
        return
    out.append(canonical_json(term))
    tag = term.get("tag")
    if tag == "app":
        _extract_subtree_hashes(term["fn"], out)
        _extract_subtree_hashes(term["arg"], out)
    elif tag in ("lam", "forall"):
        _extract_subtree_hashes(term["binderType"], out)
        _extract_subtree_hashes(term["body"], out)
    elif tag == "let":
        _extract_subtree_hashes(term["type"], out)
        _extract_subtree_hashes(term["val"], out)
        _extract_subtree_hashes(term["body"], out)


def _collect_constants(term: Any, out: list[str]) -> None:
    if isinstance(term, Mapping):
        if term.get("tag") == "const" and isinstance(term.get("name"), str):
            out.append(term["name"])
        for v in term.values():
            _collect_constants(v, out)
    elif isinstance(term, list):
        for item in term:
            _collect_constants(item, out)


def _count_type_params(type_ast: Mapping[str, Any]) -> int:
    """Count leading forall binders whose binderType is a Sort (Type u / Prop)."""
    count = 0
    cur: Any = type_ast
    while isinstance(cur, Mapping) and cur.get("tag") == "forall":
        bty = cur.get("binderType")
        if isinstance(bty, Mapping) and bty.get("tag") == "sort":
            count += 1
        cur = cur.get("body")
    return count


def compute_novelty(
    type_ast: Mapping[str, Any],
    existing_type_asts: Sequence[Mapping[str, Any]],
    *,
    is_1step_derivable: bool = False,
) -> float:
    """N(d): Minimum normalized subtree-multiset distance to existing types."""
    if is_1step_derivable:
        return 0.0
    if not existing_type_asts:
        return 1.0
    sub_a: list[str] = []
    _extract_subtree_hashes(type_ast, sub_a)
    ca = Counter(sub_a)
    min_dist = 1.0
    for other in existing_type_asts:
        sub_b: list[str] = []
        _extract_subtree_hashes(other, sub_b)
        cb = Counter(sub_b)
        inter = sum((ca & cb).values())
        union = sum((ca | cb).values())
        dist = 1.0 - (inter / union) if union > 0 else 0.0
        if dist < min_dist:
            min_dist = dist
            if min_dist == 0.0:
                break
    return min_dist


def compute_compression(
    before_total_nodes: int,
    after_total_nodes: int,
    new_decl_nodes: int = 0,
) -> float:
    """C(d): MDL library compression ratio (L_before - (L_after + L_new)) / L_before."""
    if before_total_nodes <= 0:
        return 0.0
    delta = before_total_nodes - (after_total_nodes + new_decl_nodes)
    return max(0.0, delta / float(before_total_nodes))


def compute_reusability(
    decl_name: str,
    dep_graph: nx.DiGraph,
    *,
    alpha: float = 2.0,
) -> float:
    """U(d): log(1 + in_degree) + alpha * PageRank in the dependency DAG.

    Note: In KnowledgeDB.get_dependency_graph(), edge (src -> dst) means src uses dst,
    so in-degree of dst counts how many downstream declarations reuse dst.
    """
    if decl_name not in dep_graph:
        return 0.0
    in_deg = dep_graph.in_degree(decl_name)
    pr = 0.0
    if dep_graph.number_of_nodes() > 0:
        try:
            ranks = nx.pagerank(dep_graph, alpha=0.85)
            pr = float(ranks.get(decl_name, 0.0))
        except Exception:
            pr = 0.0
    return math.log1p(in_deg) + alpha * pr


def compute_generality(
    type_ast: Mapping[str, Any],
    *,
    level_params: Sequence[str] | None = None,
    num_instances: int = 0,
    concrete_prefixes: tuple[str, ...] = ("MG.F2.Nat.zero", "MG.F2.Nat.succ", "MG.F2.Nat"),
) -> float:
    """G(d): (num_type_params + num_level_params + num_instances) / (1 + concrete_ctor_refs)."""
    type_params = _count_type_params(type_ast) + (len(level_params) if level_params else 0)
    consts: list[str] = []
    _collect_constants(type_ast, consts)
    concrete_refs = sum(1 for c in consts if any(c == p or c.startswith(p + ".") for p in concrete_prefixes))
    return (type_params + num_instances) / float(1 + concrete_refs)


def compute_fertility_fast(
    kind: str,
    type_ast: Mapping[str, Any],
    existing_decl_count: int,
    *,
    num_instances: int = 0,
) -> float:
    """F(d) fast proxy: frontier expansion based on declaration kind, arity, and instances."""
    # Count forall binders (arity / parametricity)
    arity = 0
    cur: Any = type_ast
    while isinstance(cur, Mapping) and cur.get("tag") == "forall":
        arity += 1
        cur = cur.get("body")
    if kind == "inductive":
        # New abstract/inductive type unlocks new functions, instances, and generic theorems
        return math.log1p(max(1, arity + num_instances) * max(1, existing_decl_count))
    if kind in ("def", "define"):
        # New operation unlocks new equational/relational conjecture schemas
        return math.log1p((arity + 1) * max(1, existing_decl_count) * 0.5)
    # Theorem unlocks rewriting/generalization schemas
    return math.log1p(arity + num_instances) * 0.5


def compute_cost(
    check_time_ms: float,
    search_nodes: int,
    decl_ast_size: int,
    *,
    beta1: float = 0.2,
    beta2: float = 0.3,
    beta3: float = 0.01,
) -> float:
    """K(d): Computational cost penalty."""
    return (
        beta1 * math.log1p(max(0.0, check_time_ms))
        + beta2 * math.log1p(max(0, search_nodes))
        + beta3 * max(0, decl_ast_size)
    )


class RollingNormalizer:
    """Online rolling Z-score + sigmoid normalizer mapping raw metrics into [0, 1]."""

    def __init__(self, window: int = 500) -> None:
        self.window = max(2, window)
        self._history: dict[str, deque[float]] = {}

    def normalize(self, key: str, value: float) -> float:
        buf = self._history.setdefault(key, deque(maxlen=self.window))
        buf.append(float(value))
        if len(buf) < 3:
            # Cold start: smooth squash of raw value
            return _sigmoid(value - 0.5) if value != 0.0 else 0.0
        mean = sum(buf) / len(buf)
        var = sum((x - mean) ** 2 for x in buf) / len(buf)
        std = math.sqrt(var)
        if std < 1e-9:
            return 0.5 if value > 0.0 else 0.0
        return _sigmoid((value - mean) / std)


@dataclass
class RewardBreakdown:
    N: float
    C: float
    U: float
    G: float
    F: float
    K: float
    R_total: float
    raw: dict[str, float]

    def to_dict(self) -> dict[str, Any]:
        return {
            "N": self.N,
            "C": self.C,
            "U": self.U,
            "G": self.G,
            "F": self.F,
            "K": self.K,
            "R_total": self.R_total,
            "raw": self.raw,
        }


class RewardEvaluator:
    """Evaluates and logs rewards for accepted declarations against KnowledgeDB."""

    def __init__(
        self,
        preset: str = "E06",
        weights: Mapping[str, float] | None = None,
        window: int = 500,
    ) -> None:
        base = dict(REWARD_PRESETS.get(preset, REWARD_PRESETS["E06"]))
        if weights:
            base.update({k: float(v) for k, v in weights.items()})
        self.preset = preset
        self.weights = base
        self.normalizer = RollingNormalizer(window=window)

    def evaluate_declaration(
        self,
        db: KnowledgeDB,
        decl_name: str,
        *,
        step: int = 0,
        check_time_ms: float = 0.0,
        search_nodes: int = 1,
        compression_override: float | None = None,
        num_instances: int = 0,
        record: bool = True,
    ) -> RewardBreakdown:
        decl = db.get_declaration(decl_name)
        if decl is None:
            raise KeyError(f"Declaration not found in KnowledgeDB: {decl_name}")

        all_decls = db.list_declarations()
        other_types = [
            d["type_ast"] for d in all_decls if d["name"] != decl_name and d.get("type_ast")
        ]
        dep_graph = db.get_dependency_graph()

        raw_N = compute_novelty(decl["type_ast"], other_types)
        raw_C = float(compression_override) if compression_override is not None else 0.0
        raw_U = compute_reusability(decl_name, dep_graph)
        raw_G = compute_generality(
            decl["type_ast"],
            level_params=decl.get("level_params", []),
            num_instances=num_instances,
        )
        raw_F = compute_fertility_fast(
            decl["kind"],
            decl["type_ast"],
            len(all_decls),
            num_instances=num_instances,
        )
        raw_K = compute_cost(check_time_ms, search_nodes, int(decl.get("ast_size", 1)))

        n_N = self.normalizer.normalize("N", raw_N)
        n_C = self.normalizer.normalize("C", raw_C) if raw_C > 0.0 else 0.0
        n_U = self.normalizer.normalize("U", raw_U) if raw_U > 0.0 else 0.0
        n_G = self.normalizer.normalize("G", raw_G) if raw_G > 0.0 else 0.0
        n_F = self.normalizer.normalize("F", raw_F)
        n_K = self.normalizer.normalize("K", raw_K)

        w = self.weights
        r_total = (
            w.get("N", 0.0) * n_N
            + w.get("C", 0.0) * n_C
            + w.get("U", 0.0) * n_U
            + w.get("G", 0.0) * n_G
            + w.get("F", 0.0) * n_F
            - w.get("K", 0.0) * n_K
        )

        raw = {"N": raw_N, "C": raw_C, "U": raw_U, "G": raw_G, "F": raw_F, "K": raw_K}
        breakdown = RewardBreakdown(
            N=n_N, C=n_C, U=n_U, G=n_G, F=n_F, K=n_K, R_total=r_total, raw=raw
        )

        if record:
            db.record_reward(
                decl["decl_id"],
                step=step,
                N=n_N,
                C=n_C,
                U=n_U,
                G=n_G,
                F=n_F,
                K=n_K,
                R_total=r_total,
                metadata={"preset": self.preset, "raw": raw},
            )
        return breakdown
