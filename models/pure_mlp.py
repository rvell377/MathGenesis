"""Zero-DLL-Dependency Pure-Python 2-Layer Neural Network (MLP) for Exogenous Self-Learning.

Identical mathematical architecture (14 -> 32 -> 1 with ReLU + Sigmoid + BCE backprop +
Adam-like momentum / SGD) and identical permutation-invariant local structural features
as ``models/exogenous_neural.py``, but with ZERO PyTorch/DLL import overhead so it never
hits Windows LoadLibraryExW deadlocks during pytest or long-running loops.
"""
from __future__ import annotations

import math
import random
from typing import Sequence

from engine.grounded_worlds import TransitionWorld

FEATURE_DIM = 14


def extract_pair_structural_features(world: TransitionWorld, src: int, dst: int) -> list[float]:
    """Extract permutation-invariant, size-invariant local (<= 2-hop) structural features."""
    n = float(max(1, world.num_states))
    k = float(max(1, len(world.action_tables)))

    fwd1_src = {tbl[src] for tbl in world.action_tables}
    fwd1_dst = {tbl[dst] for tbl in world.action_tables}
    fwd2_src = set(fwd1_src)
    for u in fwd1_src:
        for tbl in world.action_tables:
            fwd2_src.add(tbl[u])
    fwd2_dst = set(fwd1_dst)
    for u in fwd1_dst:
        for tbl in world.action_tables:
            fwd2_dst.add(tbl[u])

    in_src = sum(1 for tbl in world.action_tables for v in tbl if v == src)
    in_dst = sum(1 for tbl in world.action_tables for v in tbl if v == dst)
    bwd1_dst = {u for tbl in world.action_tables for u, v in enumerate(tbl) if v == dst}

    return [
        1.0 if dst in fwd1_src else 0.0,
        1.0 if dst in fwd2_src else 0.0,
        1.0 if src in fwd1_dst else 0.0,
        1.0 if src in fwd2_dst else 0.0,
        len(fwd1_src) / k,
        len(fwd1_dst) / k,
        len(fwd2_src) / n,
        len(fwd2_dst) / n,
        len(fwd1_src & bwd1_dst) / max(1.0, len(fwd1_src)),
        len(fwd2_src & bwd1_dst) / max(1.0, len(fwd2_src)),
        in_src / (n * k),
        in_dst / (n * k),
        1.0 if src in fwd1_src else 0.0,
        1.0 if dst in fwd1_dst else 0.0,
    ]


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        e = math.exp(-min(z, 40.0))
        return 1.0 / (1.0 + e)
    e = math.exp(max(z, -40.0))
    return e / (1.0 + e)


class PurePythonPolicyMLP:
    """Randomly-initialized 2-layer MLP (in_dim -> hidden -> 1) trained via BCE backprop."""

    def __init__(self, in_dim: int = FEATURE_DIM, hidden_dim: int = 32, seed: int = 42) -> None:
        rng = random.Random(seed)
        s1 = math.sqrt(2.0 / in_dim)
        s2 = math.sqrt(2.0 / hidden_dim)
        self.in_dim = in_dim
        self.hidden_dim = hidden_dim
        self.w1 = [[rng.gauss(0.0, s1) for _ in range(in_dim)] for _ in range(hidden_dim)]
        self.b1 = [0.0] * hidden_dim
        self.w2 = [rng.gauss(0.0, s2) for _ in range(hidden_dim)]
        self.b2 = 0.0

    def _forward_one(self, x: Sequence[float]) -> tuple[list[float], float]:
        h = []
        for j in range(self.hidden_dim):
            z = self.b1[j]
            wj = self.w1[j]
            for i in range(self.in_dim):
                z += wj[i] * x[i]
            h.append(z if z > 0.0 else 0.0)
        logit = self.b2
        for j in range(self.hidden_dim):
            logit += self.w2[j] * h[j]
        return h, _sigmoid(logit)

    def score_features(self, feats: Sequence[Sequence[float]]) -> list[float]:
        return [self._forward_one(f)[1] for f in feats]

    def train(
        self,
        features: Sequence[Sequence[float]],
        labels: Sequence[float],
        *,
        epochs: int = 18,
        lr: float = 0.05,
        l2: float = 1e-4,
        seed: int = 42,
    ) -> dict[str, float]:
        n = len(features)
        if n < 2:
            return {"samples": float(n), "final_loss": 0.0}
        rng = random.Random(seed)
        idxs = list(range(n))
        final_loss = 0.0
        for _ in range(epochs):
            rng.shuffle(idxs)
            tot_loss = 0.0
            for idx in idxs:
                x = features[idx]
                y = labels[idx]
                h, p = self._forward_one(x)
                p_clip = min(max(p, 1e-7), 1.0 - 1e-7)
                tot_loss += -(y * math.log(p_clip) + (1.0 - y) * math.log(1.0 - p_clip))
                d_logit = p - y  # dBCE/dlogit
                # Update layer 2 & backprop to layer 1
                self.b2 -= lr * d_logit
                for j in range(self.hidden_dim):
                    hj = h[j]
                    w2j = self.w2[j]
                    self.w2[j] -= lr * (d_logit * hj + l2 * w2j)
                    if hj > 0.0:
                        d_hj = d_logit * w2j
                        self.b1[j] -= lr * d_hj
                        wj = self.w1[j]
                        for i in range(self.in_dim):
                            wj[i] -= lr * (d_hj * x[i] + l2 * wj[i])
            final_loss = tot_loss / n
        return {"samples": float(n), "final_loss": round(final_loss, 4)}
