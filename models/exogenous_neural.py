"""Stage 3: Hack-Proof Exogenous-Signal Neural Guide (Randomly Initialized PyTorch).

Zero pretrained weights, zero external training data, zero intrinsic proxy rewards.
Trains strictly on binary exogenous Lean-kernel verification outcomes (1 = Lean
accepted a valid proof of an exogenous world task, 0 = proof failed/unsolved).

Uses permutation-invariant, size-invariant local structural features of a transition
world (in-degrees, 1-hop / 2-hop forward-set overlaps, sink/cycle indicators,
normalized by state count) so a model trained on 8-state exogenous worlds can
generalize zero-shot to unseen 8-state AND out-of-size 12-state worlds.
"""
from __future__ import annotations

from typing import Sequence
import torch
import torch.nn as nn

from engine.grounded_worlds import TransitionWorld

FEATURE_DIM = 14


def extract_pair_structural_features(world: TransitionWorld, src: int, dst: int) -> list[float]:
    """Extract permutation-invariant, size-invariant structural features for (src, dst).

    Strictly limited to bounded local (<= 2-hop) graph statistics — NEVER runs full
    reachability BFS (which would leak the answer).
    """
    n = float(max(1, world.num_states))
    k = float(max(1, len(world.action_tables)))

    # 1-hop forward neighbors
    fwd1_src = {tbl[src] for tbl in world.action_tables}
    fwd1_dst = {tbl[dst] for tbl in world.action_tables}
    # 2-hop forward neighbors (bounded local neighborhood)
    fwd2_src = set(fwd1_src)
    for u in fwd1_src:
        for tbl in world.action_tables:
            fwd2_src.add(tbl[u])
    fwd2_dst = set(fwd1_dst)
    for u in fwd1_dst:
        for tbl in world.action_tables:
            fwd2_dst.add(tbl[u])

    # In-degrees (how many transitions enter src / dst)
    in_src = sum(1 for tbl in world.action_tables for v in tbl if v == src)
    in_dst = sum(1 for tbl in world.action_tables for v in tbl if v == dst)

    # 1-hop backward predecessors of dst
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
        1.0 if src in fwd1_src else 0.0,  # self-loop at src
        1.0 if dst in fwd1_dst else 0.0,  # self-loop at dst
    ]


class ExogenousProofPolicyNet(nn.Module):
    """Small randomly-initialized neural scorer trained purely on exogenous Lean outcomes."""

    def __init__(self, in_dim: int = FEATURE_DIM, hidden_dim: int = 64) -> None:
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(in_dim, hidden_dim),
            nn.GELU(),
            nn.Linear(hidden_dim, hidden_dim),
            nn.GELU(),
            nn.Linear(hidden_dim, 1),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.net(x).squeeze(-1)

    @torch.no_grad()
    def score_features(self, feats: Sequence[Sequence[float]]) -> list[float]:
        self.eval()
        t = torch.tensor(feats, dtype=torch.float32)
        logits = self.forward(t)
        return torch.sigmoid(logits).tolist()


def train_exogenous_policy(
    model: ExogenousProofPolicyNet,
    features: list[list[float]],
    labels: list[float],
    *,
    epochs: int = 12,
    batch_size: int = 16,
    lr: float = 3e-3,
    seed: int = 42,
) -> dict[str, float]:
    """Train on binary exogenous Lean-acceptance labels (BCEWithLogitsLoss)."""
    if len(features) < 2:
        return {"initial_loss": 0.0, "final_loss": 0.0, "samples": float(len(features))}

    torch.manual_seed(seed)
    x = torch.tensor(features, dtype=torch.float32)
    y = torch.tensor(labels, dtype=torch.float32)

    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    loss_fn = nn.BCEWithLogitsLoss()

    model.train()
    n = x.shape[0]
    init_loss = 0.0
    final_loss = 0.0
    for ep in range(epochs):
        perm = torch.randperm(n)
        ep_loss = 0.0
        batches = 0
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            opt.zero_grad()
            logits = model(x[idx])
            loss = loss_fn(logits, y[idx])
            loss.backward()
            opt.step()
            ep_loss += float(loss.item())
            batches += 1
        avg_loss = ep_loss / max(1, batches)
        if ep == 0:
            init_loss = avg_loss
        final_loss = avg_loss

    return {
        "initial_loss": round(init_loss, 4),
        "final_loss": round(final_loss, 4),
        "samples": float(n),
    }
