"""Randomly initialized small AST Transformer for Project MathGenesis (Phase 4).

Architecture matches the proposal specification:
- 6 Transformer decoder layers
- Hidden dimension 256
- 8 Attention heads
- Context length 512 (configurable up to 2048)
- Formal AST vocabulary only (no natural language, no pretrained weights)
- ~5.0M parameters (default config) + lightweight test config for fast CPU CI
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F


@dataclass
class TransformerConfig:
    vocab_size: int = 1024
    n_layers: int = 6
    d_model: int = 256
    n_heads: int = 8
    d_ff: int = 1024
    max_seq_len: int = 512
    dropout: float = 0.1
    pad_id: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "vocab_size": self.vocab_size,
            "n_layers": self.n_layers,
            "d_model": self.d_model,
            "n_heads": self.n_heads,
            "d_ff": self.d_ff,
            "max_seq_len": self.max_seq_len,
            "dropout": self.dropout,
            "pad_id": self.pad_id,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TransformerConfig:
        return cls(**{k: d[k] for k in cls.__dataclass_fields__ if k in d})


class CausalSelfAttention(nn.Module):
    def __init__(self, cfg: TransformerConfig) -> None:
        super().__init__()
        assert cfg.d_model % cfg.n_heads == 0
        self.n_heads = cfg.n_heads
        self.head_dim = cfg.d_model // cfg.n_heads
        self.qkv = nn.Linear(cfg.d_model, 3 * cfg.d_model)
        self.proj = nn.Linear(cfg.d_model, cfg.d_model)
        self.attn_drop = nn.Dropout(cfg.dropout)
        self.resid_drop = nn.Dropout(cfg.dropout)
        mask = torch.tril(torch.ones(cfg.max_seq_len, cfg.max_seq_len, dtype=torch.bool))
        self.register_buffer("causal_mask", mask.view(1, 1, cfg.max_seq_len, cfg.max_seq_len), persistent=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq_len, dim = x.size()
        qkv = self.qkv(x)
        q, k, v = qkv.split(dim, dim=2)
        q = q.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        k = k.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        v = v.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)

        att = (q @ k.transpose(-2, -1)) * (1.0 / math.sqrt(self.head_dim))
        att = att.masked_fill(~self.causal_mask[:, :, :seq_len, :seq_len], float("-inf"))
        att = F.softmax(att, dim=-1)
        att = self.attn_drop(att)
        y = att @ v
        y = y.transpose(1, 2).contiguous().view(bsz, seq_len, dim)
        return self.resid_drop(self.proj(y))


class TransformerBlock(nn.Module):
    def __init__(self, cfg: TransformerConfig) -> None:
        super().__init__()
        self.ln1 = nn.LayerNorm(cfg.d_model)
        self.attn = CausalSelfAttention(cfg)
        self.ln2 = nn.LayerNorm(cfg.d_model)
        self.mlp = nn.Sequential(
            nn.Linear(cfg.d_model, cfg.d_ff),
            nn.GELU(),
            nn.Linear(cfg.d_ff, cfg.d_model),
            nn.Dropout(cfg.dropout),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x = x + self.attn(self.ln1(x))
        x = x + self.mlp(self.ln2(x))
        return x


class MathGenesisTransformer(nn.Module):
    """Randomly-initialized causal Transformer over formal AST token sequences."""

    def __init__(self, cfg: TransformerConfig) -> None:
        super().__init__()
        self.cfg = cfg
        self.tok_emb = nn.Embedding(cfg.vocab_size, cfg.d_model, padding_idx=cfg.pad_id)
        self.pos_emb = nn.Embedding(cfg.max_seq_len, cfg.d_model)
        self.drop = nn.Dropout(cfg.dropout)
        self.blocks = nn.ModuleList([TransformerBlock(cfg) for _ in range(cfg.n_layers)])
        self.ln_f = nn.LayerNorm(cfg.d_model)
        self.lm_head = nn.Linear(cfg.d_model, cfg.vocab_size, bias=False)
        # Weight tying between token embedding and output projection
        self.lm_head.weight = self.tok_emb.weight
        # Value / utility head predicting expected reward R(d) of a candidate AST
        self.value_head = nn.Sequential(
            nn.Linear(cfg.d_model, cfg.d_model // 2),
            nn.GELU(),
            nn.Linear(cfg.d_model // 2, 1),
        )
        self.apply(self._init_weights)

    @staticmethod
    def _init_weights(module: nn.Module) -> None:
        if isinstance(module, nn.Linear):
            nn.init.normal_(module.weight, mean=0.0, std=0.02)
            if module.bias is not None:
                nn.init.zeros_(module.bias)
        elif isinstance(module, nn.Embedding):
            nn.init.normal_(module.weight, mean=0.0, std=0.02)

    def num_parameters(self) -> int:
        return sum(p.numel() for p in self.parameters())

    def forward(
        self,
        input_ids: torch.Tensor,
        targets: torch.Tensor | None = None,
        reward_targets: torch.Tensor | None = None,
    ) -> dict[str, torch.Tensor]:
        bsz, seq_len = input_ids.size()
        if seq_len > self.cfg.max_seq_len:
            input_ids = input_ids[:, : self.cfg.max_seq_len]
            if targets is not None:
                targets = targets[:, : self.cfg.max_seq_len]
            seq_len = self.cfg.max_seq_len

        pos = torch.arange(0, seq_len, dtype=torch.long, device=input_ids.device).unsqueeze(0)
        x = self.drop(self.tok_emb(input_ids) + self.pos_emb(pos))
        for blk in self.blocks:
            x = blk(x)
        x = self.ln_f(x)
        logits = self.lm_head(x)

        # Mean-pool non-padding hidden states for reward prediction
        non_pad = (input_ids != self.cfg.pad_id).unsqueeze(-1).float()
        pooled = (x * non_pad).sum(dim=1) / non_pad.sum(dim=1).clamp(min=1.0)
        pred_reward = self.value_head(pooled).squeeze(-1)

        out: dict[str, torch.Tensor] = {"logits": logits, "pred_reward": pred_reward}
        total_loss: torch.Tensor | None = None
        if targets is not None:
            lm_loss = F.cross_entropy(
                logits.reshape(-1, logits.size(-1)),
                targets.reshape(-1),
                ignore_index=self.cfg.pad_id,
            )
            out["lm_loss"] = lm_loss
            total_loss = lm_loss
        if reward_targets is not None:
            val_loss = F.mse_loss(pred_reward, reward_targets)
            out["value_loss"] = val_loss
            total_loss = val_loss if total_loss is None else total_loss + 0.5 * val_loss
        if total_loss is not None:
            out["loss"] = total_loss
        return out

    @torch.no_grad()
    def score_sequence(self, token_ids: list[int], device: torch.device | str = "cpu") -> dict[str, float]:
        """Compute average log-likelihood and predicted reward for a candidate AST sequence."""
        self.eval()
        ids = token_ids[: self.cfg.max_seq_len]
        if len(ids) < 2:
            return {"avg_log_prob": -10.0, "pred_reward": 0.0}
        x = torch.tensor([ids[:-1]], dtype=torch.long, device=device)
        y = torch.tensor([ids[1:]], dtype=torch.long, device=device)
        out = self.forward(x, targets=y)
        avg_log_prob = -float(out["lm_loss"].item())
        pred_reward = float(out["pred_reward"].item())
        return {"avg_log_prob": avg_log_prob, "pred_reward": pred_reward}
