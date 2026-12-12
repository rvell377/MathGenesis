"""Self-supervised training and neural-guided candidate scoring for Project MathGenesis (Phase 4).

Trains a randomly-initialized MathGenesisTransformer strictly on the AI's own
kernel-verified declarations and reward logs stored in KnowledgeDB (zero external data).
"""

from __future__ import annotations

import hashlib
import json
import random
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Sequence

import torch
import torch.nn.functional as F

from engine.knowledge_db import KnowledgeDB
from models.tokenizer import ASTTokenizer
from models.transformer import MathGenesisTransformer, TransformerConfig


@dataclass
class TrainStats:
    num_samples: int
    epochs: int
    initial_loss: float
    final_loss: float
    vocab_size: int
    num_parameters: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "num_samples": self.num_samples,
            "epochs": self.epochs,
            "initial_loss": round(self.initial_loss, 5),
            "final_loss": round(self.final_loss, 5),
            "vocab_size": self.vocab_size,
            "num_parameters": self.num_parameters,
        }


def build_training_dataset(
    db: KnowledgeDB,
    tokenizer: ASTTokenizer,
    *,
    max_seq_len: int = 512,
) -> list[tuple[list[int], float]]:
    """Extract (token_ids, R_total) pairs strictly from self-discovered declarations in DB."""
    decls = db.list_declarations()
    # Fetch latest recorded reward per decl_id
    reward_map: dict[int, float] = {}
    rows = db._conn.execute(
        "SELECT decl_id, R_total FROM reward_logs ORDER BY log_id ASC"
    ).fetchall()
    for row in rows:
        reward_map[int(row["decl_id"])] = float(row["R_total"])

    samples: list[tuple[list[int], float]] = []
    for d in decls:
        ids = tokenizer.encode_declaration(
            d["kind"],
            d["type_ast"],
            d.get("value_ast"),
            allow_new=True,
        )
        if len(ids) < 3:
            continue
        ids = ids[:max_seq_len]
        r_val = reward_map.get(int(d["decl_id"]), 0.0)
        samples.append((ids, r_val))
    return samples


def _collate_batch(
    batch: Sequence[tuple[list[int], float]],
    pad_id: int,
    device: torch.device,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    max_len = max(len(ids) for ids, _ in batch)
    x_rows: list[list[int]] = []
    y_rows: list[list[int]] = []
    r_vals: list[float] = []
    for ids, r in batch:
        padded = ids + [pad_id] * (max_len - len(ids))
        x_rows.append(padded[:-1])
        y_rows.append(padded[1:])
        r_vals.append(r)
    return (
        torch.tensor(x_rows, dtype=torch.long, device=device),
        torch.tensor(y_rows, dtype=torch.long, device=device),
        torch.tensor(r_vals, dtype=torch.float32, device=device),
    )


def train_from_knowledge_db(
    db: KnowledgeDB,
    *,
    cfg: TransformerConfig | None = None,
    epochs: int = 12,
    batch_size: int = 8,
    lr: float = 3e-4,
    seed: int = 42,
    checkpoint_dir: Path | None = None,
) -> tuple[MathGenesisTransformer, ASTTokenizer, TrainStats]:
    """Train a randomly-initialized AST Transformer strictly on self-discovered DB data."""
    torch.manual_seed(seed)
    rng = random.Random(seed)
    device = torch.device("cpu")

    tokenizer = ASTTokenizer(max_vocab_size=(cfg.vocab_size if cfg is not None else 1024))
    max_seq_len = cfg.max_seq_len if cfg is not None else 512
    samples = build_training_dataset(db, tokenizer, max_seq_len=max_seq_len)
    if not samples:
        raise ValueError("KnowledgeDB contains no declarations for self-supervised training.")

    model_cfg = cfg or TransformerConfig(
        vocab_size=tokenizer.max_vocab_size,
        pad_id=tokenizer.pad_id,
    )
    model = MathGenesisTransformer(model_cfg).to(device)
    optimizer = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=0.01)

    initial_loss = 0.0
    final_loss = 0.0
    model.train()
    for ep in range(epochs):
        rng.shuffle(samples)
        ep_loss = 0.0
        n_batches = 0
        for i in range(0, len(samples), batch_size):
            batch = samples[i : i + batch_size]
            x, y, r = _collate_batch(batch, tokenizer.pad_id, device)
            optimizer.zero_grad()
            out = model(x, targets=y, reward_targets=r)
            loss = out["loss"]
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            optimizer.step()
            ep_loss += float(loss.item())
            n_batches += 1
        avg_loss = ep_loss / max(1, n_batches)
        if ep == 0:
            initial_loss = avg_loss
        final_loss = avg_loss

    stats = TrainStats(
        num_samples=len(samples),
        epochs=epochs,
        initial_loss=initial_loss,
        final_loss=final_loss,
        vocab_size=tokenizer.vocab_size,
        num_parameters=model.num_parameters(),
    )

    if checkpoint_dir is not None:
        checkpoint_dir.mkdir(parents=True, exist_ok=True)
        tokenizer.save(checkpoint_dir / "tokenizer.json")
        torch.save(
            {"config": model_cfg.to_dict(), "state_dict": model.state_dict(), "stats": stats.to_dict()},
            checkpoint_dir / "model.pt",
        )

    return model, tokenizer, stats


def rank_conjectures_with_model(
    model: MathGenesisTransformer,
    tokenizer: ASTTokenizer,
    conjecture_asts: Sequence[dict[str, Any]],
    *,
    alpha_reward: float = 0.7,
) -> list[tuple[int, float]]:
    """Score and rank candidate conjecture ASTs by combining predicted reward and log-prob."""
    scored: list[tuple[int, float]] = []
    for idx, ast in enumerate(conjecture_asts):
        ids = tokenizer.encode_term(ast, allow_new=False)
        res = model.score_sequence(ids)
        # Higher predicted reward and less negative log-prob rank higher
        score = alpha_reward * res["pred_reward"] + (1.0 - alpha_reward) * (0.1 * res["avg_log_prob"])
        scored.append((idx, score))
    scored.sort(key=lambda item: item[1], reverse=True)
    return scored


def _canonical_json_hash(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


class ReplayBuffer:
    """Deduplicated experience replay buffer of positive declarations and negative conjectures."""

    def __init__(self) -> None:
        self.positives: dict[str, tuple[str, dict[str, Any], dict[str, Any] | None, float]] = {}
        self.negatives: dict[str, dict[str, Any]] = {}

    def add_positives_from_db(self, db: KnowledgeDB) -> int:
        """Load all declarations and their latest R_total from reward_logs."""
        decls = db.list_declarations()
        reward_map: dict[int, float] = {}
        rows = db._conn.execute(
            "SELECT decl_id, R_total FROM reward_logs ORDER BY log_id ASC"
        ).fetchall()
        for row in rows:
            reward_map[int(row["decl_id"])] = float(row["R_total"])

        added = 0
        for d in decls:
            kind = str(d["kind"])
            type_ast = d["type_ast"]
            value_ast = d.get("value_ast")
            r_val = reward_map.get(int(d["decl_id"]), 0.0)
            key = _canonical_json_hash({"kind": kind, "type_ast": type_ast, "value_ast": value_ast})
            if key not in self.positives:
                added += 1
            self.positives[key] = (kind, type_ast, value_ast, r_val)
        return added

    def add_negatives(self, type_asts: Sequence[dict[str, Any]]) -> int:
        """Add refuted or failed conjecture type ASTs (target value 0.0)."""
        added = 0
        for ast in type_asts:
            key = _canonical_json_hash(ast)
            if key not in self.negatives:
                self.negatives[key] = ast
                added += 1
        return added

    def summary(self) -> dict[str, int]:
        return {
            "num_positives": len(self.positives),
            "num_negatives": len(self.negatives),
        }


def _collate_gen_batch(
    batch: Sequence[tuple[list[int], float, bool]],
    pad_id: int,
    device: torch.device,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    max_len = max(len(ids) for ids, _, _ in batch)
    x_rows: list[list[int]] = []
    y_rows: list[list[int]] = []
    r_vals: list[float] = []
    lm_flags: list[bool] = []
    for ids, r, is_lm in batch:
        padded = ids + [pad_id] * (max_len - len(ids))
        x_rows.append(padded[:-1])
        y_rows.append(padded[1:])
        r_vals.append(r)
        lm_flags.append(is_lm)
    return (
        torch.tensor(x_rows, dtype=torch.long, device=device),
        torch.tensor(y_rows, dtype=torch.long, device=device),
        torch.tensor(r_vals, dtype=torch.float32, device=device),
        torch.tensor(lm_flags, dtype=torch.bool, device=device),
    )


def train_generation(
    model: MathGenesisTransformer,
    tokenizer: ASTTokenizer,
    replay_buffer: ReplayBuffer,
    *,
    epochs: int = 6,
    batch_size: int = 8,
    lr: float = 3e-4,
    rwr_temp: float = 2.0,
    value_weight: float = 0.5,
    seed: int = 42,
) -> dict[str, Any]:
    """Warm-start train one generation using RWR LM loss on positives and value loss on positives + negatives."""
    torch.manual_seed(seed)
    rng = random.Random(seed)
    device = next(model.parameters()).device
    max_seq_len = model.cfg.max_seq_len

    # Encode positives (dynamically growing tokenizer within max_vocab_size)
    pos_lm_samples: list[tuple[list[int], float, bool]] = []
    pos_term_samples: list[tuple[list[int], float, bool]] = []
    for kind, type_ast, value_ast, reward in replay_buffer.positives.values():
        decl_ids = tokenizer.encode_declaration(kind, type_ast, value_ast, allow_new=True)
        if len(decl_ids) >= 3:
            pos_lm_samples.append((decl_ids[:max_seq_len], float(reward), True))
        term_ids = tokenizer.encode_term(type_ast, allow_new=False)
        if len(term_ids) >= 2:
            pos_term_samples.append((term_ids[:max_seq_len], float(reward), False))

    if not pos_lm_samples:
        raise ValueError("ReplayBuffer contains no positive declarations for training.")

    # Encode negatives (target value 0.0, value loss only)
    neg_samples: list[tuple[list[int], float, bool]] = []
    for type_ast in replay_buffer.negatives.values():
        term_ids = tokenizer.encode_term(type_ast, allow_new=False)
        if len(term_ids) >= 2:
            neg_samples.append((term_ids[:max_seq_len], 0.0, False))

    optimizer = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=0.01)

    initial_loss = 0.0
    final_loss = 0.0
    final_lm_loss = 0.0
    final_val_loss = 0.0
    max_negs_per_epoch = 2 * len(pos_lm_samples)

    model.train()
    for ep in range(epochs):
        if len(neg_samples) > max_negs_per_epoch:
            sampled_negs = rng.sample(neg_samples, max_negs_per_epoch)
        else:
            sampled_negs = list(neg_samples)

        epoch_items = list(pos_lm_samples) + list(pos_term_samples) + sampled_negs
        rng.shuffle(epoch_items)

        ep_loss = 0.0
        ep_lm = 0.0
        ep_val = 0.0
        n_batches = 0
        n_lm_batches = 0

        for i in range(0, len(epoch_items), batch_size):
            batch = epoch_items[i : i + batch_size]
            x, y, r, is_lm = _collate_gen_batch(batch, tokenizer.pad_id, device)

            optimizer.zero_grad()
            out = model(x)
            logits = out["logits"]
            pred_reward = out["pred_reward"]

            val_loss = F.mse_loss(pred_reward, r)

            if bool(is_lm.any()):
                pos_logits = logits[is_lm]
                pos_y = y[is_lm]
                tok_loss = F.cross_entropy(
                    pos_logits.reshape(-1, pos_logits.size(-1)),
                    pos_y.reshape(-1),
                    ignore_index=tokenizer.pad_id,
                    reduction="none",
                ).view(pos_y.size(0), pos_y.size(1))
                non_pad = (pos_y != tokenizer.pad_id).float()
                per_sample_lm = (tok_loss * non_pad).sum(dim=1) / non_pad.sum(dim=1).clamp(min=1.0)

                pos_r = r[is_lm]
                weights = torch.exp(rwr_temp * pos_r.clamp(0.0, 2.0))
                weights = weights / weights.mean().clamp(min=1e-8)
                lm_loss = (weights * per_sample_lm).mean()

                loss = lm_loss + value_weight * val_loss
                ep_lm += float(lm_loss.item())
                n_lm_batches += 1
            else:
                loss = value_weight * val_loss

            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            optimizer.step()

            ep_loss += float(loss.item())
            ep_val += float(val_loss.item())
            n_batches += 1

        avg_loss = ep_loss / max(1, n_batches)
        avg_lm = ep_lm / max(1, n_lm_batches)
        avg_val = ep_val / max(1, n_batches)
        if ep == 0:
            initial_loss = avg_loss
        final_loss = avg_loss
        final_lm_loss = avg_lm
        final_val_loss = avg_val

    return {
        "num_positives": len(pos_lm_samples),
        "num_negatives": len(neg_samples),
        "epochs": epochs,
        "initial_loss": round(initial_loss, 5),
        "final_loss": round(final_loss, 5),
        "lm_loss": round(final_lm_loss, 5),
        "value_loss": round(final_val_loss, 5),
        "vocab_size": tokenizer.vocab_size,
    }


def make_neural_scorer(
    model: MathGenesisTransformer,
    tokenizer: ASTTokenizer,
    *,
    alpha_reward: float = 0.75,
) -> Callable[[dict[str, Any]], float]:
    """Build a callable neural scorer mapping a conjecture type AST to a scalar utility score."""
    device = next(model.parameters()).device

    def scorer(type_ast: dict[str, Any]) -> float:
        ids = tokenizer.encode_term(type_ast, allow_new=False)
        res = model.score_sequence(ids, device=device)
        return float(alpha_reward * res["pred_reward"] + (1.0 - alpha_reward) * (0.1 * res["avg_log_prob"]))

    return scorer
