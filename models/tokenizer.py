"""Formal-language AST tokenizer for Project MathGenesis (Phase 4).

Converts restricted Core Term ASTs and declarations into integer token sequences.
Contains ZERO natural-language vocabulary and ZERO pretrained tokens; symbol tokens
are registered dynamically only from the isolated Foundation and discovered DB.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Mapping, Sequence

BASE_TOKENS: list[str] = [
    "<PAD>",
    "<BOS>",
    "<EOS>",
    "<SEP>",
    "<UNK>",
    "<OP_IND>",
    "<OP_DEF>",
    "<OP_PROVE>",
    "SORT",
    "BVAR",
    "CONST",
    "APP",
    "LAM",
    "FORALL",
    "LET",
    "LVL_ZERO",
    "LVL_PARAM",
    "LVL_SUCC",
    "LVL_MAX",
    "LVL_IMAX",
    "END_LVLS",
] + [f"INT_{i}" for i in range(32)]


class ASTTokenizer:
    """Deterministic prefix-order tokenizer for Core Term ASTs."""

    def __init__(self, max_vocab_size: int = 1024) -> None:
        self.max_vocab_size = max_vocab_size
        self.token_to_id: dict[str, int] = {tok: i for i, tok in enumerate(BASE_TOKENS)}
        self.id_to_token: list[str] = list(BASE_TOKENS)

    @property
    def pad_id(self) -> int:
        return self.token_to_id["<PAD>"]

    @property
    def bos_id(self) -> int:
        return self.token_to_id["<BOS>"]

    @property
    def eos_id(self) -> int:
        return self.token_to_id["<EOS>"]

    @property
    def sep_id(self) -> int:
        return self.token_to_id["<SEP>"]

    @property
    def unk_id(self) -> int:
        return self.token_to_id["<UNK>"]

    @property
    def vocab_size(self) -> int:
        return len(self.id_to_token)

    def _intern(self, tok: str, *, allow_new: bool = True) -> int:
        idx = self.token_to_id.get(tok)
        if idx is not None:
            return idx
        if allow_new and len(self.id_to_token) < self.max_vocab_size:
            idx = len(self.id_to_token)
            self.token_to_id[tok] = idx
            self.id_to_token.append(tok)
            return idx
        return self.unk_id

    def _encode_int(self, n: int) -> int:
        if 0 <= n < 32:
            return self.token_to_id[f"INT_{n}"]
        return self.unk_id

    def _encode_level(self, level: Any, out: list[int], *, allow_new: bool) -> None:
        if isinstance(level, int):
            out.append(self._encode_int(level))
        elif isinstance(level, str):
            out.append(self.token_to_id["LVL_PARAM"])
            out.append(self._intern(f"LP:{level}", allow_new=allow_new))
        elif isinstance(level, Mapping):
            tag = level.get("tag")
            if tag == "zero":
                out.append(self.token_to_id["LVL_ZERO"])
            elif tag == "param":
                out.append(self.token_to_id["LVL_PARAM"])
                out.append(self._intern(f"LP:{level.get('name', '')}", allow_new=allow_new))
            elif tag == "succ":
                out.append(self.token_to_id["LVL_SUCC"])
                self._encode_level(level.get("inner", 0), out, allow_new=allow_new)
            elif tag == "max":
                out.append(self.token_to_id["LVL_MAX"])
                self._encode_level(level.get("lhs", 0), out, allow_new=allow_new)
                self._encode_level(level.get("rhs", 0), out, allow_new=allow_new)
            elif tag == "imax":
                out.append(self.token_to_id["LVL_IMAX"])
                self._encode_level(level.get("lhs", 0), out, allow_new=allow_new)
                self._encode_level(level.get("rhs", 0), out, allow_new=allow_new)
            else:
                out.append(self.unk_id)
        else:
            out.append(self.unk_id)

    def _encode_term_into(self, term: Mapping[str, Any], out: list[int], *, allow_new: bool) -> None:
        tag = term.get("tag")
        if tag == "sort":
            out.append(self.token_to_id["SORT"])
            self._encode_level(term.get("level", 0), out, allow_new=allow_new)
        elif tag == "bvar":
            out.append(self.token_to_id["BVAR"])
            out.append(self._encode_int(int(term.get("idx", 0))))
        elif tag == "const":
            out.append(self.token_to_id["CONST"])
            out.append(self._intern(f"C:{term.get('name', '')}", allow_new=allow_new))
            for lvl in term.get("levels", []):
                self._encode_level(lvl, out, allow_new=allow_new)
            out.append(self.token_to_id["END_LVLS"])
        elif tag == "app":
            out.append(self.token_to_id["APP"])
            self._encode_term_into(term["fn"], out, allow_new=allow_new)
            self._encode_term_into(term["arg"], out, allow_new=allow_new)
        elif tag == "lam":
            out.append(self.token_to_id["LAM"])
            self._encode_term_into(term["binderType"], out, allow_new=allow_new)
            self._encode_term_into(term["body"], out, allow_new=allow_new)
        elif tag == "forall":
            out.append(self.token_to_id["FORALL"])
            self._encode_term_into(term["binderType"], out, allow_new=allow_new)
            self._encode_term_into(term["body"], out, allow_new=allow_new)
        elif tag == "let":
            out.append(self.token_to_id["LET"])
            self._encode_term_into(term["type"], out, allow_new=allow_new)
            self._encode_term_into(term["val"], out, allow_new=allow_new)
            self._encode_term_into(term["body"], out, allow_new=allow_new)
        else:
            out.append(self.unk_id)

    def encode_term(self, term: Mapping[str, Any], *, allow_new: bool = True) -> list[int]:
        out: list[int] = [self.bos_id]
        self._encode_term_into(term, out, allow_new=allow_new)
        out.append(self.eos_id)
        return out

    def encode_declaration(
        self,
        kind: str,
        type_ast: Mapping[str, Any],
        value_ast: Mapping[str, Any] | None = None,
        *,
        allow_new: bool = True,
    ) -> list[int]:
        op_tok = {
            "inductive": "<OP_IND>",
            "def": "<OP_DEF>",
            "define": "<OP_DEF>",
            "theorem": "<OP_PROVE>",
            "prove": "<OP_PROVE>",
        }.get(kind, "<UNK>")
        out: list[int] = [self.bos_id, self.token_to_id[op_tok]]
        self._encode_term_into(type_ast, out, allow_new=allow_new)
        if value_ast is not None and isinstance(value_ast, Mapping) and "tag" in value_ast:
            out.append(self.sep_id)
            self._encode_term_into(value_ast, out, allow_new=allow_new)
        out.append(self.eos_id)
        return out

    def decode_to_tokens(self, ids: Sequence[int]) -> list[str]:
        return [
            self.id_to_token[i] if 0 <= i < len(self.id_to_token) else "<UNK>"
            for i in ids
        ]

    def save(self, path: str | Path) -> None:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(
            json.dumps(
                {"max_vocab_size": self.max_vocab_size, "id_to_token": self.id_to_token},
                indent=2,
                ensure_ascii=False,
            ),
            encoding="utf-8",
        )

    @classmethod
    def load(cls, path: str | Path) -> ASTTokenizer:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        tok = cls(max_vocab_size=int(data.get("max_vocab_size", 1024)))
        tok.id_to_token = list(data["id_to_token"])
        tok.token_to_id = {t: i for i, t in enumerate(tok.id_to_token)}
        return tok
