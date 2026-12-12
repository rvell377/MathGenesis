"""SQLite knowledge database and append-only JSONL event log for MathGenesis."""

from __future__ import annotations

import json
import sqlite3
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping, Sequence

import networkx as nx

from engine.ast_types import ast_hash, ast_size, canonical_json

_KIND_NORMALIZATION: dict[str, str] = {
    "inductive": "inductive",
    "def": "def",
    "define": "def",
    "theorem": "theorem",
    "prove": "theorem",
}

_VALID_ORIGINS: frozenset[str] = frozenset(
    {"foundation", "search", "abstraction", "llm_pilot"}
)
_VALID_RELATIONS: frozenset[str] = frozenset(
    {"type_uses", "proof_uses", "instance_of", "generalizes"}
)
_VALID_CONJ_STATUSES: frozenset[str] = frozenset(
    {"open", "proved", "refuted", "pruned"}
)

_SCHEMA_SQL = """
PRAGMA foreign_keys = ON;

CREATE TABLE IF NOT EXISTS runs (
    run_id TEXT PRIMARY KEY,
    created_at TEXT NOT NULL,
    foundation_id TEXT NOT NULL,
    classical_axioms_json TEXT NOT NULL,
    seed INTEGER NOT NULL,
    reward_weights_json TEXT NOT NULL,
    git_commit TEXT NOT NULL DEFAULT '',
    lean_version TEXT NOT NULL DEFAULT ''
);

CREATE TABLE IF NOT EXISTS declarations (
    decl_id INTEGER PRIMARY KEY AUTOINCREMENT,
    kind TEXT NOT NULL CHECK (kind IN ('inductive', 'def', 'theorem')),
    name TEXT NOT NULL UNIQUE,
    level_params_json TEXT NOT NULL,
    type_ast_json TEXT NOT NULL,
    value_ast_json TEXT,
    ast_hash TEXT NOT NULL,
    ast_size INTEGER NOT NULL,
    used_axioms_json TEXT NOT NULL,
    step_discovered INTEGER NOT NULL DEFAULT 0,
    origin TEXT NOT NULL CHECK (origin IN ('foundation', 'search', 'abstraction', 'llm_pilot'))
);

CREATE TABLE IF NOT EXISTS dependencies (
    src_decl_id INTEGER NOT NULL,
    dst_decl_id INTEGER NOT NULL,
    relation TEXT NOT NULL CHECK (relation IN ('type_uses', 'proof_uses', 'instance_of', 'generalizes')),
    PRIMARY KEY (src_decl_id, dst_decl_id, relation),
    FOREIGN KEY (src_decl_id) REFERENCES declarations(decl_id) ON DELETE CASCADE,
    FOREIGN KEY (dst_decl_id) REFERENCES declarations(decl_id) ON DELETE CASCADE
);

CREATE TABLE IF NOT EXISTS conjectures (
    conj_id INTEGER PRIMARY KEY AUTOINCREMENT,
    type_ast_json TEXT NOT NULL,
    ast_hash TEXT NOT NULL,
    status TEXT NOT NULL CHECK (status IN ('open', 'proved', 'refuted', 'pruned')),
    priority_score REAL NOT NULL DEFAULT 0.0,
    proved_by_decl_id INTEGER,
    FOREIGN KEY (proved_by_decl_id) REFERENCES declarations(decl_id) ON DELETE SET NULL
);

CREATE TABLE IF NOT EXISTS reward_logs (
    log_id INTEGER PRIMARY KEY AUTOINCREMENT,
    decl_id INTEGER NOT NULL,
    step INTEGER NOT NULL,
    N REAL NOT NULL DEFAULT 0.0,
    C REAL NOT NULL DEFAULT 0.0,
    U REAL NOT NULL DEFAULT 0.0,
    G REAL NOT NULL DEFAULT 0.0,
    F REAL NOT NULL DEFAULT 0.0,
    K REAL NOT NULL DEFAULT 0.0,
    R_total REAL NOT NULL DEFAULT 0.0,
    metadata_json TEXT NOT NULL DEFAULT '{}',
    FOREIGN KEY (decl_id) REFERENCES declarations(decl_id) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_declarations_hash ON declarations(ast_hash);
CREATE INDEX IF NOT EXISTS idx_declarations_kind ON declarations(kind);
CREATE INDEX IF NOT EXISTS idx_conjectures_status ON conjectures(status);
CREATE INDEX IF NOT EXISTS idx_conjectures_hash ON conjectures(ast_hash);
CREATE INDEX IF NOT EXISTS idx_reward_logs_decl ON reward_logs(decl_id);
"""


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).isoformat()


class KnowledgeDB:
    """SQLite-backed knowledge database with append-only ``events.jsonl`` logging."""

    def __init__(
        self,
        db_path: str | Path,
        events_path: str | Path | None = None,
    ) -> None:
        self.db_path = Path(db_path)
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self.events_path = (
            Path(events_path)
            if events_path is not None
            else self.db_path.parent / "events.jsonl"
        )
        self.events_path.parent.mkdir(parents=True, exist_ok=True)

        self._conn = sqlite3.connect(str(self.db_path))
        self._conn.row_factory = sqlite3.Row
        self._conn.executescript(_SCHEMA_SQL)
        self._conn.commit()

    def close(self) -> None:
        self._conn.close()

    def __enter__(self) -> KnowledgeDB:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    # ------------------------------------------------------------------
    # Event logging (append-only JSONL)
    # ------------------------------------------------------------------

    def log_event(
        self,
        event_type: str,
        payload: Mapping[str, Any] | None = None,
        *,
        step: int | None = None,
    ) -> dict[str, Any]:
        record: dict[str, Any] = {
            "timestamp": _utc_now_iso(),
            "event_type": event_type,
            "step": step,
            "payload": dict(payload) if payload is not None else {},
        }
        line = json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        with self.events_path.open("a", encoding="utf-8") as fh:
            fh.write(line + "\n")
        return record

    # ------------------------------------------------------------------
    # Runs
    # ------------------------------------------------------------------

    def create_run(
        self,
        run_id: str,
        foundation_id: str,
        *,
        classical_axioms: Sequence[str] | None = None,
        seed: int = 0,
        reward_weights: Mapping[str, Any] | None = None,
        git_commit: str = "",
        lean_version: str = "",
    ) -> str:
        created_at = _utc_now_iso()
        axioms_json = canonical_json(list(classical_axioms) if classical_axioms else [])
        weights_json = canonical_json(dict(reward_weights) if reward_weights else {})
        with self._conn:
            self._conn.execute(
                """
                INSERT INTO runs (
                    run_id, created_at, foundation_id, classical_axioms_json,
                    seed, reward_weights_json, git_commit, lean_version
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    run_id,
                    created_at,
                    foundation_id,
                    axioms_json,
                    int(seed),
                    weights_json,
                    git_commit,
                    lean_version,
                ),
            )
        self.log_event(
            "run_created",
            {
                "run_id": run_id,
                "foundation_id": foundation_id,
                "classical_axioms": list(classical_axioms) if classical_axioms else [],
                "seed": int(seed),
                "git_commit": git_commit,
                "lean_version": lean_version,
            },
        )
        return run_id

    # ------------------------------------------------------------------
    # Declarations & dependencies
    # ------------------------------------------------------------------

    def record_declaration(
        self,
        kind: str,
        name: str,
        type_ast: Mapping[str, Any],
        *,
        value_ast: Mapping[str, Any] | None = None,
        level_params: Sequence[str] | None = None,
        used_axioms: Sequence[str] | None = None,
        step_discovered: int = 0,
        origin: str = "search",
        dependencies: Sequence[tuple[str | int, str]] | None = None,
        ast_hash_override: str | None = None,
        ast_size_override: int | None = None,
    ) -> int:
        norm_kind = _KIND_NORMALIZATION.get(kind)
        if norm_kind is None:
            raise ValueError(f"Invalid declaration kind: {kind!r}")
        if origin not in _VALID_ORIGINS:
            raise ValueError(f"Invalid declaration origin: {origin!r}")

        lparams_list = list(level_params) if level_params else []
        axioms_list = sorted(set(used_axioms)) if used_axioms else []

        type_json = canonical_json(type_ast)
        value_json = canonical_json(value_ast) if value_ast is not None else None

        if ast_hash_override is not None:
            computed_hash = ast_hash_override
        else:
            hash_payload: dict[str, Any] = {
                "kind": norm_kind,
                "levelParams": lparams_list,
                "type": type_ast,
            }
            if value_ast is not None:
                hash_payload["value"] = value_ast
            computed_hash = ast_hash(hash_payload)

        if ast_size_override is not None:
            computed_size = int(ast_size_override)
        else:
            computed_size = ast_size(type_ast)
            if value_ast is not None:
                if "tag" in value_ast or "op" in value_ast:
                    computed_size += ast_size(value_ast)
                elif "ctors" in value_ast and isinstance(value_ast["ctors"], list):
                    for c in value_ast["ctors"]:
                        if isinstance(c, Mapping) and "type" in c:
                            computed_size += ast_size(c["type"])

        with self._conn:
            cur = self._conn.execute(
                """
                INSERT INTO declarations (
                    kind, name, level_params_json, type_ast_json, value_ast_json,
                    ast_hash, ast_size, used_axioms_json, step_discovered, origin
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    norm_kind,
                    name,
                    canonical_json(lparams_list),
                    type_json,
                    value_json,
                    computed_hash,
                    computed_size,
                    canonical_json(axioms_list),
                    int(step_discovered),
                    origin,
                ),
            )
            decl_id = int(cur.lastrowid)

            if dependencies:
                for target, relation in dependencies:
                    if relation not in _VALID_RELATIONS:
                        raise ValueError(f"Invalid dependency relation: {relation!r}")
                    if isinstance(target, int):
                        dst_id = target
                    else:
                        row = self._conn.execute(
                            "SELECT decl_id FROM declarations WHERE name = ?",
                            (target,),
                        ).fetchone()
                        if row is None:
                            continue
                        dst_id = int(row["decl_id"])
                    if dst_id == decl_id:
                        continue
                    self._conn.execute(
                        """
                        INSERT OR IGNORE INTO dependencies (src_decl_id, dst_decl_id, relation)
                        VALUES (?, ?, ?)
                        """,
                        (decl_id, dst_id, relation),
                    )

        self.log_event(
            "declaration_recorded",
            {
                "decl_id": decl_id,
                "kind": norm_kind,
                "name": name,
                "ast_hash": computed_hash,
                "ast_size": computed_size,
                "used_axioms": axioms_list,
                "origin": origin,
            },
            step=step_discovered,
        )
        return decl_id

    def add_dependency(self, src_decl_id: int, dst_decl_id: int, relation: str) -> None:
        if relation not in _VALID_RELATIONS:
            raise ValueError(f"Invalid dependency relation: {relation!r}")
        with self._conn:
            self._conn.execute(
                """
                INSERT OR IGNORE INTO dependencies (src_decl_id, dst_decl_id, relation)
                VALUES (?, ?, ?)
                """,
                (int(src_decl_id), int(dst_decl_id), relation),
            )

    @staticmethod
    def _row_to_decl(row: sqlite3.Row) -> dict[str, Any]:
        return {
            "decl_id": row["decl_id"],
            "kind": row["kind"],
            "name": row["name"],
            "level_params": json.loads(row["level_params_json"]),
            "type_ast": json.loads(row["type_ast_json"]),
            "value_ast": json.loads(row["value_ast_json"]) if row["value_ast_json"] is not None else None,
            "ast_hash": row["ast_hash"],
            "ast_size": row["ast_size"],
            "used_axioms": json.loads(row["used_axioms_json"]),
            "step_discovered": row["step_discovered"],
            "origin": row["origin"],
        }

    def get_declaration(self, name: str) -> dict[str, Any] | None:
        row = self._conn.execute(
            "SELECT * FROM declarations WHERE name = ?", (name,)
        ).fetchone()
        return self._row_to_decl(row) if row is not None else None

    def list_declarations(
        self,
        *,
        kind: str | None = None,
        origin: str | None = None,
        limit: int | None = None,
    ) -> list[dict[str, Any]]:
        clauses: list[str] = []
        params: list[Any] = []
        if kind is not None:
            norm_kind = _KIND_NORMALIZATION.get(kind, kind)
            clauses.append("kind = ?")
            params.append(norm_kind)
        if origin is not None:
            clauses.append("origin = ?")
            params.append(origin)

        sql = "SELECT * FROM declarations"
        if clauses:
            sql += " WHERE " + " AND ".join(clauses)
        sql += " ORDER BY decl_id ASC"
        if limit is not None:
            sql += " LIMIT ?"
            params.append(int(limit))

        rows = self._conn.execute(sql, params).fetchall()
        return [self._row_to_decl(r) for r in rows]

    # ------------------------------------------------------------------
    # Conjectures
    # ------------------------------------------------------------------

    def record_conjecture(
        self,
        type_ast: Mapping[str, Any],
        *,
        status: str = "open",
        priority_score: float = 0.0,
        proved_by_decl_id: int | None = None,
        step: int | None = None,
    ) -> int:
        if status not in _VALID_CONJ_STATUSES:
            raise ValueError(f"Invalid conjecture status: {status!r}")
        type_json = canonical_json(type_ast)
        c_hash = ast_hash(type_ast)
        with self._conn:
            cur = self._conn.execute(
                """
                INSERT INTO conjectures (
                    type_ast_json, ast_hash, status, priority_score, proved_by_decl_id
                ) VALUES (?, ?, ?, ?, ?)
                """,
                (type_json, c_hash, status, float(priority_score), proved_by_decl_id),
            )
            conj_id = int(cur.lastrowid)
        self.log_event(
            "conjecture_recorded",
            {
                "conj_id": conj_id,
                "ast_hash": c_hash,
                "status": status,
                "priority_score": float(priority_score),
            },
            step=step,
        )
        return conj_id

    def update_conjecture_status(
        self,
        conj_id: int,
        status: str,
        *,
        proved_by_decl_id: int | None = None,
        priority_score: float | None = None,
        step: int | None = None,
    ) -> None:
        if status not in _VALID_CONJ_STATUSES:
            raise ValueError(f"Invalid conjecture status: {status!r}")
        with self._conn:
            if priority_score is not None:
                self._conn.execute(
                    """
                    UPDATE conjectures
                    SET status = ?, proved_by_decl_id = ?, priority_score = ?
                    WHERE conj_id = ?
                    """,
                    (status, proved_by_decl_id, float(priority_score), int(conj_id)),
                )
            else:
                self._conn.execute(
                    """
                    UPDATE conjectures
                    SET status = ?, proved_by_decl_id = ?
                    WHERE conj_id = ?
                    """,
                    (status, proved_by_decl_id, int(conj_id)),
                )
        self.log_event(
            "conjecture_updated",
            {
                "conj_id": int(conj_id),
                "status": status,
                "proved_by_decl_id": proved_by_decl_id,
            },
            step=step,
        )

    # ------------------------------------------------------------------
    # Reward logs
    # ------------------------------------------------------------------

    def record_reward(
        self,
        decl_id: int,
        step: int,
        *,
        N: float = 0.0,
        C: float = 0.0,
        U: float = 0.0,
        G: float = 0.0,
        F: float = 0.0,
        K: float = 0.0,
        R_total: float = 0.0,
        metadata: Mapping[str, Any] | None = None,
    ) -> int:
        meta_json = canonical_json(dict(metadata) if metadata else {})
        with self._conn:
            cur = self._conn.execute(
                """
                INSERT INTO reward_logs (
                    decl_id, step, N, C, U, G, F, K, R_total, metadata_json
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    int(decl_id),
                    int(step),
                    float(N),
                    float(C),
                    float(U),
                    float(G),
                    float(F),
                    float(K),
                    float(R_total),
                    meta_json,
                ),
            )
            log_id = int(cur.lastrowid)
        self.log_event(
            "reward_recorded",
            {
                "log_id": log_id,
                "decl_id": int(decl_id),
                "N": float(N),
                "C": float(C),
                "U": float(U),
                "G": float(G),
                "F": float(F),
                "K": float(K),
                "R_total": float(R_total),
            },
            step=step,
        )
        return log_id

    # ------------------------------------------------------------------
    # Dependency graph
    # ------------------------------------------------------------------

    def get_dependency_graph(self) -> nx.DiGraph:
        """Build a NetworkX directed graph of declarations and their dependencies.

        Nodes are keyed by declaration ``name`` with attributes ``decl_id``, ``kind``,
        ``origin``, ``ast_size``, and ``ast_hash``. Directed edges ``src -> dst`` carry
        a ``relations`` set and primary ``relation`` string.
        """
        graph = nx.DiGraph()
        id_to_name: dict[int, str] = {}

        for row in self._conn.execute(
            "SELECT decl_id, name, kind, origin, ast_size, ast_hash FROM declarations"
        ):
            decl_id = int(row["decl_id"])
            name = str(row["name"])
            id_to_name[decl_id] = name
            graph.add_node(
                name,
                decl_id=decl_id,
                kind=row["kind"],
                origin=row["origin"],
                ast_size=int(row["ast_size"]),
                ast_hash=row["ast_hash"],
            )

        for row in self._conn.execute(
            "SELECT src_decl_id, dst_decl_id, relation FROM dependencies"
        ):
            src_name = id_to_name.get(int(row["src_decl_id"]))
            dst_name = id_to_name.get(int(row["dst_decl_id"]))
            if src_name is None or dst_name is None:
                continue
            rel = str(row["relation"])
            if graph.has_edge(src_name, dst_name):
                graph[src_name][dst_name]["relations"].add(rel)
            else:
                graph.add_edge(src_name, dst_name, relation=rel, relations={rel})

        return graph
