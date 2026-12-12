"""Schema-free grammar conjecture generator and dependency-anchored search engine.

Generates broad equational candidate pools over discovered ``Nat`` operations
without any hardcoded human algebraic law names (no assoc/comm/distrib templates),
combining:
  - Stream A (~50%): Pure depth-0/1/2 typed grammar pairs over local op signatures.
  - Stream B (~25%): Dependency-anchored context extensions of proved theorems.
  - Stream C (~25%): Same-arity operator-swap analogy candidates from proved theorems.
"""

from __future__ import annotations

import json
import random
from itertools import product
from typing import Any, Callable, Sequence

from engine.abstraction import is_trivial_corollary_law
from engine.ast_types import (
    Term,
    app,
    apps,
    ast_hash,
    ast_size,
    bvar,
    const,
    shift_bvars,
)
from engine.kernel_client import KernelClient
from engine.knowledge_db import KnowledgeDB
from engine.search import (
    SUCC,
    SUCC_NAME,
    ZERO,
    DefinitionSynthesizer,
    DiscoveredDef,
    EquationalLemma,
    ProofSearcher,
    _max_numbered_index,
    _reconstruct_discovered_def,
    _term_key,
    eq_nat,
    extract_consts,
    extract_free_bvars,
    forall_nats,
    nat_numeral,
    parse_nat_equality,
    subst_bvar,
    subst_bvars,
)


def _replace_const(term: Term, old_name: str, new_name: str) -> Term:
    """Recursively replace constant ``old_name`` with ``new_name``."""
    tag = term["tag"]
    if tag == "const":
        if term["name"] == old_name:
            return {"tag": "const", "name": new_name, "levels": list(term.get("levels", []))}
        return dict(term)
    if tag in ("bvar", "sort"):
        return dict(term)
    if tag == "app":
        return {
            "tag": "app",
            "fn": _replace_const(term["fn"], old_name, new_name),
            "arg": _replace_const(term["arg"], old_name, new_name),
        }
    if tag in ("lam", "forall"):
        out = dict(term)
        out["binderType"] = _replace_const(term["binderType"], old_name, new_name)
        out["body"] = _replace_const(term["body"], old_name, new_name)
        return out
    if tag == "let":
        out = dict(term)
        out["type"] = _replace_const(term["type"], old_name, new_name)
        out["val"] = _replace_const(term["val"], old_name, new_name)
        out["body"] = _replace_const(term["body"], old_name, new_name)
        return out
    return dict(term)


def _has_discovered_op(lhs: Term, rhs: Term) -> bool:
    """Return True if at least one ``MG.D.*`` constant occurs in ``lhs`` or ``rhs``."""
    return any(c.startswith("MG.D.") for c in (extract_consts(lhs) | extract_consts(rhs)))


def _dedup_terms(terms: Sequence[Term]) -> list[Term]:
    seen: set[str] = set()
    out: list[Term] = []
    for t in terms:
        k = _term_key(t)
        if k not in seen:
            seen.add(k)
            out.append(t)
    return out


class GrammarConjectureGenerator:
    """Schema-free equational conjecture generator with fast counterexample filtering."""

    def __init__(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        rng: random.Random | None = None,
        step_counter: list[int] | None = None,
    ) -> None:
        self.client = client
        self.db = db
        self.rng = rng if rng is not None else random.Random(42)
        self._step = step_counter if step_counter is not None else [0]
        self._test_nums: list[Term] = [nat_numeral(i) for i in (0, 1, 2)]

    def _next_step(self) -> int:
        self._step[0] += 1
        return self._step[0]

    def _has_counterexample(self, num_vars: int, lhs: Term, rhs: Term) -> bool:
        """Fast counterexample filter via ``KernelClient.is_def_eq`` on ``{0, 1, 2}^k``."""
        if num_vars == 0:
            res = self.client.is_def_eq(lhs, rhs)
            return not (res.get("ok") and res.get("is_def_eq"))

        if num_vars == 1:
            tuples = [(1,), (2,), (0,)]
        elif num_vars == 2:
            tuples = [(1, 2), (2, 1), (2, 2), (1, 1), (0, 1), (1, 0), (0, 2), (2, 0), (0, 0)]
        else:
            priority = [
                (1, 2, 1),
                (2, 1, 2),
                (1, 1, 2),
                (2, 2, 1),
                (0, 1, 2),
                (1, 0, 2),
                (1, 2, 0),
            ]
            seen = set(priority)
            rest = [t for t in product((0, 1, 2), repeat=num_vars) if t not in seen]
            tuples = priority + rest

        for vals in tuples:
            mapping = {num_vars - 1 - i: self._test_nums[v] for i, v in enumerate(vals)}
            res = self.client.is_def_eq(subst_bvars(lhs, mapping), subst_bvars(rhs, mapping))
            if not (res.get("ok") and res.get("is_def_eq")):
                return True
        return False

    def _load_proved_equations(self) -> list[tuple[int, Term, Term]]:
        """Load proved equational theorems (excluding ``MG.H.*``) from ``KnowledgeDB``."""
        out: list[tuple[int, Term, Term]] = []
        for row in self.db.list_declarations(kind="theorem"):
            if str(row["name"]).startswith("MG.H."):
                continue
            parsed = parse_nat_equality(row["type_ast"])
            if parsed is not None:
                out.append(parsed)
        return out

    # ------------------------------------------------------------------
    # Stream A: Pure depth-0/1/2 typed grammar pairs
    # ------------------------------------------------------------------

    def _build_local_terms(
        self,
        k: int,
        sig_unary: Sequence[Term],
        sig_binary: Sequence[Term],
        *,
        max_d2: int = 48,
    ) -> tuple[list[Term], list[Term], list[Term]]:
        """Build well-typed ``Nat`` expression pools of depth 0, 1, and 2."""
        vars_k = [bvar(k - 1 - i) for i in range(k)]
        d0: list[Term] = list(vars_k) + ([ZERO] if k <= 2 else [])

        d1_raw: list[Term] = []
        for u in sig_unary:
            for a in d0:
                d1_raw.append(app(u, a))
        for f in sig_binary:
            for a in d0:
                for b in d0:
                    d1_raw.append(apps(f, a, b))
        d1 = _dedup_terms(d1_raw)

        d2_unary: list[Term] = []
        for u in sig_unary:
            for t1 in d1:
                cand = app(u, t1)
                if ast_size(cand) <= 13:
                    d2_unary.append(cand)

        d2_bin_mixed: list[Term] = []
        for f in sig_binary:
            for t1 in d1:
                for a in d0:
                    c1 = apps(f, t1, a)
                    if ast_size(c1) <= 13:
                        d2_bin_mixed.append(c1)
                    c2 = apps(f, a, t1)
                    if ast_size(c2) <= 13:
                        d2_bin_mixed.append(c2)

        d2_bin_both: list[Term] = []
        if sig_binary and d1:
            d1_sample = d1 if len(d1) <= 14 else self.rng.sample(d1, 14)
            req_vars = set(range(k))
            for f in sig_binary:
                for t1 in d1_sample:
                    v1 = extract_free_bvars(t1)
                    for t2 in d1_sample:
                        if (v1 | extract_free_bvars(t2)) != req_vars:
                            continue
                        cand = apps(f, t1, t2)
                        if ast_size(cand) <= 15:
                            d2_bin_both.append(cand)

        d2_all = _dedup_terms(d2_unary + d2_bin_mixed + d2_bin_both)
        if len(d2_all) > max_d2:
            d2_all = self.rng.sample(d2_all, max_d2)
        return d0, d1, d2_all

    def _stream_a_candidates(
        self,
        unary_defs: Sequence[DiscoveredDef],
        binary_defs: Sequence[DiscoveredDef],
        quota: int,
    ) -> list[tuple[str, int, Term, Term]]:
        """Stream A: Pure typed grammar pairs sampled across local op signatures."""
        if quota <= 0 or (not unary_defs and not binary_defs):
            return []

        signatures: list[tuple[list[Term], list[Term]]] = []
        for u in unary_defs:
            signatures.append(([const(u.name), SUCC], []))
        for f in binary_defs:
            signatures.append(([SUCC], [const(f.name)]))
        for u in unary_defs:
            for f in binary_defs:
                signatures.append(([const(u.name), SUCC], [const(f.name)]))
        for i, f in enumerate(binary_defs):
            for g in binary_defs[i + 1 :]:
                signatures.append(([SUCC], [const(f.name), const(g.name)]))

        self.rng.shuffle(signatures)
        buckets: list[list[tuple[int, Term, Term]]] = []

        for sig_u, sig_b in signatures:
            arities = (1,) if not sig_b else (1, 2, 3)
            for k in arities:
                d0, d1, d2 = self._build_local_terms(k, sig_u, sig_b)
                lhs_pool = d1 + d2
                rhs_pool = d0 + d1 + d2
                if not lhs_pool or not rhs_pool:
                    continue
                req_vars = set(range(k))
                lhs_meta = [(t, _term_key(t), extract_free_bvars(t), ast_size(t)) for t in lhs_pool]
                rhs_meta = [(t, _term_key(t), extract_free_bvars(t), ast_size(t)) for t in rhs_pool]

                pair_list: list[tuple[int, Term, Term]] = []
                # Bounded sampling per (signature, arity) bucket to avoid O(N^2) blowup
                max_pairs_bucket = 40
                attempts = min(len(lhs_meta) * len(rhs_meta), 240)
                for _ in range(attempts):
                    if len(pair_list) >= max_pairs_bucket:
                        break
                    lt, lk, lv, ls = self.rng.choice(lhs_meta)
                    rt, rk, rv, rs = self.rng.choice(rhs_meta)
                    if lk == rk or (lv | rv) != req_vars or abs(ls - rs) > 6:
                        continue
                    if not _has_discovered_op(lt, rt):
                        continue
                    pair_list.append((k, lt, rt))

                if pair_list:
                    buckets.append(pair_list)

        # Round-robin across buckets so every op signature and arity is fairly represented
        out: list[tuple[str, int, Term, Term]] = []
        idx = 0
        while buckets and len(out) < quota * 3:
            b = buckets[idx % len(buckets)]
            if b:
                k, lt, rt = b.pop()
                out.append(("grammar", k, lt, rt))
                idx += 1
            else:
                buckets.pop(idx % len(buckets))
        return out

    # ------------------------------------------------------------------
    # Stream B: Dependency-anchored context extensions
    # ------------------------------------------------------------------

    def _stream_b_candidates(
        self,
        proved_eqs: Sequence[tuple[int, Term, Term]],
        unary_defs: Sequence[DiscoveredDef],
        binary_defs: Sequence[DiscoveredDef],
    ) -> list[tuple[str, int, Term, Term]]:
        """Stream B: Wrap or instantiate already-proved theorems to foster lemma reuse."""
        if not proved_eqs:
            return []

        unary_ops = [SUCC] + [const(u.name) for u in unary_defs]
        binary_ops = [const(f.name) for f in binary_defs]
        raw: list[tuple[str, int, Term, Term]] = []

        for num_vars, lhs, rhs in proved_eqs:
            if ast_size(lhs) > 12 or ast_size(rhs) > 12:
                continue
            # 1. Outer unary context wrap: u(lhs) = u(rhs)
            for u in unary_ops:
                raw.append(("context_ext", num_vars, app(u, lhs), app(u, rhs)))
            # 2. Outer binary context wrap with existing variable
            for f in binary_ops:
                for vi in range(num_vars):
                    v = bvar(vi)
                    raw.append(("context_ext", num_vars, apps(f, lhs, v), apps(f, rhs, v)))
                    raw.append(("context_ext", num_vars, apps(f, v, lhs), apps(f, v, rhs)))
            # 3. Outer binary context wrap with fresh variable (up to arity 3)
            if num_vars < 3:
                lhs1 = shift_bvars(lhs, 1, 0)
                rhs1 = shift_bvars(rhs, 1, 0)
                z = bvar(0)
                for f in binary_ops:
                    raw.append(("context_ext", num_vars + 1, apps(f, lhs1, z), apps(f, rhs1, z)))
                    raw.append(("context_ext", num_vars + 1, apps(f, z, lhs1), apps(f, z, rhs1)))
            # 4. Variable substitution: x_i := u(x_i)
            for vi in range(num_vars):
                for u in unary_ops:
                    rep = app(u, bvar(vi))
                    raw.append(
                        ("context_ext", num_vars, subst_bvar(lhs, vi, rep), subst_bvar(rhs, vi, rep))
                    )

        self.rng.shuffle(raw)
        return raw

    # ------------------------------------------------------------------
    # Stream C: Operator-swap analogy candidates
    # ------------------------------------------------------------------

    def _stream_c_candidates(
        self,
        proved_eqs: Sequence[tuple[int, Term, Term]],
        unary_defs: Sequence[DiscoveredDef],
        binary_defs: Sequence[DiscoveredDef],
    ) -> list[tuple[str, int, Term, Term]]:
        """Stream C: Swap one operator constant in a proved theorem with a same-arity op."""
        if not proved_eqs:
            return []

        unary_pool = [SUCC_NAME] + [u.name for u in unary_defs]
        binary_pool = [f.name for f in binary_defs]
        unary_set = set(unary_pool)
        binary_set = set(binary_pool)
        raw: list[tuple[str, int, Term, Term]] = []

        for num_vars, lhs, rhs in proved_eqs:
            consts = extract_consts(lhs) | extract_consts(rhs)
            for c_name in sorted(consts):
                if c_name in unary_set:
                    for other in unary_pool:
                        if other == c_name:
                            continue
                        nl = _replace_const(lhs, c_name, other)
                        nr = _replace_const(rhs, c_name, other)
                        if _has_discovered_op(nl, nr):
                            raw.append(("analogy", num_vars, nl, nr))
                elif c_name in binary_set:
                    for other in binary_pool:
                        if other == c_name:
                            continue
                        nl = _replace_const(lhs, c_name, other)
                        nr = _replace_const(rhs, c_name, other)
                        if _has_discovered_op(nl, nr):
                            raw.append(("analogy", num_vars, nl, nr))

        self.rng.shuffle(raw)
        return raw

    # ------------------------------------------------------------------
    # Public generation + counterexample filtering
    # ------------------------------------------------------------------

    def generate(
        self,
        defs: Sequence[DiscoveredDef],
        *,
        max_new_conjectures: int = 180,
        existing_hashes: set[str] | None = None,
    ) -> list[dict[str, Any]]:
        """Generate up to ``max_new_conjectures`` unique candidates and filter counterexamples."""
        unary_defs = [d for d in defs if d.arity == 1]
        binary_defs = [d for d in defs if d.arity == 2]
        proved_eqs = self._load_proved_equations()

        seen_hashes: set[str] = set(existing_hashes) if existing_hashes is not None else set()
        selected_raw: list[tuple[str, int, Term, Term, Term, str]] = []

        def _accept_stream(items: Sequence[tuple[str, int, Term, Term]], limit: int) -> int:
            added = 0
            for stream, k, lhs, rhs in items:
                if added >= limit or len(selected_raw) >= max_new_conjectures:
                    break
                if _term_key(lhs) == _term_key(rhs):
                    continue
                if ast_size(lhs) > 16 or ast_size(rhs) > 16:
                    continue
                if k > 0 and (extract_free_bvars(lhs) | extract_free_bvars(rhs)) != set(range(k)):
                    continue
                type_ast = forall_nats(k, eq_nat(lhs, rhs))
                if is_trivial_corollary_law(type_ast):
                    continue
                c_hash = ast_hash(type_ast)
                sym_hash = ast_hash(forall_nats(k, eq_nat(rhs, lhs)))
                if c_hash in seen_hashes or sym_hash in seen_hashes:
                    continue
                seen_hashes.add(c_hash)
                seen_hashes.add(sym_hash)
                selected_raw.append((stream, k, lhs, rhs, type_ast, c_hash))
                added += 1
            return added

        quota_b = max_new_conjectures // 4
        quota_c = max_new_conjectures // 4
        _accept_stream(self._stream_b_candidates(proved_eqs, unary_defs, binary_defs), quota_b)
        _accept_stream(self._stream_c_candidates(proved_eqs, unary_defs, binary_defs), quota_c)

        remaining_for_a = max_new_conjectures - len(selected_raw)
        if remaining_for_a > 0:
            stream_a = self._stream_a_candidates(unary_defs, binary_defs, remaining_for_a)
            _accept_stream(stream_a, remaining_for_a)

        results: list[dict[str, Any]] = []
        for stream, k, lhs, rhs, type_ast, c_hash in selected_raw:
            is_refuted = self._has_counterexample(k, lhs, rhs)
            status = "refuted" if is_refuted else "open"
            conj_id = self.db.record_conjecture(
                type_ast,
                status=status,
                priority_score=0.5,
                step=self._next_step(),
            )
            results.append(
                {
                    "conj_id": conj_id,
                    "stream": stream,
                    "num_vars": k,
                    "lhs": lhs,
                    "rhs": rhs,
                    "type_ast": type_ast,
                    "ast_hash": c_hash,
                    "status": status,
                    "priority_score": 0.5,
                }
            )

        return results


class GrammarSearchEngine:
    """Orchestrates budget-scarce, schema-free multi-generation discovery on Foundation-2."""

    def run_generation_step(
        self,
        client: KernelClient,
        db: KnowledgeDB,
        *,
        generation: int = 0,
        seed: int = 42,
        max_total_defs: int = 10,
        new_defs_budget: int = 3,
        max_new_conjectures: int = 180,
        max_proof_attempts: int = 6,
        conjecture_scorer: Callable[[Term], float] | None = None,
        epsilon: float = 0.15,
        step_offset: int = 0,
        random_mode: bool = False,
        attempted_hashes: set[str] | None = None,
    ) -> dict[str, Any]:
        """Run one schema-free generation step with strict proof-attempt budget."""
        gen_rng = random.Random(seed + generation * 1009)
        step_counter = [step_offset]

        # 1. Reconstruct existing definitions and theorems from DB
        existing_def_rows = db.list_declarations(kind="def")
        existing_defs: list[DiscoveredDef] = []
        for row in existing_def_rows:
            reconstructed = _reconstruct_discovered_def(row)
            if reconstructed is not None:
                existing_defs.append(reconstructed)

        existing_thm_rows = db.list_declarations(kind="theorem")
        max_def_idx = _max_numbered_index([str(r["name"]) for r in existing_def_rows], "MG.D.")
        max_thm_idx = _max_numbered_index([str(r["name"]) for r in existing_thm_rows], "MG.T.")

        # Ensure equational helpers (MG.H.*) exist in kernel & DB
        helper_searcher = ProofSearcher(client, db, defs=existing_defs, step_counter=step_counter)
        helper_searcher.ensure_helpers()

        # 2. Synthesize up to new_defs_budget novel definitions
        synthesizer = DefinitionSynthesizer(client, db, rng=gen_rng, step_counter=step_counter)
        synthesizer._def_idx = max_def_idx
        new_defs = synthesizer.synthesize_incremental(
            existing_defs,
            max_new_defs=new_defs_budget,
            max_total_defs=max_total_defs,
        )
        all_defs = existing_defs + new_defs

        # 3. Run GrammarConjectureGenerator and filter counterexamples
        existing_conj_hashes: set[str] = {
            str(r["ast_hash"])
            for r in db._conn.execute("SELECT ast_hash FROM conjectures").fetchall()
        }
        conj_gen = GrammarConjectureGenerator(client, db, rng=gen_rng, step_counter=step_counter)
        new_conjectures = conj_gen.generate(
            all_defs,
            max_new_conjectures=max_new_conjectures,
            existing_hashes=existing_conj_hashes,
        )
        candidate_pool_size = len(new_conjectures)
        surviving_pool_size = sum(1 for c in new_conjectures if c.get("status") == "open")
        refuted_conjecture_asts: list[Term] = [
            c["type_ast"] for c in new_conjectures if c.get("status") == "refuted"
        ]

        # 4. Load all open conjectures from DB
        open_rows = db._conn.execute(
            "SELECT conj_id, type_ast_json, ast_hash, status, priority_score "
            "FROM conjectures WHERE status = 'open' ORDER BY conj_id ASC"
        ).fetchall()
        open_conjectures: list[dict[str, Any]] = []
        for row in open_rows:
            c_hash = str(row["ast_hash"])
            if attempted_hashes is not None and c_hash in attempted_hashes:
                continue
            type_ast = json.loads(row["type_ast_json"])
            parsed = parse_nat_equality(type_ast)
            if parsed is None:
                continue
            num_vars, lhs, rhs = parsed
            open_conjectures.append(
                {
                    "conj_id": int(row["conj_id"]),
                    "type_ast": type_ast,
                    "ast_hash": c_hash,
                    "status": "open",
                    "priority_score": float(row["priority_score"]),
                    "num_vars": num_vars,
                    "lhs": lhs,
                    "rhs": rhs,
                }
            )

        # 5. Select strictly up to max_proof_attempts open conjectures
        budget = max(0, int(max_proof_attempts))
        selected: list[dict[str, Any]] = []
        if budget > 0 and open_conjectures:
            select_rng = random.Random(seed + generation * 1009 + 17)
            if random_mode:
                selected = select_rng.sample(open_conjectures, min(budget, len(open_conjectures)))
            elif conjecture_scorer is not None:
                scored = [
                    (float(conjecture_scorer(c["type_ast"])), idx, c)
                    for idx, c in enumerate(open_conjectures)
                ]
                scored.sort(key=lambda item: (-item[0], item[1]))
                pool = list(scored)
                for _ in range(min(budget, len(pool))):
                    if epsilon > 0.0 and select_rng.random() < epsilon:
                        chosen = pool.pop(select_rng.randrange(len(pool)))
                    else:
                        chosen = pool.pop(0)
                    selected.append(chosen[2])
            else:
                selected = open_conjectures[:budget]

        # 6. Attempt proofs via ProofSearcher reusing all proved theorems in DB
        searcher = ProofSearcher(client, db, defs=all_defs, step_counter=step_counter)
        searcher._thm_idx = max_thm_idx
        for thm in existing_thm_rows:
            thm_name = str(thm["name"])
            if thm_name.startswith("MG.H."):
                continue
            parsed = parse_nat_equality(thm["type_ast"])
            if parsed is None:
                continue
            num_vars, lhs, rhs = parsed
            searcher.register_lemma(
                EquationalLemma(
                    name=thm_name,
                    num_vars=num_vars,
                    lhs=lhs,
                    rhs=rhs,
                    type_ast=thm["type_ast"],
                    decl_id=int(thm["decl_id"]),
                )
            )

        proved_theorems = searcher.prove_conjectures(selected, max_passes=3) if selected else []
        proof_attempts = len(selected)
        proof_hits = len(proved_theorems)
        hit_rate = float(proof_hits / proof_attempts) if proof_attempts > 0 else 0.0
        failed_conjecture_asts: list[Term] = [
            c["type_ast"] for c in selected if c.get("status") != "proved"
        ]

        open_remaining = int(
            db._conn.execute("SELECT COUNT(*) FROM conjectures WHERE status = 'open'").fetchone()[0]
        )

        return {
            "generation": generation,
            "new_defs": [
                {
                    "name": d.name,
                    "arity": d.arity,
                    "decl_id": d.decl_id,
                    "type_ast": d.type_ast,
                    "value_ast": d.value_ast,
                }
                for d in new_defs
            ],
            "proved_theorems": proved_theorems,
            "proof_attempts": proof_attempts,
            "proof_hits": proof_hits,
            "hit_rate": hit_rate,
            "candidate_pool_size": candidate_pool_size,
            "surviving_pool_size": surviving_pool_size,
            "refuted_conjecture_asts": refuted_conjecture_asts,
            "failed_conjecture_asts": failed_conjecture_asts,
            "open_remaining": open_remaining,
        }
