"""Phase 1 verification test suite for Project MathGenesis.

Covers all 6 acceptance criteria from docs/DESIGN_v0.1.md §7.2:
1. Foundation isolation (F0 / F1 / F2 have zero Init/Mathlib/sorryAx leakage)
2. Invalid term, proof, non-positive inductive, and disallowed AST rejection
3. Axiom audit and classical axiom opt-in tracking
4. Inductive/define/prove registration + snapshot/restore + independent `lean` CLI export verification
5. Single-worker throughput benchmark (>= 50 checks/sec)
6. KnowledgeDB persistence, dependency graph, and deterministic reproducibility
"""

from __future__ import annotations

import time
from pathlib import Path

import pytest

from engine import (
    ASTValidationError,
    KernelClient,
    KnowledgeDB,
    PROP,
    TYPE0,
    TYPE1,
    app,
    apps,
    arrow,
    ast_hash,
    bvar,
    const,
    define_decl,
    forall_,
    inductive_decl,
    lam,
    prove_decl,
    sort,
    validate_decl,
    verify_lean_file_cli,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_BACKEND_DIR = REPO_ROOT / "lean_backend"


# ---------------------------------------------------------------------------
# 1. Foundation isolation tests
# ---------------------------------------------------------------------------


def test_foundation_isolation() -> None:
    with KernelClient(lean_backend_dir=LEAN_BACKEND_DIR) as client:
        # F0: pure CIC, 0 constants, 0 axioms
        r0 = client.init("F0")
        assert r0["ok"] is True
        assert r0["num_constants"] == 0
        assert r0["allowed_axioms"] == []
        c0 = client.list_constants()
        assert c0["constants"] == []

        # Referencing Init/Nat/MG.F1.Eq in F0 must fail
        for forbidden_const in ("Nat", "Eq", "MG.F1.Eq", "MG.F2.Nat", "Init.Core"):
            bad = define_decl("MG.D.bad", TYPE0, const(forbidden_const))
            res = client.check_decl(bad, commit=False)
            assert res["ok"] is False, f"{forbidden_const} should be rejected in F0"

        # F1: MG.F1.* only, no MG.F2.Nat, no Init/Nat
        r1 = client.init("F1")
        assert r1["ok"] is True
        assert r1["allowed_axioms"] == []
        c1 = set(client.list_constants()["constants"])
        assert "MG.F1.Eq" in c1
        assert "MG.F1.And" in c1
        assert "MG.F2.Nat" not in c1
        assert not any(
            name.startswith(("Init.", "Std.", "Lean.", "Mathlib.")) or name in ("Nat", "Eq", "sorryAx")
            for name in c1
        )
        res_nat_in_f1 = client.check_decl(define_decl("MG.D.nat_ref", TYPE0, const("MG.F2.Nat")))
        assert res_nat_in_f1["ok"] is False

        # F2: MG.F1.* + MG.F2.Nat* only, no arithmetic, no Init
        r2 = client.init("F2")
        assert r2["ok"] is True
        assert r2["allowed_axioms"] == []
        c2 = set(client.list_constants()["constants"])
        assert "MG.F2.Nat" in c2
        assert "MG.F2.Nat.zero" in c2
        assert "MG.F2.Nat.succ" in c2
        assert "MG.F2.Nat.rec" in c2
        assert "MG.F2.Nat.add" not in c2
        assert not any(
            name.startswith(("Init.", "Std.", "Lean.", "Mathlib.")) or name in ("Nat", "Eq", "sorryAx")
            for name in c2
        )


# ---------------------------------------------------------------------------
# 2. Invalid term, proof, non-positive inductive, and disallowed AST rejection
# ---------------------------------------------------------------------------


def test_invalid_terms_and_proofs_rejected() -> None:
    with KernelClient(lean_backend_dir=LEAN_BACKEND_DIR) as client:
        assert client.init("F2")["ok"] is True

        # Type mismatch: Nat.zero claimed to have type Prop
        bad_type = define_decl("MG.D.bad_type", PROP, const("MG.F2.Nat.zero"))
        assert client.check_decl(bad_type)["ok"] is False

        # Invalid proof: trying to prove MG.F1.False with MG.F1.True.intro
        bad_proof = prove_decl("MG.T.bad_false", const("MG.F1.False"), const("MG.F1.True.intro"))
        assert client.check_decl(bad_proof)["ok"] is False

        # Invalid equality proof: 0 = succ 0 via Eq.refl
        nat = const("MG.F2.Nat")
        zero = const("MG.F2.Nat.zero")
        one = app(const("MG.F2.Nat.succ"), zero)
        eq_0_1 = apps(const("MG.F1.Eq", [1]), nat, zero, one)
        refl_0 = apps(const("MG.F1.Eq.refl", [1]), nat, zero)
        assert client.check_decl(prove_decl("MG.T.zero_eq_one", eq_0_1, refl_0))["ok"] is False

        # Non-positive inductive type: inductive Bad : Type | mk : (Bad -> Bad) -> Bad
        bad_ind = inductive_decl(
            "MG.D.Bad",
            TYPE0,
            [("MG.D.Bad.mk", arrow(arrow(const("MG.D.Bad"), const("MG.D.Bad")), const("MG.D.Bad")))],
        )
        assert client.check_decl(bad_ind)["ok"] is False

        # Disallowed declaration op ("axiom") rejected both client-side and server-side
        axiom_attempt = {"op": "axiom", "name": "MG.A.cheat", "levelParams": [], "type": const("MG.F1.False")}
        with pytest.raises(ASTValidationError):
            validate_decl(axiom_attempt)
        assert client.check_decl(axiom_attempt)["ok"] is False

        # Disallowed AST tag ("sorry") rejected both client-side and server-side
        sorry_attempt = prove_decl("MG.T.sorry_cheat", const("MG.F1.False"), {"tag": "sorry"})
        with pytest.raises(ASTValidationError):
            validate_decl(sorry_attempt)
        assert client.check_decl(sorry_attempt)["ok"] is False


# ---------------------------------------------------------------------------
# 3. Axiom audit and classical flag tracking
# ---------------------------------------------------------------------------


def test_axiom_audit_and_classical_flag() -> None:
    # Theorem: ∀ p : Prop, MG.F1.Or p (MG.F1.Not p) := fun p => MG.Axiom.em p
    thm_em_type = forall_(
        PROP,
        apps(const("MG.F1.Or"), bvar(0), app(const("MG.F1.Not"), bvar(0))),
        name="p",
    )
    thm_em_val = lam(PROP, app(const("MG.Axiom.em"), bvar(0)), name="p")
    thm_em = prove_decl("MG.T.use_em", thm_em_type, thm_em_val)

    with KernelClient(lean_backend_dir=LEAN_BACKEND_DIR) as client:
        # Constructive F1 rejects MG.Axiom.em
        assert client.init("F1")["ok"] is True
        res_constructive = client.check_decl(thm_em, commit=False)
        assert res_constructive["ok"] is False

        # Classical F1 with em enabled accepts it AND records used_axioms = ["MG.Axiom.em"]
        r_cl = client.init("F1", classical_axioms=["MG.Axiom.em"])
        assert r_cl["ok"] is True
        assert r_cl["allowed_axioms"] == ["MG.Axiom.em"]
        res_classical = client.check_decl(thm_em, commit=True)
        assert res_classical["ok"] is True
        assert res_classical["used_axioms"] == ["MG.Axiom.em"]


# ---------------------------------------------------------------------------
# 4. Inductive / define / prove + snapshot/restore + independent Lean CLI audit
# ---------------------------------------------------------------------------


def test_define_inductive_prove_and_independent_cli_export() -> None:
    nat = const("MG.F2.Nat")
    zero = const("MG.F2.Nat.zero")
    succ = const("MG.F2.Nat.succ")

    with KernelClient(lean_backend_dir=LEAN_BACKEND_DIR) as client:
        assert client.init("F2")["ok"] is True

        # 1. Define a 1-constructor abstract structure (Magma: carrier + binary op)
        # inductive MG.D.Magma : Type 1 where
        #   | mk : ∀ (carrier : Type 0), (carrier → carrier → carrier) → MG.D.Magma
        magma_ctor_ty = forall_(
            TYPE0,
            arrow(
                arrow(bvar(0), arrow(bvar(0), bvar(0))),
                const("MG.D.Magma"),
            ),
            name="carrier",
        )
        magma_ind = inductive_decl("MG.D.Magma", TYPE1, [("MG.D.Magma.mk", magma_ctor_ty)])
        r_ind = client.check_decl(magma_ind, commit=True)
        assert r_ind["ok"] is True, r_ind
        assert "MG.D.Magma.mk" in r_ind["generated_names"]
        assert "MG.D.Magma.rec" in r_ind["generated_names"]
        assert r_ind["used_axioms"] == []

        # 2. Define addition on MG.F2.Nat via MG.F2.Nat.rec:
        # add m n = Nat.rec (fun _ => Nat) m (fun _ ih => succ ih) n
        # Nat.rec.{1} : {motive : Nat -> Sort 1} -> motive zero -> ((n : Nat) -> motive n -> motive (succ n)) -> (t : Nat) -> motive t
        motive = lam(nat, nat, name="_")
        step_fn = lam(nat, lam(nat, app(succ, bvar(0)), name="ih"), name="_")
        add_body = lam(
            nat,
            lam(
                nat,
                apps(const("MG.F2.Nat.rec", [1]), motive, bvar(1), step_fn, bvar(0)),
                name="n",
            ),
            name="m",
        )
        add_decl = define_decl("MG.D.add", arrow(nat, arrow(nat, nat)), add_body)
        r_add = client.check_decl(add_decl, commit=True)
        assert r_add["ok"] is True, r_add
        assert r_add["used_axioms"] == []

        # Check definitional equality: add 1 1 == 2
        one = app(succ, zero)
        two = app(succ, one)
        add_1_1 = apps(const("MG.D.add"), one, one)
        deq = client.is_def_eq(add_1_1, two)
        assert deq["ok"] is True and deq["is_def_eq"] is True

        # 3. Check conjecture & prove: ∀ m : Nat, MG.F1.Eq (MG.D.add m zero) m
        add_zero_prop = forall_(
            nat,
            apps(const("MG.F1.Eq", [1]), nat, apps(const("MG.D.add"), bvar(0), zero), bvar(0)),
            name="m",
        )
        rc = client.check_conjecture(add_zero_prop)
        assert rc["ok"] is True, rc

        add_zero_proof = lam(nat, apps(const("MG.F1.Eq.refl", [1]), nat, bvar(0)), name="m")
        r_thm = client.check_decl(prove_decl("MG.T.add_zero", add_zero_prop, add_zero_proof), commit=True)
        assert r_thm["ok"] is True, r_thm
        assert r_thm["used_axioms"] == []
        assert "MG.D.add" in r_thm["used_constants"]

        # 4. Snapshot / restore test
        assert client.snapshot("before_temp")["ok"] is True
        temp_def = define_decl("MG.D.temp_id", arrow(nat, nat), lam(nat, bvar(0), name="x"))
        assert client.check_decl(temp_def, commit=True)["ok"] is True
        assert "MG.D.temp_id" in client.list_constants()["constants"]
        assert client.restore("before_temp")["ok"] is True
        assert "MG.D.temp_id" not in client.list_constants()["constants"]

        # 5. Export to standalone prelude Lean file and independently verify with `lean` CLI
        exported = client.export_lean()
        assert exported["ok"] is True
        src = exported["source"]
        assert src.startswith("prelude\n")
        ok_cli, cli_out = verify_lean_file_cli(src, LEAN_BACKEND_DIR)
        assert ok_cli is True, f"Independent lean CLI verification failed:\n{cli_out}\n---\n{src}"


# ---------------------------------------------------------------------------
# 5. Throughput benchmark (>= 50 checks/sec on single worker)
# ---------------------------------------------------------------------------


def test_throughput_over_50_checks_per_sec() -> None:
    nat = const("MG.F2.Nat")
    zero = const("MG.F2.Nat.zero")
    succ = const("MG.F2.Nat.succ")

    # Build 200 distinct valid theorem candidates: Eq (succ^k zero) (succ^k zero)
    decls = []
    cur = zero
    for i in range(200):
        eq_ty = apps(const("MG.F1.Eq", [1]), nat, cur, cur)
        proof = apps(const("MG.F1.Eq.refl", [1]), nat, cur)
        decls.append(prove_decl(f"MG.T.bench_{i}", eq_ty, proof))
        if i % 5 == 0:
            cur = app(succ, cur)

    with KernelClient(lean_backend_dir=LEAN_BACKEND_DIR) as client:
        assert client.init("F2")["ok"] is True
        t0 = time.perf_counter()
        batch_res = client.check_batch(decls)
        elapsed = time.perf_counter() - t0
        assert batch_res["ok"] is True
        results = batch_res["results"]
        assert len(results) == 200
        assert all(r["ok"] for r in results)

        checks_per_sec = len(decls) / max(elapsed, 1e-9)
        print(f"\n[Benchmark] Single-worker throughput: {checks_per_sec:.1f} checks/sec ({len(decls)} decls in {elapsed*1000:.1f} ms)")
        assert checks_per_sec >= 50.0


# ---------------------------------------------------------------------------
# 6. KnowledgeDB persistence, dependency graph, and reproducibility
# ---------------------------------------------------------------------------


def test_knowledge_db_persistence_and_reproducibility(tmp_path: Path) -> None:
    nat = const("MG.F2.Nat")

    def run_once(db_file: Path) -> list[str]:
        with KnowledgeDB(db_file) as db:
            db.create_run("run_001", "F2", seed=42, reward_weights={"N": 0.105, "C": 0.211})
            id_def = db.record_declaration(
                "define",
                "MG.D.idNat",
                arrow(nat, nat),
                value_ast=lam(nat, bvar(0), name="x"),
                step_discovered=1,
                origin="search",
            )
            thm_ty = forall_(
                nat,
                apps(const("MG.F1.Eq", [1]), nat, app(const("MG.D.idNat"), bvar(0)), bvar(0)),
                name="n",
            )
            thm_val = lam(nat, apps(const("MG.F1.Eq.refl", [1]), nat, bvar(0)), name="n")
            conj_id = db.record_conjecture(thm_ty, priority_score=0.9)
            id_thm = db.record_declaration(
                "prove",
                "MG.T.idNat_eq",
                thm_ty,
                value_ast=thm_val,
                step_discovered=2,
                origin="search",
                dependencies=[("MG.D.idNat", "type_uses")],
            )
            db.update_conjecture_status(conj_id, "proved", proved_by_decl_id=id_thm)
            db.record_reward(id_thm, step=2, N=0.5, C=0.2, U=0.0, G=0.1, F=0.3, K=0.05, R_total=0.25)

            g = db.get_dependency_graph()
            assert g.has_edge("MG.T.idNat_eq", "MG.D.idNat")
            assert db.get_declaration("MG.D.idNat")["decl_id"] == id_def
            assert db.events_path.exists()
            return [row["ast_hash"] for row in db.list_declarations()]

    hashes_1 = run_once(tmp_path / "run1" / "knowledge.db")
    hashes_2 = run_once(tmp_path / "run2" / "knowledge.db")
    assert hashes_1 == hashes_2
    assert len(hashes_1) == 2
    assert hashes_1[0] == ast_hash(
        {"kind": "def", "levelParams": [], "type": arrow(nat, nat), "value": lam(nat, bvar(0), name="y")}
    )  # alpha-invariant hash check (binder name "x" vs "y" must yield identical hash)
