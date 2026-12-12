"""Independent kernel checks and negative controls for the structural baseline."""
import json
from types import SimpleNamespace

import pytest

from engine.ast_types import PROP, TYPE0, app, apps, arrow, bvar, const, forall_, lam, prove_decl
from engine.kernel_client import KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.strict_finite import exhaustive_proof, generate_carriers, table_value
from engine.structural_search import PiProver, SearchBudget, instantiate, key, terms
from experiments.run_strict import StrictConfig, run_strict


def test_substitution_avoids_capture_under_pi_and_let():
    # Substitute free y for x in (lambda z => x); y must remain free.
    assert instantiate(lam(TYPE0, bvar(1)), bvar(0)) == lam(TYPE0, bvar(1))
    t = {"tag": "let", "type": TYPE0, "val": bvar(0), "body": bvar(1)}
    got = instantiate(t, const("opaque"))
    assert got["val"] == const("opaque") and got["body"] == const("opaque")


def test_pi_prover_f0_proofs_and_unprovable_control():
    # Generated proof, not a proof recipe: forall P Q, (P -> Q) -> P -> Q.
    goal = forall_(PROP, forall_(PROP, arrow(arrow(bvar(1), bvar(0)), arrow(bvar(1), bvar(0)))))
    proof = PiProver().prove(goal)
    assert proof is not None
    impossible = forall_(PROP, forall_(PROP, arrow(bvar(1), bvar(0))))
    assert PiProver().prove(impossible) is None
    with KernelClient() as client:
        assert client.init("F0")["ok"]
        assert client.list_constants()["constants"] == []
        result = client.check_decl(prove_decl("MG.Test.pi", goal, proof), commit=True)
        assert result["ok"], result
        assert result["used_axioms"] == []
        ok, error = verify_lean_file_cli(client.export_lean()["source"])
        assert ok, error


def test_pi_search_uses_arbitrary_hypotheses_and_respects_budget():
    # Completely opaque predicates; no mathematical tag or constant-name interpretation.
    A, x = const("opaqueCarrier"), const("point")
    P, Q, R = map(const, ["plum", "cloud", "stone"])
    hx = (const("given"), app(P, x))
    rule1 = (const("r1"), forall_(A, arrow(app(P, bvar(0)), app(Q, bvar(0)))))
    rule2 = (const("r2"), forall_(A, arrow(app(Q, bvar(0)), app(R, bvar(0)))))
    ctx = [(x, A), hx, rule1, rule2]
    assert PiProver().prove(app(R, x), ctx) is not None
    assert PiProver().prove(app(R, x), ctx[:-1]) is None
    assert PiProver(SearchBudget(max_applications=0)).prove(app(R, x), ctx) is None


def test_finite_cases_reject_false_equation(tmp_path):
    with KnowledgeDB(tmp_path / "kb.db") as db, KernelClient() as client:
        assert client.init("F1")["ok"]
        carrier = generate_carriers(client, db, 2)[0]
        T = const(carrier.name)
        # forall x, x = c0 is false on c1; Python proof construction must not certify it.
        goal = forall_(T, apps(const("MG.F1.Eq", [1]), T, bvar(0), const(carrier.constructors[0])))
        pf = exhaustive_proof(goal, carrier)
        res = client.check_decl(prove_decl("MG.Test.false", goal, pf), commit=True)
        assert not res["ok"]
        assert "MG.Test.false" not in client.list_constants()["constants"]


def test_all_two_element_tables_agree_with_kernel(tmp_path):
    from itertools import product
    with KnowledgeDB(tmp_path / "tables.db") as db, KernelClient() as client:
        client.init("F1")
        carrier = generate_carriers(client, db, 2)[0]
        for table in product(range(2), repeat=4):
            op = table_value(carrier, 2, table)
            for idx, xs in enumerate(product(range(2), repeat=2)):
                lhs = apps(op, *(const(carrier.constructors[x]) for x in xs))
                rhs = const(carrier.constructors[table[idx]])
                response = client.is_def_eq(lhs, rhs)
                assert response.get("is_def_eq") is True, response


def test_term_grammar_is_name_equivariant():
    a = terms([bvar(0), bvar(1)], [(const("red"), 2)], max_size=5)
    b = terms([bvar(0), bvar(1)], [(const("blue"), 2)], max_size=5)
    assert [key(t).replace('red', 'blue') for t in a] == [key(t) for t in b]


def test_structural_logic_ignores_law_labels_and_kernel_checks():
    from engine.structural_logic import StructuralLogicEngine
    from engine.abstract_prover import _binder_type_for_field, _wrap_abs_binders
    from engine.ast_types import shift_bvars
    relation = bvar(3)  # carrier + relation + three local variables
    refl = forall_(bvar(1), apps(bvar(1), bvar(0), bvar(0)))
    clause = arrow(apps(relation, bvar(2), bvar(1)),
                   arrow(apps(relation, bvar(1), bvar(0)), apps(relation, bvar(2), bvar(0))))
    for r in reversed(range(3)):
        clause = forall_(bvar(1 + r), clause)
    theory = SimpleNamespace(field_kinds=["rel2"], law_asts=[refl, clause], law_tags=["a", "b"])
    results = StructuralLogicEngine().discover_theorems(theory)
    assert results
    theory.law_tags = ["unrelated", "changed"]
    assert results == StructuralLogicEngine().discover_theorems(theory)
    with KernelClient() as client:
        client.init("F0")
        for i, (_, prop, proof) in enumerate(results):
            ty = prop
            for law_idx in reversed(range(2)):
                ty = forall_(shift_bvars(theory.law_asts[law_idx], law_idx), ty)
            ty = forall_(TYPE0, forall_(_binder_type_for_field("rel2", 0), ty))
            value = _wrap_abs_binders(theory, proof)
            res = client.check_decl(prove_decl(f"MG.Test.structural{i}", ty, value), commit=True)
            assert res["ok"], res
            assert not res["used_axioms"]


def test_strict_pipeline_cannot_call_domain_templates(tmp_path, monkeypatch):
    from engine import inductive_synth, relation_engine, abstract_prover, theory_bundler

    def forbidden(*args, **kwargs):
        raise AssertionError("Domain-specific recipe executed in strict mode")

    monkeypatch.setattr(inductive_synth.GenericRecursorOpSynthesizer, "synthesize_ops_for_type", forbidden)
    monkeypatch.setattr(relation_engine.UniversalProver, "explore_type_theories", forbidden)
    monkeypatch.setattr(relation_engine.RelationSynthesizer, "synthesize_factor_relation", forbidden)
    monkeypatch.setattr(abstract_prover.LegacyTemplateLogicEngine, "discover_theorems", forbidden)
    monkeypatch.setattr(theory_bundler, "_infer_law_tag", forbidden)
    report = run_strict(tmp_path / "strict")
    assert report["cli_verified"] is True
    assert report["num_concrete_equations"] > 0
    assert report["num_bundles"] > 0
    assert report["num_abstract_theorems"] > 0
    assert report["num_transfers"] > 0
    assert report["used_axioms"] == []
    for theory in report["theories"]:
        assert set(theory["law_tags"]) == {"structural"}
    manifest = json.loads((tmp_path / "strict/manifest.json").read_text())
    assert manifest["status"] == "verified"
    assert manifest["initial_constants"] and all(c.startswith("MG.F1.") for c in manifest["initial_constants"])
    assert manifest["pretrained_weights"] is False
    assert report["num_rejected_abstract_candidates"] == 0
    # Repeat the *whole* F1 discovery/abstraction path, not just the table sampler.
    replay = run_strict(tmp_path / "replay", verify_cli=False)
    assert replay["cli_verified"] is None
    assert (tmp_path / "strict/exported.lean").read_bytes() == (tmp_path / "replay/exported.lean").read_bytes()
    with pytest.raises(FileExistsError):
        run_strict(tmp_path / "strict")


def test_f0_control_and_reproducibility(tmp_path):
    cfg = StrictConfig(foundation="F0", max_cardinality=2, max_operations=2)
    a = run_strict(tmp_path / "a", cfg)
    b = run_strict(tmp_path / "b", cfg)
    assert a["cli_verified"] is True and b["cli_verified"] is True
    assert a["num_logic_theorems"] > 0 and a["num_concrete_equations"] == 0
    assert a["logical_theorems"] == b["logical_theorems"]
    assert a["operations"] == b["operations"]
    manifest = json.loads((tmp_path / "a/manifest.json").read_text())
    assert manifest["initial_constants"] == []
    assert manifest["logical_helpers"] == []
    assert "MG.F1" not in (tmp_path / "a/exported.lean").read_text()
    assert (tmp_path / "a/exported.lean").read_bytes() == (tmp_path / "b/exported.lean").read_bytes()
