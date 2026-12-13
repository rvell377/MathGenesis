"""Unit tests for Phase 4 (v4.0-final) baselines and cross-grammar components."""
from __future__ import annotations

from pathlib import Path
import sys

import torch
import torch.nn.functional as F

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.ast_types import prove_decl
from engine.contrasting_realities import build_reality_tasks, generate_reality_tables
from engine.grounded_worlds import InventedInvariant, declare_transition_world
from engine.infinite_inductive import declare_infinite_schema
from engine.kernel_client import DEFAULT_LEAN_BACKEND_DIR, KernelClient, verify_lean_file_cli
from engine.knowledge_db import KnowledgeDB
from engine.relation_engine import ensure_f1_eq_helpers
from experiments.run_v40_cross_grammar import synthesize_non_recursive_case_ops
from experiments.run_v40_track2_bfs_baseline import bfs_direct_invariant_proof
from experiments.run_v40_track3_multiseed_gnn import MPNN_OrderGuide, build_raw_graph_tensors


def test_bfs_direct_generates_zero_axiom_f1_proofs(tmp_path: Path) -> None:
    """(a) BFS_Direct generates valid zero-axiom Lean F1 proofs on an 8-state Reality-B world."""
    db_path = tmp_path / "bfs_test.db"
    tables = generate_reality_tables(reality="Reality-B", num_states=8, num_actions=3, seed=21000)

    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_bfs_direct", "F1", classical_axioms=[], seed=21000, reward_weights={}, lean_version="4.24.0")
        world = declare_transition_world(client, db, world_id=1, num_states=8, action_tables=tables)
        tasks, truth = build_reality_tasks(
            world,
            reality="Reality-B",
            seed=21000 * 9973 + 41,
            max_lv1_reach=0,
            max_lv2_eq_true=0,
            max_lv2_eq_false=0,
            max_lv3_unreach_true=4,
            max_lv3_unreach_false=2,
        )

        inv_lib: list[InventedInvariant] = []
        inv_c = [1]
        sol_c = 1
        true_solved = 0
        true_total = 0
        false_accepted = 0

        for task in tasks:
            assert task.src is not None and task.dst is not None
            is_true = bool(truth[task.task_id])
            if is_true:
                true_total += 1
            pf, tag = bfs_direct_invariant_proof(client, db, world, task.src, task.dst, inv_lib, inv_c)
            if is_true:
                assert pf is not None and tag == "bfs_direct_invent"
                res = client.check_decl(prove_decl(f"MG.TestBFS.{sol_c:04d}", task.goal, pf), commit=True)
                assert res.get("ok"), res
                assert not res.get("used_axioms"), res
                sol_c += 1
                true_solved += 1
            else:
                assert pf is None and tag == "bfs_reachable"

        assert true_total > 0
        assert true_solved == true_total
        assert false_accepted == 0
        assert not any(d["used_axioms"] for d in db.list_declarations())

        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out


def test_mpnn_order_guide_variable_graph_sizes_and_grad() -> None:
    """(b) MPNN_OrderGuide forward pass and gradient step work on 12- and 16-state graphs."""
    torch.manual_seed(7)
    model = MPNN_OrderGuide(hidden_dim=16, num_layers=3)
    opt = torch.optim.Adam(model.parameters(), lr=1e-2)

    for n_states in (12, 16):
        tables = generate_reality_tables(reality="Reality-B", num_states=n_states, num_actions=3, seed=100 + n_states)
        a_fwd, a_bwd = build_raw_graph_tensors(n_states, tables)
        assert a_fwd.shape == (n_states, n_states)
        assert a_bwd.shape == (n_states, n_states)

        pairs = [(0, n_states - 1), (1, n_states - 2), (2, 3), (4, 5)]
        labels = torch.tensor([1.0, 0.0, 1.0, 0.0], dtype=torch.float32)

        opt.zero_grad()
        logits = model.forward_world_batch(a_fwd, a_bwd, pairs)
        assert logits.shape == (len(pairs),)
        assert torch.isfinite(logits).all()

        # Single-pair forward must match batch forward
        single_0 = model.forward_single(a_fwd, a_bwd, pairs[0][0], pairs[0][1])
        assert torch.allclose(single_0, logits[0], atol=1e-5)

        loss = F.binary_cross_entropy_with_logits(logits, labels)
        loss.backward()
        grad_norm = sum(float(p.grad.abs().sum().item()) for p in model.parameters() if p.grad is not None)
        assert grad_norm > 0.0
        opt.step()


def test_non_recursive_case_grammar_produces_valid_f1_ops(tmp_path: Path) -> None:
    """(c) Non-recursive case-split grammar produces valid zero-axiom Lean F1 ops."""
    db_path = tmp_path / "nonrec_test.db"
    with KnowledgeDB(db_path) as db, KernelClient(lean_backend_dir=DEFAULT_LEAN_BACKEND_DIR) as client:
        assert client.init("F1", classical_axioms=[]).get("ok")
        db.create_run("test_nonrec", "F1", classical_axioms=[], seed=0, reward_weights={}, lean_version="4.24.0")
        ensure_f1_eq_helpers(client, db)

        schema = declare_infinite_schema(client, db, name="MG.Type.0001", arity_sig=(0, 1, 1))
        ops = synthesize_non_recursive_case_ops(client, db, schema, max_unary=3, max_binary=3, start_op_id=1)

        assert len(ops) >= 2
        assert any(o.arity == 1 for o in ops)
        assert any(o.arity == 2 for o in ops)
        # Verify strictly zero recursive hypothesis `ih` usage in any branch template
        for op in ops:
            for bt in op.branch_templates:
                assert "ih0" not in str(bt) and "ih1" not in str(bt)

        assert not any(d["used_axioms"] for d in db.list_declarations())
        exp = client.export_lean()
        assert exp.get("ok")
        cli_ok, cli_out = verify_lean_file_cli(exp["source"], DEFAULT_LEAN_BACKEND_DIR.resolve())
        assert cli_ok, cli_out
