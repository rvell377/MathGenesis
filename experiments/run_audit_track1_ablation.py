"""Audit v3.2 Track 1 Fine-Grained Ablation Runner.

Runs 6 fine-grained ablation conditions on the exact overnight_v3 Track 1 schemas:
  - Exploration schemas: (0,1), (0,2), (0,1,1), (0,1,2), (0,2,2), (0,1,1,1)
  - Unseen schemas:      (0,3), (0,1,1,2), (0,2,2,1)

Conditions:
  1. R0_no_induction      : no induction, no reuse, no auto-lemmas, no gen, no abstraction
  2. R1_induction_only    : induction only
  3. R1b_reuse_only       : induction + lemma reuse
  4. R2a_auto_no_gen      : induction + lemma reuse + auto-lemmas (no generalization)
  5. R2b_auto_plus_gen    : induction + lemma reuse + auto-lemmas + generalization
  6. R2c_full_abstraction : full system (+ multi-op, existentials, homomorphisms, bundling, unseen transfer)

Outputs:
  - runs/audit_v32_track1_ablation/summary.json
  - runs/audit_v32_track1_ablation/report.md
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiments.run_reality_c_infinite import run_reality_c_infinite

SCHEMAS_SIGS: list[tuple[int, ...]] = [
    (0, 1),
    (0, 2),
    (0, 1, 1),
    (0, 1, 2),
    (0, 2, 2),
    (0, 1, 1, 1),
]

UNSEEN_SCHEMAS_SIGS: list[tuple[int, ...]] = [
    (0, 3),
    (0, 1, 1, 2),
    (0, 2, 2, 1),
]

CONDITIONS: list[tuple[str, dict[str, bool]]] = [
    (
        "R0_no_induction",
        dict(
            allow_induction=False,
            allow_lemma_reuse=False,
            allow_auto_lemmas=False,
            allow_generalization=False,
            do_abstraction=False,
        ),
    ),
    (
        "R1_induction_only",
        dict(
            allow_induction=True,
            allow_lemma_reuse=False,
            allow_auto_lemmas=False,
            allow_generalization=False,
            do_abstraction=False,
        ),
    ),
    (
        "R1b_reuse_only",
        dict(
            allow_induction=True,
            allow_lemma_reuse=True,
            allow_auto_lemmas=False,
            allow_generalization=False,
            do_abstraction=False,
        ),
    ),
    (
        "R2a_auto_no_gen",
        dict(
            allow_induction=True,
            allow_lemma_reuse=True,
            allow_auto_lemmas=True,
            allow_generalization=False,
            do_abstraction=False,
        ),
    ),
    (
        "R2b_auto_plus_gen",
        dict(
            allow_induction=True,
            allow_lemma_reuse=True,
            allow_auto_lemmas=True,
            allow_generalization=True,
            do_abstraction=False,
        ),
    ),
    (
        "R2c_full_abstraction",
        dict(
            allow_induction=True,
            allow_lemma_reuse=True,
            allow_auto_lemmas=True,
            allow_generalization=True,
            do_abstraction=True,
        ),
    ),
]


def main() -> None:
    out_dir = ROOT / "runs" / "audit_v32_track1_ablation"
    out_dir.mkdir(parents=True, exist_ok=True)

    t_start = time.perf_counter()
    results: dict[str, Any] = {}

    for cond_name, flags in CONDITIONS:
        print(f"[audit_track1_ablation] Running {cond_name} ...", flush=True)
        res = run_reality_c_infinite(
            schemas_sigs=SCHEMAS_SIGS,
            unseen_schemas_sigs=UNSEEN_SCHEMAS_SIGS,
            max_unary_per_type=4,
            max_binary_per_type=4,
            max_bundles=6,
            max_internal_theorems=4,
            out_dir=out_dir / cond_name,
            verify_cli=True,
            **flags,
        )
        results[cond_name] = res
        print(
            f"  -> proved_proposals={res['num_proved_proposals']}/{res['num_proposals']} "
            f"auto_lemmas={res['num_auto_lemmas']} total_inf_thms={res['num_infinite_theorems']} "
            f"bundles={res['num_cross_type_bundles']} unseen_xfer={res['num_unseen_infinite_transfers']} "
            f"elapsed={res['elapsed_sec']}s axioms={res['any_axioms']} cli={res['cli_verified']}",
            flush=True,
        )
        assert res["any_axioms"] is False, f"{cond_name} used axioms!"
        assert res["cli_verified"] is True, f"{cond_name} failed Lean CLI verification: {res.get('cli_error')}"

    total_elapsed = round(time.perf_counter() - t_start, 3)

    combined = {
        "experiment": "audit_v32_track1_ablation",
        "foundation": "F1",
        "schemas_sigs": [list(s) for s in SCHEMAS_SIGS],
        "unseen_schemas_sigs": [list(s) for s in UNSEEN_SCHEMAS_SIGS],
        "config": {
            "max_unary_per_type": 4,
            "max_binary_per_type": 4,
            "max_bundles": 6,
            "max_internal_theorems": 4,
            "verify_cli": True,
        },
        "total_elapsed_sec": total_elapsed,
        "all_zero_axioms": all(r["any_axioms"] is False for r in results.values()),
        "all_cli_verified": all(r["cli_verified"] is True for r in results.values()),
        "conditions": results,
    }

    (out_dir / "summary.json").write_text(json.dumps(combined, indent=2), encoding="utf-8")

    lines = [
        "# Audit v3.2 Track 1 Fine-Grained Ablation Report",
        "",
        "- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates)",
        f"- **Exploration Schemas (6)**: `{[list(s) for s in SCHEMAS_SIGS]}`",
        f"- **Unseen Schemas (3)**: `{[list(s) for s in UNSEEN_SCHEMAS_SIGS]}`",
        f"- **Total Elapsed**: `{total_elapsed}s` | **All Zero Axioms**: `{combined['all_zero_axioms']}` | **All CLI Verified**: `{combined['all_cli_verified']}`",
        "",
        "| Condition | Proposals | Proved Proposals | Auto Lemmas | Total Inf Thms | Ind Thms | Multi-Op | Existentials | Homomorphisms | Bundles | Abstract Thms | Known Xfers | Unseen Inst | Unseen Xfers | Ind Var Attempts | Lean Calls | Elapsed(s) | Axioms | CLI |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|",
    ]
    for cond_name, _ in CONDITIONS:
        r = results[cond_name]
        lines.append(
            f"| `{cond_name}` | {r['num_proposals']} | **{r['num_proved_proposals']}** | {r['num_auto_lemmas']} | "
            f"{r['num_infinite_theorems']} | {r['num_structural_induction_theorems']} | {r['num_multi_op_theorems']} | "
            f"{r['num_existential_theorems']} | {r['num_homomorphisms']} | {r['num_cross_type_bundles']} | "
            f"{r['num_abstract_theorems']} | {r['num_transferred_theorems']} | {r['num_unseen_infinite_instances']} | "
            f"**{r['num_unseen_infinite_transfers']}** | {r['induction_var_attempts']} | {r['lean_kernel_calls']} | "
            f"{r['elapsed_sec']} | {'NONE' if not r['any_axioms'] else 'YES'} | {'PASS' if r['cli_verified'] else 'FAIL'} |"
        )

    lines.append("")
    lines.append("## Per-Schema Proved Proposals vs Auto Lemmas")
    lines.append("")
    header = "| Schema | " + " | ".join(f"`{c}`" for c, _ in CONDITIONS) + " |"
    sep = "|---|" + "|".join(["---:"] * len(CONDITIONS)) + "|"
    lines.extend([header, sep])
    for i, sig in enumerate(SCHEMAS_SIGS):
        cells = []
        for cond_name, _ in CONDITIONS:
            st = results[cond_name]["per_schema"][i]
            proved_p = st["num_proved_theorems"] - st["num_auto_lemmas"]
            cells.append(f"{proved_p}/{st['num_proposals']} (+{st['num_auto_lemmas']}L)")
        lines.append(f"| `{list(sig)}` | " + " | ".join(cells) + " |")

    (out_dir / "report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[audit_track1_ablation] Done in {total_elapsed}s. Saved to {out_dir}", flush=True)


if __name__ == "__main__":
    main()
