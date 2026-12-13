"""Phase 1c (v3.3 Experiment S2): Track 5 Bidirectional Entailment, Variable-Preservation
Bias Diagnostics, World-Clustered Bootstrap, Semantic Deduplication, and Offline ETP Alignment.

Strictly read-only offline audit over completed SQLite databases.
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

from evaluator.novelty_pareto import (
    VARIETY_METADATA,
    audit_directory_bidirectional,
)


COHORTS: list[tuple[str, str, Path]] = [
    (
        "reality_c_r2",
        "Reality-C R2 (Full Abstraction)",
        ROOT / "runs" / "overnight_v3" / "track1_reality_c" / "R2_full_abstraction",
    ),
    (
        "reality_c_all",
        "Reality-C All Arms (Track 1)",
        ROOT / "runs" / "overnight_v3" / "track1_reality_c",
    ),
    (
        "grammar_sensitivity_4orders",
        "Grammar-Sensitivity (4 Orders)",
        ROOT / "runs" / "audit_v32_grammar_sensitivity",
    ),
    (
        "stage1_cliff16_80w",
        "Stage 1 Cliff-16 (80 Worlds)",
        ROOT / "runs" / "overnight_v3" / "track4_stage1_200w" / "cliff16_80worlds",
    ),
    (
        "stage1_all_200w",
        "Stage 1 All (200 Worlds)",
        ROOT / "runs" / "overnight_v3" / "track4_stage1_200w",
    ),
]


def _fmt_counts(counts: dict[str, int]) -> str:
    order = [
        "provably_equivalent",
        "entailed_by_ref_only",
        "entailed_by_ref_reverse_undetermined",
        "stronger_than_ref_only",
        "incomparable",
        "undetermined",
    ]
    parts = [f"{k}={counts[k]}" for k in order if counts.get(k, 0) > 0]
    for k, v in counts.items():
        if k not in order and v > 0:
            parts.append(f"{k}={v}")
    return ", ".join(parts) if parts else "none"


def build_markdown_report(results: dict[str, Any], elapsed_s: float) -> str:
    lines: list[str] = [
        "# Phase 1c (v3.3 S2): Track 5 Bidirectional Entailment, Variable-Preservation & ETP Audit",
        "",
        f"- **Elapsed**: `{elapsed_s:.2f}s` (offline read-only SQLite audit, zero search feedback)",
        f"- **Binary-Language `Group` Clarification**: `Group` is annotated as `{VARIETY_METADATA['Group']['role']}` "
        f"({VARIETY_METADATA['Group']['note']}). Both 6-variety (equational, excluding `Group`) and 7-variety counts are reported.",
        "",
        "## 1. 4-State Bidirectional Entailment Breakdown (6-Variety Equational vs 7-Variety)",
        "",
        "| Cohort | Tested 1-op | 6-Var Equiv | 6-Var Entailed-Only | 6-Var Entailed(Rev-Undet) | 6-Var Stronger-Only | 6-Var Incomparable | 7-Var Breakdown |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for key, label, _ in COHORTS:
        r = results[key]
        c6 = r["bidirectional_6var_counts"]
        c7 = r["bidirectional_7var_counts"]
        lines.append(
            f"| {label} | {r['tested_1op_theories']} "
            f"| {c6.get('provably_equivalent', 0)} "
            f"| {c6.get('entailed_by_ref_only', 0)} "
            f"| {c6.get('entailed_by_ref_reverse_undetermined', 0)} "
            f"| {c6.get('stronger_than_ref_only', 0)} "
            f"| {c6.get('incomparable', 0)} "
            f"| `{_fmt_counts(c7)}` |"
        )

    lines.extend([
        "",
        "## 2. Semantic Deduplication & World-Clustered Bootstrap 95% CIs (6-Variety)",
        "",
        "| Cohort | Raw 1-op | Unique Semantic | Dedup Incomp. | Dedup 95% CP CI | Worlds | Cluster Boot Incomp. (95% CI) | Cluster Boot Entailed-Only (95% CI) |",
        "|---|---:|---:|---:|---|---:|---|---|",
    ])
    for key, label, _ in COHORTS:
        r = results[key]
        sd = r["semantic_dedup"]
        cb_inc = r["cluster_bootstrap"]["incomparable_6var"]
        cb_ent = r["cluster_bootstrap"]["entailed_by_ref_only_6var"]
        lines.append(
            f"| {label} | {r['tested_1op_theories']} | {sd['unique_1op_theories']} "
            f"| {sd['dedup_6var_counts'].get('incomparable', 0)} ({sd['dedup_incomparable_ratio_6var']*100:.1f}%) "
            f"| `[{sd['dedup_incomparable_95ci_cp_6var'][0]:.4f}, {sd['dedup_incomparable_95ci_cp_6var'][1]:.4f}]` "
            f"| {cb_inc['n_worlds']} "
            f"| `{cb_inc['point_estimate']:.4f}` `[{cb_inc['ci_low']:.4f}, {cb_inc['ci_high']:.4f}]` "
            f"| `{cb_ent['point_estimate']:.4f}` `[{cb_ent['ci_low']:.4f}, {cb_ent['ci_high']:.4f}]` |"
        )

    lines.extend([
        "",
        "## 3. Variable-Preservation Bias Diagnostics (1-Op Binary Equations)",
        "",
        "| Cohort | Binary Theories | Binary Laws | Law Var-Set Preserved | Law Var-Multiset Preserved | Law Var-Order Preserved | Theory All-Var-Set |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ])
    for key, label, _ in COHORTS:
        vp = results[key]["variable_preservation"]
        lines.append(
            f"| {label} | {vp['binary_theories']} | {vp['binary_laws']} "
            f"| {vp['law_var_set_preserved_count']} ({vp['law_var_set_preserved_rate']*100:.1f}%) "
            f"| {vp['law_var_multiset_preserved_count']} ({vp['law_var_multiset_preserved_rate']*100:.1f}%) "
            f"| {vp['law_var_order_preserved_count']} ({vp['law_var_order_preserved_rate']*100:.1f}%) "
            f"| {vp['theory_all_var_set_preserved_count']} ({vp['theory_all_var_set_preserved_rate']*100:.1f}%) |"
        )

    lines.extend([
        "",
        "## 4. Offline Equational Theories Project (ETP) Catalog Alignment",
        "",
        "| Cohort | Binary Theories w/ ETP Match | Matched Binary Laws | Top ETP / Named Magma Law Matches |",
        "|---|---:|---:|---|",
    ])
    for key, label, _ in COHORTS:
        etp = results[key]["etp_alignment"]
        top_items = list(etp["etp_id_counts"].items())[:8]
        top_str = ", ".join(f"{k}:{v}" for k, v in top_items) if top_items else "none"
        lines.append(
            f"| {label} | {etp['binary_theories_with_etp_match']}/{etp['binary_theories_total']} "
            f"| {etp['binary_laws_matched']}/{etp['binary_laws_total']} | `{top_str}` |"
        )

    lines.append("")
    return "\n".join(lines)


def main() -> None:
    t0 = time.perf_counter()
    out_dir = ROOT / "runs" / "v33_track5_bidirectional"
    out_dir.mkdir(parents=True, exist_ok=True)

    results: dict[str, Any] = {}
    for key, label, path in COHORTS:
        if not path.exists():
            print(f"[WARN] Skipping missing cohort {key}: {path}")
            continue
        t_c = time.perf_counter()
        res = audit_directory_bidirectional(path, n_boot=2000, seed=42, exhaustive_n3_fallback=True)
        res["label"] = label
        res["elapsed_s"] = round(time.perf_counter() - t_c, 2)
        results[key] = res
        print(
            f"[{key}] tested={res['tested_1op_theories']} "
            f"6var={res['bidirectional_6var_counts']} "
            f"dedup={res['semantic_dedup']['unique_1op_theories']} "
            f"({res['elapsed_s']}s)"
        )

    elapsed_s = time.perf_counter() - t0
    summary_path = out_dir / "summary.json"
    report_path = out_dir / "report.md"
    summary_path.write_text(json.dumps(results, indent=2, ensure_ascii=False), encoding="utf-8")
    report_md = build_markdown_report(results, elapsed_s)
    report_path.write_text(report_md, encoding="utf-8")
    print(f"\nSaved {summary_path} and {report_path} in {elapsed_s:.2f}s")


if __name__ == "__main__":
    main()
