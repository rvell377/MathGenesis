# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)

- **Foundation**: `F1` | **Worlds (independent seeds)**: `[0, 1, 2]` | **Max Exhaustive Cases**: `16`

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 82.9% | 82.5% | 76.3% | 92.8% | 0 | 0.756 | 1.940 | 2.697 | 17985 | PASS |
| `B1` | 91.7% | 95.3% | 76.3% | 92.8% | 0 | 2.901 | 2.464 | 5.365 | 31943 | PASS |
| `B2` | 91.7% | 95.3% | 76.3% | 92.8% | 0 | 3.819 | 5.085 | 8.904 | 46799 | PASS |

## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)

| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |
|---:|---:|---:|---:|---:|---|
| 0 | +0.0pt | +0.0pt | +0.524s | +1.118s | `{'b1_concrete_rewrite': 22, 'b2_axiom_rewrite': 17, 'b0_exhaustive': 41}` |
| 1 | +0.0pt | +0.0pt | +4.672s | +6.831s | `{'b2_axiom_rewrite': 14, 'b0_exhaustive': 36, 'b1_concrete_rewrite': 31}` |
| 2 | +0.0pt | +0.0pt | +2.664s | +2.667s | `{'b2_axiom_rewrite': 11, 'b1_concrete_rewrite': 35, 'b0_exhaustive': 27}` |