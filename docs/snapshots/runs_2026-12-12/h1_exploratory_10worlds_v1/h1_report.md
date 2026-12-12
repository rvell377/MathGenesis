# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)

- **Foundation**: `F1` | **Worlds (independent seeds)**: `[100, 101, 102, 103, 104, 105, 106, 107, 108, 109]` | **Max Exhaustive Cases**: `16`

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 83.1% | 82.3% | 72.8% | 94.9% | 0 | 0.592 | 1.642 | 2.234 | 18292 | PASS |
| `B1` | 91.4% | 94.9% | 72.8% | 94.9% | 0 | 2.713 | 3.142 | 5.854 | 33012 | PASS |
| `B2` | 92.0% | 94.9% | 76.7% | 94.9% | 0 | 5.827 | 5.912 | 11.739 | 49351 | PASS |

## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)

| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |
|---:|---:|---:|---:|---:|---|
| 100 | +0.0pt | +0.0pt | +2.627s | +5.146s | `{'b2_axiom_rewrite': 20, 'b1_concrete_rewrite': 31, 'b0_exhaustive': 27}` |
| 101 | +0.0pt | +0.0pt | +5.417s | +9.161s | `{'b2_axiom_rewrite': 21, 'b1_concrete_rewrite': 23, 'b0_exhaustive': 35, 'b2_transfer_symm': 1}` |
| 102 | +0.0pt | +0.0pt | +1.435s | +3.703s | `{'b2_axiom_rewrite': 10, 'b1_concrete_rewrite': 34, 'b0_exhaustive': 42}` |
| 103 | +0.0pt | +0.0pt | +4.134s | +12.452s | `{'b1_concrete_rewrite': 22, 'b2_axiom_rewrite': 21, 'b0_exhaustive': 36}` |
| 104 | +1.2pt | +0.0pt | +0.251s | -0.797s | `{'b2_axiom_rewrite': 30, 'b0_exhaustive': 26, 'b1_concrete_rewrite': 23, 'b2_transfer_symm': 1}` |
| 105 | +0.0pt | +0.0pt | +2.619s | +5.034s | `{'b2_axiom_rewrite': 9, 'b0_exhaustive': 35, 'b1_concrete_rewrite': 34}` |
| 106 | +0.0pt | +0.0pt | +1.898s | +3.369s | `{'b2_axiom_rewrite': 14, 'b0_exhaustive': 37, 'b1_concrete_rewrite': 26}` |
| 107 | +0.0pt | +0.0pt | +2.535s | +4.459s | `{'b2_axiom_rewrite': 30, 'b1_concrete_rewrite': 26, 'b0_exhaustive': 26}` |
| 108 | +3.3pt | +0.0pt | +4.530s | +12.402s | `{'b2_axiom_rewrite': 26, 'b1_concrete_rewrite': 27, 'b0_exhaustive': 31}` |
| 109 | +1.2pt | +0.0pt | +2.261s | +3.919s | `{'b2_axiom_rewrite': 19, 'b1_concrete_rewrite': 31, 'b0_exhaustive': 33}` |