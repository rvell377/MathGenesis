# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)

- **Foundation**: `F1` | **Worlds (independent seeds)**: `[100, 101, 102, 103, 104, 105, 106, 107, 108, 109]` | **Max Exhaustive Cases**: `8`

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 49.7% | 57.4% | 29.8% | 39.4% | 0 | 0.404 | 0.745 | 1.149 | 9572 | PASS |
| `B1` | 72.0% | 91.3% | 29.8% | 39.4% | 0 | 2.479 | 2.342 | 4.821 | 27655 | PASS |
| `B2` | 72.0% | 91.3% | 29.8% | 39.4% | 0 | 5.280 | 3.785 | 9.065 | 40483 | PASS |

## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)

| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |
|---:|---:|---:|---:|---:|---|
| 100 | +0.0pt | +0.0pt | +2.045s | +4.705s | `{'b2_axiom_rewrite': 4, 'b1_concrete_rewrite': 41, 'b0_exhaustive': 18}` |
| 101 | +0.0pt | +0.0pt | +2.040s | +4.517s | `{'b2_axiom_rewrite': 10, 'b1_concrete_rewrite': 35, 'b0_exhaustive': 18}` |
| 102 | +0.0pt | +0.0pt | +2.142s | +5.898s | `{'b2_axiom_rewrite': 5, 'b1_concrete_rewrite': 39, 'b0_exhaustive': 21}` |
| 103 | +0.0pt | +0.0pt | +0.932s | +2.481s | `{'b1_concrete_rewrite': 38, 'b2_axiom_rewrite': 3, 'b0_exhaustive': 21}` |
| 104 | +0.0pt | +0.0pt | +1.089s | +3.304s | `{'b2_axiom_rewrite': 8, 'b0_exhaustive': 17, 'b1_concrete_rewrite': 38}` |
| 105 | +0.0pt | +0.0pt | +2.740s | +8.336s | `{'b2_axiom_rewrite': 3, 'b0_exhaustive': 20, 'b1_concrete_rewrite': 40}` |
| 106 | +0.0pt | +0.0pt | +1.488s | +2.966s | `{'b2_axiom_rewrite': 5, 'b0_exhaustive': 22, 'b1_concrete_rewrite': 35}` |
| 107 | +0.0pt | +0.0pt | +1.581s | +3.351s | `{'b2_axiom_rewrite': 5, 'b1_concrete_rewrite': 42, 'b0_exhaustive': 17}` |
| 108 | +0.0pt | +0.0pt | +1.214s | +3.544s | `{'b2_axiom_rewrite': 3, 'b1_concrete_rewrite': 41, 'b0_exhaustive': 15}` |
| 109 | +0.0pt | +0.0pt | -0.844s | +3.333s | `{'b2_axiom_rewrite': 4, 'b1_concrete_rewrite': 44, 'b0_exhaustive': 19}` |