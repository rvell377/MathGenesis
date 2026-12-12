# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)

- **Foundation**: `F1` | **Worlds (independent seeds)**: `[0, 1, 2]` | **Max Exhaustive Cases**: `27`

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 99.3% | 100.0% | 100.0% | 97.0% | 0 | 0.764 | 2.746 | 3.511 | 31689 | PASS |
| `B1` | 99.3% | 100.0% | 100.0% | 97.0% | 0 | 2.255 | 2.885 | 5.139 | 35143 | PASS |
| `B2` | 99.3% | 100.0% | 100.0% | 97.0% | 0 | 4.801 | 5.471 | 10.273 | 50044 | PASS |

## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)

| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |
|---:|---:|---:|---:|---:|---|
| 0 | +0.0pt | +0.0pt | +2.974s | +6.477s | `{'b1_concrete_rewrite': 29, 'b2_axiom_rewrite': 19, 'b0_exhaustive': 47}` |
| 1 | +0.0pt | +0.0pt | +2.618s | +4.942s | `{'b2_axiom_rewrite': 13, 'b1_concrete_rewrite': 39, 'b0_exhaustive': 47}` |
| 2 | +0.0pt | +0.0pt | +2.168s | +3.981s | `{'b2_axiom_rewrite': 24, 'b0_exhaustive': 36, 'b1_concrete_rewrite': 32}` |