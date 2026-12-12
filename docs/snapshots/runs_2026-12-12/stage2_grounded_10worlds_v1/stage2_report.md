# MathGenesis Stage 2 Report: Grounded Dynamical Worlds (`G0` vs `G1` vs `G2`)

- **Foundation**: `F1` (ZERO `Nat`, ZERO domain names, ZERO axioms)
- **Exogenous Worlds**: `10` seeds (`[200, 201, 202, 203, 204, 205, 206, 207, 208, 209]`), `8` states, `2` actions

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unreach (∞-step) Solve% | False Accepted | Mean Inv Invented | Mean Lean Calls | Mean Lean ms | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `G0` | 47.0% | 0.0% | 0 | 0.00 | 4.0 | 0.44 | 190 | PASS |
| `G1` | 100.0% | 100.0% | 0 | 6.30 | 29.2 | 5.36 | 2435 | PASS |
| `G2` | 100.0% | 100.0% | 0 | 2.00 | 16.3 | 2.82 | 1395 | PASS |