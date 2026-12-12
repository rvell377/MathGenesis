# MathGenesis Stage 2 Report: Grounded Dynamical Worlds (`G0` vs `G1` vs `G2`)

- **Foundation**: `F1` (ZERO `Nat`, ZERO domain names, ZERO axioms)
- **Exogenous Worlds**: `10` seeds (`[210, 211, 212, 213, 214, 215, 216, 217, 218, 219]`), `16` states, `3` actions

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unreach (∞-step) Solve% | False Accepted | Mean Inv Invented | Mean Lean Calls | Mean Lean ms | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `G0` | 60.0% | 0.0% | 0 | 0.00 | 4.0 | 0.49 | 312 | PASS |
| `G1` | 100.0% | 100.0% | 0 | 4.80 | 28.0 | 7.11 | 3266 | PASS |
| `G2` | 100.0% | 100.0% | 0 | 0.70 | 11.6 | 2.50 | 1356 | PASS |