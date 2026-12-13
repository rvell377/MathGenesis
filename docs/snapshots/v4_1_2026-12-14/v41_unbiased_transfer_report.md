# MathGenesis v4.1 Fix 2: Unbiased Pre-Registered Transfer (§2.3) & Empirical K=100 Break-Even Scaling (§4.3)

## Part 1: Unbiased Pre-Registered Independent Target Bank (§2.3)

- **Unseen schemas (6)**: `[[0, 3], [0, 1, 1, 2], [0, 2, 2, 1], [0, 1, 1, 1, 1], [0, 0, 1, 1], [0, 2, 1, 1]]`
- **Frozen independent target bank**: `90` complex observationally-valid equations (generated completely BEFORE running Condition D; LHS `sym_size` 6-15, RHS `sym_size` 1-15)
- **Lean CLI Verification (Part 1)**: `cli_verified=True`, `total_decls=1330`, `any_axioms=False`, `false_accepted=0`

### True Unconditional Solve Rates P(A..E) on Frozen Target Bank

| Condition | Solved | Unconditional P | Wall Time (s) | Lean Calls | Mean Proof AST Nodes |
|---|---:|---:|---:|---:|---:|
| `A_induction_only` | 14/90 | **15.6%** | 0.3198 | 14 | 159.71 |
| `B_induction_plus_lemmas` | 52/90 | **57.8%** | 6.2709 | 52 | 135.46 |
| `C_local_concrete_rewrite` | 43/90 | **47.8%** | 3.0066 | 43 | 99.79 |
| `D_abstract_transfer` | 0/90 | **0.0%** | 0.161 (+10.12s form) | 55 (+150 form) | None |
| `E_concrete_bounded_rewrite` | 40/90 | **44.4%** | 1.5482 | 40 | 91.5 |
| `E_unfiltered_diagnostic` | 37/90 | **41.1%** | 1.9319 | 37 | 93.54 |

### 2x2 Contingency Table (Condition D vs Condition E)

| | E Solves | E Fails | Row Total |
|---|---:|---:|---:|
| **D Solves** | 0 | 0 | 0 |
| **D Fails** | 40 | 50 | 90 |
| **Col Total** | 40 | 50 | 90 |

- Unconditional $P(D) = 0.0000$, $P(E) = 0.4444$
- Conditional $P(E \mid D) = None$, $P(D \mid E) = 0.0$
- Two-sided exact McNemar $p = 0.0$
- Condition D match breakdown: `{'exact': 0, 'exact_symm': 0, 'inst': 0, 'inst_symm': 0, 'none': 90}`

---

## Part 2: Real Empirical Break-Even Scaling up to K = 100 Distinct Unseen Schemas (§4.3)

- **Schemas evaluated**: `K = 100` distinct unseen inductive schemas (lengths 2..7, arities in `{0,1,2,3}`, disjoint from training)
- **Schemas matching >= 1 abstract theory**: `68/100`
- **Total transferred targets evaluated**: `444` (`D` solved `444`, `E` solved `430`)
- **One-time formation time**: `4.9675s` (150 Lean calls)
- **Empirical per-schema mean**: `D` = `0.01952s/schema`, `E` = `0.13696s/schema` (shared base concrete axiom discovery = `5.1192s/schema`)
- **v3.3 linear extrapolation $K^*$ (from K=3)**: `61.76`
- **Real observed first crossing $K$**: `44` (sustained crossing: `44`)
- **Empirical 100-schema slope implied $K^*$**: `42.3`
- **Lean CLI Verification (Part 2)**: `cli_verified=True`, `total_decls=9736`, `any_axioms=False`, `false_accepted=0`

### Empirical Cumulative Wall-Time Curve (K = 1..100)

| K | Matched Schemas | Cum Targets | D Cum Marginal (s) | E Cum Marginal (s) | D Cum + Base (s) | E Cum + Base (s) | Winner | D/E Ratio (Marg) |
|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 1 | 0 | 0 | 4.9684 | 0.0 | 4.9973 | 0.0288 | **E** | 8281043.628 |
| 5 | 0 | 0 | 4.9936 | 0.0 | 15.8575 | 10.8639 | **E** | 1513253.667 |
| 10 | 3 | 16 | 5.0691 | 0.8448 | 42.4583 | 38.234 | **E** | 6.0 |
| 20 | 11 | 84 | 5.319 | 2.5706 | 81.2414 | 78.493 | **E** | 2.069 |
| 40 | 25 | 168 | 5.7246 | 5.4093 | 199.6977 | 199.3824 | **E** | 1.058 |
| 60 | 41 | 264 | 6.1085 | 7.8044 | 297.088 | 298.7839 | **D** | 0.783 |
| 70 | 47 | 316 | 6.3126 | 9.8153 | 343.9968 | 347.4995 | **D** | 0.643 |
| 80 | 52 | 340 | 6.4922 | 10.4428 | 407.2938 | 411.2444 | **D** | 0.622 |
| 100 | 68 | 444 | 6.9199 | 13.6959 | 518.8363 | 525.6122 | **D** | 0.505 |
