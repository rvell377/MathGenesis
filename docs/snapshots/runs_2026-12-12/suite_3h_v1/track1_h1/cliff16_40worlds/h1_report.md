# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)

- **Foundation**: `F1` | **Worlds (independent seeds)**: `[1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039]` | **Max Exhaustive Cases**: `16`

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 83.2% | 83.0% | 72.3% | 94.4% | 0 | 0.491 | 1.582 | 2.073 | 19024 | PASS |
| `B1` | 91.3% | 95.7% | 72.3% | 94.4% | 0 | 2.321 | 2.637 | 4.958 | 33784 | PASS |
| `B2` | 91.4% | 95.7% | 72.6% | 94.7% | 0 | 4.854 | 4.589 | 9.443 | 43000 | PASS |

## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)

| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |
|---:|---:|---:|---:|---:|---|
| 1000 | +0.0pt | +0.0pt | +0.609s | +1.426s | `{'b1_concrete_rewrite': 36, 'b2_axiom_rewrite': 3, 'b0_exhaustive': 42}` |
| 1001 | +0.0pt | +0.0pt | +1.580s | +3.197s | `{'b2_axiom_rewrite': 15, 'b1_concrete_rewrite': 24, 'b0_exhaustive': 40}` |
| 1002 | +0.0pt | +0.0pt | +1.178s | +2.759s | `{'b2_axiom_rewrite': 12, 'b0_exhaustive': 26, 'b1_concrete_rewrite': 39}` |
| 1003 | +0.0pt | +0.0pt | +4.886s | +10.638s | `{'b2_axiom_rewrite': 12, 'b1_concrete_rewrite': 38, 'b0_exhaustive': 38}` |
| 1004 | +0.0pt | +0.0pt | +0.330s | +1.018s | `{'b2_axiom_rewrite': 6, 'b1_concrete_rewrite': 33, 'b0_exhaustive': 44}` |
| 1005 | +0.0pt | +0.0pt | +3.417s | +6.534s | `{'b1_concrete_rewrite': 40, 'b0_exhaustive': 37, 'b2_axiom_rewrite': 3}` |
| 1006 | +0.0pt | +0.0pt | +1.093s | +2.688s | `{'b2_axiom_rewrite': 13, 'b1_concrete_rewrite': 32, 'b0_exhaustive': 30}` |
| 1007 | +0.0pt | +0.0pt | +1.213s | +2.339s | `{'b1_concrete_rewrite': 34, 'b2_axiom_rewrite': 13, 'b0_exhaustive': 40, 'b2_transfer_symm': 1}` |
| 1008 | +0.0pt | +0.0pt | +0.731s | +7.641s | `{'b2_axiom_rewrite': 10, 'b1_concrete_rewrite': 36, 'b0_exhaustive': 38}` |
| 1009 | +0.0pt | +0.0pt | +1.161s | +2.518s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 34, 'b1_concrete_rewrite': 25, 'b2_transfer_symm': 2}` |
| 1010 | +1.1pt | +0.0pt | +4.035s | +7.591s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 35, 'b1_concrete_rewrite': 34}` |
| 1011 | +0.0pt | +0.0pt | +11.899s | +15.666s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 46, 'b1_concrete_rewrite': 36}` |
| 1012 | +0.0pt | +0.0pt | +1.960s | +10.213s | `{'b2_axiom_rewrite': 14, 'b0_exhaustive': 42, 'b1_concrete_rewrite': 29}` |
| 1013 | +0.0pt | +0.0pt | +0.797s | +1.625s | `{'b2_axiom_rewrite': 10, 'b0_exhaustive': 39, 'b1_concrete_rewrite': 36}` |
| 1014 | +0.0pt | +0.0pt | +2.829s | +12.171s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 39, 'b1_concrete_rewrite': 32}` |
| 1015 | +0.0pt | +0.0pt | +1.001s | +2.391s | `{'b2_axiom_rewrite': 18, 'b1_concrete_rewrite': 30, 'b0_exhaustive': 24}` |
| 1016 | +0.0pt | +0.0pt | +1.175s | -1.440s | `{'b2_axiom_rewrite': 10, 'b0_exhaustive': 41, 'b1_concrete_rewrite': 31}` |
| 1017 | +0.0pt | +0.0pt | +0.899s | +2.424s | `{'b1_concrete_rewrite': 37, 'b0_exhaustive': 45, 'b2_axiom_rewrite': 6}` |
| 1018 | +0.0pt | +0.0pt | +1.692s | +3.136s | `{'b1_concrete_rewrite': 38, 'b0_exhaustive': 39, 'b2_axiom_rewrite': 5}` |
| 1019 | +0.0pt | +0.0pt | -0.156s | +5.590s | `{'b2_axiom_rewrite': 16, 'b0_exhaustive': 32, 'b1_concrete_rewrite': 34}` |
| 1020 | +0.0pt | +0.0pt | +0.264s | +1.191s | `{'b2_axiom_rewrite': 6, 'b1_concrete_rewrite': 37, 'b0_exhaustive': 41}` |
| 1021 | +0.0pt | +0.0pt | +1.273s | +2.521s | `{'b2_axiom_rewrite': 13, 'b1_concrete_rewrite': 33, 'b0_exhaustive': 32}` |
| 1022 | +3.0pt | +5.9pt | +6.429s | +8.701s | `{'b2_axiom_rewrite': 23, 'b0_exhaustive': 49, 'b1_concrete_rewrite': 20, 'b2_transfer_symm': 1}` |
| 1023 | +0.0pt | +0.0pt | +1.536s | +3.095s | `{'b2_axiom_rewrite': 11, 'b1_concrete_rewrite': 29, 'b0_exhaustive': 43}` |
| 1024 | +0.0pt | +0.0pt | +3.387s | +8.103s | `{'b1_concrete_rewrite': 32, 'b2_axiom_rewrite': 7, 'b0_exhaustive': 43}` |
| 1025 | +0.0pt | +0.0pt | +0.809s | +2.011s | `{'b2_axiom_rewrite': 11, 'b0_exhaustive': 34, 'b1_concrete_rewrite': 31}` |
| 1026 | +0.0pt | +0.0pt | +1.908s | +4.314s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 34, 'b1_concrete_rewrite': 32, 'b2_transfer_symm': 1}` |
| 1027 | +1.1pt | +5.3pt | +0.047s | +6.119s | `{'b2_axiom_rewrite': 12, 'b1_concrete_rewrite': 32, 'b0_exhaustive': 38}` |
| 1028 | +0.0pt | +0.0pt | +0.855s | +2.357s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 33, 'b1_concrete_rewrite': 33}` |
| 1029 | +0.0pt | +0.0pt | +2.658s | +6.137s | `{'b2_axiom_rewrite': 20, 'b1_concrete_rewrite': 21, 'b0_exhaustive': 51}` |
| 1030 | +0.0pt | +0.0pt | +0.342s | +1.067s | `{'b1_concrete_rewrite': 42, 'b2_axiom_rewrite': 4, 'b0_exhaustive': 41}` |
| 1031 | +0.0pt | +0.0pt | +2.149s | +5.340s | `{'b2_axiom_rewrite': 23, 'b1_concrete_rewrite': 25, 'b2_transfer_symm': 3, 'b0_exhaustive': 34}` |
| 1032 | +0.0pt | +0.0pt | +0.967s | +1.737s | `{'b1_concrete_rewrite': 35, 'b0_exhaustive': 47, 'b2_axiom_rewrite': 5}` |
| 1033 | +0.0pt | +0.0pt | +0.397s | +1.098s | `{'b1_concrete_rewrite': 36, 'b0_exhaustive': 45, 'b2_axiom_rewrite': 3}` |
| 1034 | +0.0pt | +0.0pt | +3.431s | +5.449s | `{'b1_concrete_rewrite': 32, 'b0_exhaustive': 48, 'b2_axiom_rewrite': 6, 'b2_transfer_symm': 1}` |
| 1035 | +0.0pt | +0.0pt | +1.706s | +3.421s | `{'b1_concrete_rewrite': 38, 'b0_exhaustive': 38, 'b2_axiom_rewrite': 6}` |
| 1036 | +0.0pt | +0.0pt | +1.016s | +3.287s | `{'b2_axiom_rewrite': 18, 'b1_concrete_rewrite': 36, 'b0_exhaustive': 32}` |
| 1037 | +0.0pt | +0.0pt | +3.830s | +6.203s | `{'b2_axiom_rewrite': 12, 'b0_exhaustive': 34, 'b1_concrete_rewrite': 31}` |
| 1038 | +0.0pt | +0.0pt | +1.736s | +4.741s | `{'b2_axiom_rewrite': 17, 'b1_concrete_rewrite': 29, 'b0_exhaustive': 35}` |
| 1039 | +0.0pt | +0.0pt | +1.016s | +2.370s | `{'b2_axiom_rewrite': 10, 'b1_concrete_rewrite': 33, 'b0_exhaustive': 37}` |