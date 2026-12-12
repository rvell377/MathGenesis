# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)

- **Foundation**: `F1` | **Worlds (independent seeds)**: `[1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039]` | **Max Exhaustive Cases**: `27`

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 98.8% | 100.0% | 100.0% | 94.4% | 0 | 0.476 | 2.123 | 2.600 | 30301 | PASS |
| `B1` | 98.8% | 100.0% | 100.0% | 94.4% | 0 | 2.406 | 3.053 | 5.458 | 39276 | PASS |
| `B2` | 98.8% | 100.0% | 100.0% | 94.7% | 0 | 4.810 | 4.857 | 9.667 | 48432 | PASS |

## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)

| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |
|---:|---:|---:|---:|---:|---|
| 1000 | +0.0pt | +0.0pt | -0.543s | -4.232s | `{'b1_concrete_rewrite': 36, 'b2_axiom_rewrite': 3, 'b0_exhaustive': 52}` |
| 1001 | +0.0pt | +0.0pt | +1.630s | +3.497s | `{'b2_axiom_rewrite': 15, 'b1_concrete_rewrite': 24, 'b0_exhaustive': 45}` |
| 1002 | +0.0pt | +0.0pt | +4.072s | +5.598s | `{'b2_axiom_rewrite': 12, 'b0_exhaustive': 30, 'b1_concrete_rewrite': 39}` |
| 1003 | +0.0pt | +0.0pt | +1.122s | +3.192s | `{'b2_axiom_rewrite': 12, 'b1_concrete_rewrite': 38, 'b0_exhaustive': 46}` |
| 1004 | +0.0pt | +0.0pt | +0.117s | +5.839s | `{'b2_axiom_rewrite': 6, 'b1_concrete_rewrite': 33, 'b0_exhaustive': 53}` |
| 1005 | +0.0pt | +0.0pt | +1.033s | +1.925s | `{'b1_concrete_rewrite': 40, 'b0_exhaustive': 45, 'b2_axiom_rewrite': 3}` |
| 1006 | +0.0pt | +0.0pt | +4.167s | +7.236s | `{'b2_axiom_rewrite': 13, 'b1_concrete_rewrite': 32, 'b0_exhaustive': 34}` |
| 1007 | +0.0pt | +0.0pt | +1.170s | +2.611s | `{'b1_concrete_rewrite': 34, 'b2_axiom_rewrite': 13, 'b0_exhaustive': 46, 'b2_transfer_symm': 1}` |
| 1008 | +0.0pt | +0.0pt | +1.144s | +2.767s | `{'b2_axiom_rewrite': 10, 'b1_concrete_rewrite': 36, 'b0_exhaustive': 46}` |
| 1009 | +0.0pt | +0.0pt | +4.727s | +11.869s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 39, 'b1_concrete_rewrite': 25, 'b2_transfer_symm': 2}` |
| 1010 | +0.0pt | +0.0pt | +1.605s | +3.653s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 41, 'b1_concrete_rewrite': 34}` |
| 1011 | +0.0pt | +0.0pt | +1.016s | +2.802s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 54, 'b1_concrete_rewrite': 36}` |
| 1012 | +0.0pt | +0.0pt | +6.943s | +10.069s | `{'b2_axiom_rewrite': 14, 'b0_exhaustive': 50, 'b1_concrete_rewrite': 29}` |
| 1013 | +0.0pt | +0.0pt | +0.688s | +1.327s | `{'b2_axiom_rewrite': 10, 'b0_exhaustive': 42, 'b1_concrete_rewrite': 36}` |
| 1014 | +0.0pt | +0.0pt | +2.773s | +11.957s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 48, 'b1_concrete_rewrite': 32}` |
| 1015 | +0.0pt | +0.0pt | +1.147s | +3.091s | `{'b2_axiom_rewrite': 18, 'b1_concrete_rewrite': 30, 'b0_exhaustive': 26}` |
| 1016 | +0.0pt | +0.0pt | +1.086s | +2.688s | `{'b2_axiom_rewrite': 10, 'b0_exhaustive': 45, 'b1_concrete_rewrite': 31}` |
| 1017 | +0.0pt | +0.0pt | +4.308s | +6.769s | `{'b1_concrete_rewrite': 37, 'b0_exhaustive': 52, 'b2_axiom_rewrite': 6}` |
| 1018 | +0.0pt | +0.0pt | +1.625s | +3.257s | `{'b1_concrete_rewrite': 38, 'b0_exhaustive': 46, 'b2_axiom_rewrite': 5}` |
| 1019 | +0.0pt | +0.0pt | +6.367s | +9.133s | `{'b2_axiom_rewrite': 16, 'b0_exhaustive': 41, 'b1_concrete_rewrite': 34}` |
| 1020 | +0.0pt | +0.0pt | +0.311s | +0.699s | `{'b2_axiom_rewrite': 6, 'b1_concrete_rewrite': 37, 'b0_exhaustive': 47}` |
| 1021 | +0.0pt | +0.0pt | +1.359s | +2.957s | `{'b2_axiom_rewrite': 13, 'b1_concrete_rewrite': 33, 'b0_exhaustive': 38}` |
| 1022 | +1.0pt | +5.9pt | +0.493s | +6.539s | `{'b2_axiom_rewrite': 23, 'b0_exhaustive': 55, 'b1_concrete_rewrite': 20, 'b2_transfer_symm': 1}` |
| 1023 | +0.0pt | +0.0pt | +1.337s | +2.740s | `{'b2_axiom_rewrite': 11, 'b1_concrete_rewrite': 29, 'b0_exhaustive': 50}` |
| 1024 | +0.0pt | +0.0pt | +1.574s | +3.965s | `{'b1_concrete_rewrite': 32, 'b2_axiom_rewrite': 7, 'b0_exhaustive': 51}` |
| 1025 | +0.0pt | +0.0pt | -0.149s | +5.796s | `{'b2_axiom_rewrite': 11, 'b0_exhaustive': 44, 'b1_concrete_rewrite': 31}` |
| 1026 | +0.0pt | +0.0pt | +1.975s | +4.432s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 41, 'b1_concrete_rewrite': 32, 'b2_transfer_symm': 1}` |
| 1027 | +1.1pt | +5.3pt | +1.213s | +2.418s | `{'b2_axiom_rewrite': 12, 'b1_concrete_rewrite': 32, 'b0_exhaustive': 47}` |
| 1028 | +0.0pt | +0.0pt | -0.879s | +4.457s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 37, 'b1_concrete_rewrite': 33}` |
| 1029 | +0.0pt | +0.0pt | +2.581s | +6.195s | `{'b2_axiom_rewrite': 20, 'b1_concrete_rewrite': 21, 'b0_exhaustive': 59}` |
| 1030 | +0.0pt | +0.0pt | +0.647s | +1.449s | `{'b1_concrete_rewrite': 42, 'b2_axiom_rewrite': 4, 'b0_exhaustive': 46}` |
| 1031 | +0.0pt | +0.0pt | +2.096s | +5.417s | `{'b2_axiom_rewrite': 23, 'b1_concrete_rewrite': 25, 'b2_transfer_symm': 3, 'b0_exhaustive': 41}` |
| 1032 | +0.0pt | +0.0pt | +0.929s | +1.954s | `{'b1_concrete_rewrite': 35, 'b0_exhaustive': 51, 'b2_axiom_rewrite': 5}` |
| 1033 | +0.0pt | +0.0pt | +2.914s | +3.665s | `{'b1_concrete_rewrite': 36, 'b0_exhaustive': 52, 'b2_axiom_rewrite': 3}` |
| 1034 | +0.0pt | +0.0pt | -1.380s | -5.131s | `{'b1_concrete_rewrite': 32, 'b0_exhaustive': 54, 'b2_axiom_rewrite': 6, 'b2_transfer_symm': 1}` |
| 1035 | +0.0pt | +0.0pt | +1.606s | +3.313s | `{'b1_concrete_rewrite': 38, 'b0_exhaustive': 45, 'b2_axiom_rewrite': 6}` |
| 1036 | +0.0pt | +0.0pt | +1.534s | +8.618s | `{'b2_axiom_rewrite': 18, 'b1_concrete_rewrite': 36, 'b0_exhaustive': 39}` |
| 1037 | +0.0pt | +0.0pt | +0.787s | +2.310s | `{'b2_axiom_rewrite': 12, 'b0_exhaustive': 45, 'b1_concrete_rewrite': 31}` |
| 1038 | +0.0pt | +0.0pt | +5.785s | +8.801s | `{'b2_axiom_rewrite': 17, 'b1_concrete_rewrite': 29, 'b0_exhaustive': 45}` |
| 1039 | +0.0pt | +0.0pt | +1.247s | +2.716s | `{'b2_axiom_rewrite': 10, 'b1_concrete_rewrite': 33, 'b0_exhaustive': 43}` |