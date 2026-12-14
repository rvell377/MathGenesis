# MathGenesis v4.2: Level-3 Cross-Grammar Benchmark vs QuickSpec-2-Faithful

- **Foundation**: F1 (zero Nat, zero axioms)
- **Schemas**: 60
- **Matched TOTAL Wall-Clock Budget**: 20.0s per schema per method (discovery + concept invention + held-out proving combined)
- **Global `used_axioms == []`**: `True`
- **Independent Lean 4 CLI Verification**: `180/180` passed (`all_passed=True`)

## Overall Summary

| System | Mean Held-Out Rate | Pooled Held-Out | Discovery Thms | Concepts | BG-Pruned | Mean Total Wall (s) |
|---|---:|---:|---:|---:|---:|---:|
| QuickSpec_2_Faithful | 0.5850 | 702/1160 (0.6052) | 1991 | 0 | 5165 | 6.08 |
| MG_v3_Gen | 0.5842 | 701/1160 (0.6043) | 2132 | 0 | 4860 | 6.46 |
| MG_v4_Concept | 0.5842 | 701/1160 (0.6043) | 2159 | 18 | 4888 | 6.62 |

## Overall Pairwise Comparisons (Held-Out Solve Rate)

| Comparison | W-L-T | Mean Diff | Paired Bootstrap 95% CI | Exact Sign-Test p | Wilcoxon p (n_nz) |
|---|---|---:|---|---:|---:|
| MG_v4_Concept_vs_QuickSpec_2_Faithful | 0W-1L-59T | -0.0008 | [-0.0025, +0.0000] | 1.000000 | 0.317311 (1) |
| MG_v3_Gen_vs_QuickSpec_2_Faithful | 0W-1L-59T | -0.0008 | [-0.0025, +0.0000] | 1.000000 | 0.317311 (1) |
| MG_v4_Concept_vs_MG_v3_Gen | 0W-0L-60T | +0.0000 | [+0.0000, +0.0000] | 1.000000 | 1.000000 (0) |

## Per-Grammar Breakdown (G1_left_rec, G2_right_rec, G3_nested_accum)

### Grammar: `G1_left_rec` (n=20)

| System | Mean Held-Out Rate | Pooled Held-Out | Discovery Thms | Concepts |
|---|---:|---:|---:|---:|
| QuickSpec_2_Faithful | 0.5300 | 212/360 (0.5889) | 924 | 0 |
| MG_v3_Gen | 0.5275 | 211/360 (0.5861) | 997 | 0 |
| MG_v4_Concept | 0.5275 | 211/360 (0.5861) | 1007 | 7 |

- `MG_v4_Concept` vs `QuickSpec_2_Faithful`: **0W-1L-19T**, mean diff `-0.0025`, 95% CI `[-0.0075, +0.0000]`, sign-test `p=1.000000`, Wilcoxon `p=0.317311`.

### Grammar: `G2_right_rec` (n=20)

| System | Mean Held-Out Rate | Pooled Held-Out | Discovery Thms | Concepts |
|---|---:|---:|---:|---:|
| QuickSpec_2_Faithful | 0.7000 | 280/400 (0.7000) | 796 | 0 |
| MG_v3_Gen | 0.7000 | 280/400 (0.7000) | 836 | 0 |
| MG_v4_Concept | 0.7000 | 280/400 (0.7000) | 847 | 5 |

- `MG_v4_Concept` vs `QuickSpec_2_Faithful`: **0W-0L-20T**, mean diff `+0.0000`, 95% CI `[+0.0000, +0.0000]`, sign-test `p=1.000000`, Wilcoxon `p=1.000000`.

### Grammar: `G3_nested_accum` (n=20)

| System | Mean Held-Out Rate | Pooled Held-Out | Discovery Thms | Concepts |
|---|---:|---:|---:|---:|
| QuickSpec_2_Faithful | 0.5250 | 210/400 (0.5250) | 271 | 0 |
| MG_v3_Gen | 0.5250 | 210/400 (0.5250) | 299 | 0 |
| MG_v4_Concept | 0.5250 | 210/400 (0.5250) | 305 | 6 |

- `MG_v4_Concept` vs `QuickSpec_2_Faithful`: **0W-0L-20T**, mean diff `+0.0000`, 95% CI `[+0.0000, +0.0000]`, sign-test `p=1.000000`, Wilcoxon `p=1.000000`.

