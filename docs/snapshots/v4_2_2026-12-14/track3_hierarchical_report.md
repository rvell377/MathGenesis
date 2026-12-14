# MathGenesis v4.2: Track 3 Two-Level Hierarchical Bootstrap & Holm-Bonferroni Re-Analysis

- **Data Source**: `runs\v41_track3_independent` (cross-checked against `docs\snapshots\v4_1_2026-12-14\v41_track3_independent_summary.json`)
- **Cluster Structure**: 10 independent training seeds x 110 independent worlds/seed = **1100 unique worlds**
- **Bootstrap Protocol**: 10,000 iterations (Level 1: resample 10 seeds with replacement; Level 2: resample paired worlds within each sampled seed with replacement)
- **Multiple-Comparison Adjustment**: Holm-Bonferroni step-down FWER adjustment across all 10 pairwise strategy comparisons per family (alpha = 0.05)
- **Interpretation Policy**: Non-significant differences are strictly reported as *inconclusive* (not statistically significant at alpha = 0.05), never as "ties" or equivalence.

## Pooled All 1,100 Worlds (12st_b4 + 16st_b5 + 24st_b6)

| Strategy | Pooled Mean | Seed Mean +/- Std | Worlds |
|---|---:|---:|---:|
| MLP_TaskOrderGuide | 0.7725 | 0.7725 +/- 0.0334 | 1100 |
| LinearOrderGuide | 0.7681 | 0.7681 +/- 0.0312 | 1100 |
| MPNN_OrderGuide | 0.7547 | 0.7547 +/- 0.0367 | 1100 |
| StaticHeuristicOrder | 0.7530 | 0.7530 +/- 0.0341 | 1100 |
| RandomOrder | 0.7361 | 0.7361 +/- 0.0301 | 1100 |

| Pairwise Comparison (A - B) | Mean Diff | Hierarchical 95% CI | Unadjusted p | Holm-Bonferroni p | Conclusion |
|---|---:|---|---:|---:|---|
| MLP_vs_Linear | +0.0044 | [+0.0006, +0.0082] | 0.021398 | 0.106990 | not statistically significant (inconclusive; Holm p=0.106990 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_MPNN | +0.0178 | [-0.0029, +0.0424] | 0.100590 | 0.368764 | not statistically significant (inconclusive; Holm p=0.368764 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_Static | +0.0195 | [+0.0145, +0.0252] | 0.000200 | 0.002000 | statistically significant (MLP > Static; Holm p=0.002000 < 0.05) |
| MLP_vs_Random | +0.0364 | [+0.0286, +0.0446] | 0.000200 | 0.002000 | statistically significant (MLP > Random; Holm p=0.002000 < 0.05) |
| Linear_vs_MPNN | +0.0134 | [-0.0052, +0.0358] | 0.188381 | 0.376762 | not statistically significant (inconclusive; Holm p=0.376762 >= 0.05; NOT evidence of equivalence) |
| Linear_vs_Static | +0.0152 | [+0.0101, +0.0208] | 0.000200 | 0.002000 | statistically significant (Linear > Static; Holm p=0.002000 < 0.05) |
| Linear_vs_Random | +0.0320 | [+0.0242, +0.0403] | 0.000200 | 0.002000 | statistically significant (Linear > Random; Holm p=0.002000 < 0.05) |
| MPNN_vs_Static | +0.0017 | [-0.0208, +0.0211] | 0.857914 | 0.857914 | not statistically significant (inconclusive; Holm p=0.857914 >= 0.05; NOT evidence of equivalence) |
| MPNN_vs_Random | +0.0186 | [-0.0038, +0.0369] | 0.092191 | 0.368764 | not statistically significant (inconclusive; Holm p=0.368764 >= 0.05; NOT evidence of equivalence) |
| Static_vs_Random | +0.0169 | [+0.0089, +0.0250] | 0.000200 | 0.002000 | statistically significant (Static > Random; Holm p=0.002000 < 0.05) |

## Setting: 12st_b4 (500 worlds = 10 seeds x 50)

| Strategy | Pooled Mean | Seed Mean +/- Std | Worlds |
|---|---:|---:|---:|
| MLP_TaskOrderGuide | 0.8652 | 0.8652 +/- 0.0310 | 500 |
| LinearOrderGuide | 0.8627 | 0.8627 +/- 0.0321 | 500 |
| MPNN_OrderGuide | 0.8467 | 0.8467 +/- 0.0302 | 500 |
| StaticHeuristicOrder | 0.8432 | 0.8432 +/- 0.0348 | 500 |
| RandomOrder | 0.8307 | 0.8307 +/- 0.0229 | 500 |

| Pairwise Comparison (A - B) | Mean Diff | Hierarchical 95% CI | Unadjusted p | Holm-Bonferroni p | Conclusion |
|---|---:|---|---:|---:|---|
| MLP_vs_Linear | +0.0025 | [-0.0015, +0.0067] | 0.210779 | 0.505548 | not statistically significant (inconclusive; Holm p=0.505548 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_MPNN | +0.0185 | [-0.0020, +0.0425] | 0.086991 | 0.434955 | not statistically significant (inconclusive; Holm p=0.434955 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_Static | +0.0220 | [+0.0142, +0.0302] | 0.000200 | 0.002000 | statistically significant (MLP > Static; Holm p=0.002000 < 0.05) |
| MLP_vs_Random | +0.0345 | [+0.0238, +0.0457] | 0.000200 | 0.002000 | statistically significant (MLP > Random; Holm p=0.002000 < 0.05) |
| Linear_vs_MPNN | +0.0160 | [-0.0037, +0.0393] | 0.128987 | 0.505548 | not statistically significant (inconclusive; Holm p=0.505548 >= 0.05; NOT evidence of equivalence) |
| Linear_vs_Static | +0.0195 | [+0.0127, +0.0270] | 0.000200 | 0.002000 | statistically significant (Linear > Static; Holm p=0.002000 < 0.05) |
| Linear_vs_Random | +0.0320 | [+0.0210, +0.0437] | 0.000200 | 0.002000 | statistically significant (Linear > Random; Holm p=0.002000 < 0.05) |
| MPNN_vs_Static | +0.0035 | [-0.0210, +0.0248] | 0.737726 | 0.737726 | not statistically significant (inconclusive; Holm p=0.737726 >= 0.05; NOT evidence of equivalence) |
| MPNN_vs_Random | +0.0160 | [-0.0055, +0.0335] | 0.126387 | 0.505548 | not statistically significant (inconclusive; Holm p=0.505548 >= 0.05; NOT evidence of equivalence) |
| Static_vs_Random | +0.0125 | [-0.0002, +0.0260] | 0.056394 | 0.338364 | not statistically significant (inconclusive; Holm p=0.338364 >= 0.05; NOT evidence of equivalence) |

## Setting: 16st_b5 (500 worlds = 10 seeds x 50)

| Strategy | Pooled Mean | Seed Mean +/- Std | Worlds |
|---|---:|---:|---:|
| MLP_TaskOrderGuide | 0.7645 | 0.7645 +/- 0.0545 | 500 |
| LinearOrderGuide | 0.7582 | 0.7582 +/- 0.0534 | 500 |
| MPNN_OrderGuide | 0.7445 | 0.7445 +/- 0.0664 | 500 |
| StaticHeuristicOrder | 0.7445 | 0.7445 +/- 0.0585 | 500 |
| RandomOrder | 0.7243 | 0.7243 +/- 0.0466 | 500 |

| Pairwise Comparison (A - B) | Mean Diff | Hierarchical 95% CI | Unadjusted p | Holm-Bonferroni p | Conclusion |
|---|---:|---|---:|---:|---|
| MLP_vs_Linear | +0.0063 | [-0.0003, +0.0130] | 0.062594 | 0.312970 | not statistically significant (inconclusive; Holm p=0.312970 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_MPNN | +0.0200 | [-0.0042, +0.0483] | 0.118188 | 0.472752 | not statistically significant (inconclusive; Holm p=0.472752 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_Static | +0.0200 | [+0.0107, +0.0303] | 0.000200 | 0.002000 | statistically significant (MLP > Static; Holm p=0.002000 < 0.05) |
| MLP_vs_Random | +0.0402 | [+0.0277, +0.0533] | 0.000200 | 0.002000 | statistically significant (MLP > Random; Holm p=0.002000 < 0.05) |
| Linear_vs_MPNN | +0.0137 | [-0.0077, +0.0382] | 0.240976 | 0.481952 | not statistically significant (inconclusive; Holm p=0.481952 >= 0.05; NOT evidence of equivalence) |
| Linear_vs_Static | +0.0137 | [+0.0050, +0.0233] | 0.001600 | 0.011200 | statistically significant (Linear > Static; Holm p=0.011200 < 0.05) |
| Linear_vs_Random | +0.0338 | [+0.0207, +0.0475] | 0.000200 | 0.002000 | statistically significant (Linear > Random; Holm p=0.002000 < 0.05) |
| MPNN_vs_Static | -0.0000 | [-0.0268, +0.0238] | 0.968703 | 0.968703 | not statistically significant (inconclusive; Holm p=0.968703 >= 0.05; NOT evidence of equivalence) |
| MPNN_vs_Random | +0.0202 | [-0.0083, +0.0455] | 0.157384 | 0.472752 | not statistically significant (inconclusive; Holm p=0.472752 >= 0.05; NOT evidence of equivalence) |
| Static_vs_Random | +0.0202 | [+0.0060, +0.0352] | 0.003800 | 0.022800 | statistically significant (Static > Random; Holm p=0.022800 < 0.05) |

## Setting: 24st_b6 (100 worlds = 10 seeds x 10)

| Strategy | Pooled Mean | Seed Mean +/- Std | Worlds |
|---|---:|---:|---:|
| MLP_TaskOrderGuide | 0.3492 | 0.3492 +/- 0.1346 | 100 |
| LinearOrderGuide | 0.3450 | 0.3450 +/- 0.1298 | 100 |
| MPNN_OrderGuide | 0.3458 | 0.3458 +/- 0.1194 | 100 |
| StaticHeuristicOrder | 0.3442 | 0.3442 +/- 0.1278 | 100 |
| RandomOrder | 0.3217 | 0.3217 +/- 0.1285 | 100 |

| Pairwise Comparison (A - B) | Mean Diff | Hierarchical 95% CI | Unadjusted p | Holm-Bonferroni p | Conclusion |
|---|---:|---|---:|---:|---|
| MLP_vs_Linear | +0.0042 | [-0.0075, +0.0150] | 0.423158 | 1.000000 | not statistically significant (inconclusive; Holm p=1.000000 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_MPNN | +0.0033 | [-0.0233, +0.0275] | 0.754725 | 1.000000 | not statistically significant (inconclusive; Holm p=1.000000 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_Static | +0.0050 | [-0.0075, +0.0192] | 0.422358 | 1.000000 | not statistically significant (inconclusive; Holm p=1.000000 >= 0.05; NOT evidence of equivalence) |
| MLP_vs_Random | +0.0275 | [+0.0025, +0.0525] | 0.029397 | 0.264573 | not statistically significant (inconclusive; Holm p=0.264573 >= 0.05; NOT evidence of equivalence) |
| Linear_vs_MPNN | -0.0008 | [-0.0233, +0.0175] | 1.000000 | 1.000000 | not statistically significant (inconclusive; Holm p=1.000000 >= 0.05; NOT evidence of equivalence) |
| Linear_vs_Static | +0.0008 | [-0.0033, +0.0067] | 1.000000 | 1.000000 | not statistically significant (inconclusive; Holm p=1.000000 >= 0.05; NOT evidence of equivalence) |
| Linear_vs_Random | +0.0233 | [+0.0017, +0.0458] | 0.037396 | 0.299168 | not statistically significant (inconclusive; Holm p=0.299168 >= 0.05; NOT evidence of equivalence) |
| MPNN_vs_Static | +0.0017 | [-0.0150, +0.0250] | 0.940506 | 1.000000 | not statistically significant (inconclusive; Holm p=1.000000 >= 0.05; NOT evidence of equivalence) |
| MPNN_vs_Random | +0.0242 | [+0.0050, +0.0458] | 0.008399 | 0.083990 | not statistically significant (inconclusive; Holm p=0.083990 >= 0.05; NOT evidence of equivalence) |
| Static_vs_Random | +0.0225 | [-0.0008, +0.0458] | 0.057994 | 0.405958 | not statistically significant (inconclusive; Holm p=0.405958 >= 0.05; NOT evidence of equivalence) |

