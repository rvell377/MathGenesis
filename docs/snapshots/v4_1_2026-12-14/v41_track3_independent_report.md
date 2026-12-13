# MathGenesis v4.1 (Fix 6) Track 3: High-Power Independent-World Study (`Reality-B`)

- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)
- **Zero-Reuse Protocol**: 10 independent seeds (`0..9`), trained on 24 disjoint `12st_b4` worlds/seed for 50 epochs, evaluated on **strictly disjoint unseen worlds per seed** (`500` unique `12st_b4` + `500` unique `16st_b5` + `100` unique `24st_b6` = **1100 unique unseen worlds**, zero overlap across seeds or train/val).
- **Independent Lean 4.24.0 Verification**: `false_accepted = 0`, `any_axioms = False`, `cli_verified = 250/250` (100% PASS via separate `lean` CLI).
- **Total Wall Time**: `300.95s`

## 1. Independent-World Lv3 Solve Rates (500 / 500 / 100 Unique Unseen Worlds)

| Setting | Unique Worlds | Strategy | Pooled Solve Rate | 10-Seed Mean ± Std | Pooled Tasks | Paired vs Random |
|---|---:|---|---:|---:|---:|---|
| `12st_b4` | 500 | `RandomOrder` | **83.07%** | 83.07% ± 2.29% | 4984/6000 | 0W-0L-500T |
| `12st_b4` | 500 | `StaticHeuristicOrder` | **84.32%** | 84.32% ± 3.48% | 5059/6000 | 123W-80L-297T |
| `12st_b4` | 500 | `LinearOrderGuide` | **86.27%** | 86.27% ± 3.20% | 5176/6000 | 151W-45L-304T |
| `12st_b4` | 500 | `MLP_TaskOrderGuide` | **86.52%** | 86.52% ± 3.10% | 5191/6000 | 153W-37L-310T |
| `12st_b4` | 500 | `MPNN_OrderGuide` | **84.67%** | 84.67% ± 3.02% | 5080/6000 | 137W-74L-289T |
| `16st_b5` | 500 | `RandomOrder` | **72.43%** | 72.43% ± 4.66% | 4346/6000 | 0W-0L-500T |
| `16st_b5` | 500 | `StaticHeuristicOrder` | **74.45%** | 74.45% ± 5.85% | 4467/6000 | 133W-72L-295T |
| `16st_b5` | 500 | `LinearOrderGuide` | **75.82%** | 75.82% ± 5.34% | 4549/6000 | 153W-58L-289T |
| `16st_b5` | 500 | `MLP_TaskOrderGuide` | **76.45%** | 76.45% ± 5.45% | 4587/6000 | 155W-45L-300T |
| `16st_b5` | 500 | `MPNN_OrderGuide` | **74.45%** | 74.45% ± 6.64% | 4467/6000 | 133W-81L-286T |
| `24st_b6` | 100 | `RandomOrder` | **32.17%** | 32.17% ± 12.84% | 386/1200 | 0W-0L-100T |
| `24st_b6` | 100 | `StaticHeuristicOrder` | **34.42%** | 34.42% ± 12.79% | 413/1200 | 17W-2L-81T |
| `24st_b6` | 100 | `LinearOrderGuide` | **34.50%** | 34.50% ± 12.98% | 414/1200 | 16W-2L-82T |
| `24st_b6` | 100 | `MLP_TaskOrderGuide` | **34.92%** | 34.92% ± 13.46% | 419/1200 | 17W-2L-81T |
| `24st_b6` | 100 | `MPNN_OrderGuide` | **34.58%** | 34.58% ± 11.94% | 415/1200 | 16W-6L-78T |

## 2. Paired Statistical Tests Across Independent Worlds (Bootstrap 95% CI, n_boot=5000 & Two-Sided Wilcoxon Signed-Rank)

| Setting | Comparison (A - B) | N Worlds | Paired W-L-T | Mean Diff (pt) | Paired Bootstrap 95% CI (pt) | Wilcoxon z (n_nz) | Wilcoxon p (2-sided) |
|---|---|---:|---|---:|---:|---:|---:|
| `12st_b4` | `MLP_vs_Linear` | 500 | 34W-25L-441T | +0.25pt | [-0.10, +0.60]pt | +1.59 (59) | 0.1109 |
| `12st_b4` | `MPNN_vs_Linear` | 500 | 55W-96L-349T | -1.60pt | [-2.43, -0.78]pt | -3.91 (151) | 9.18e-05 |
| `12st_b4` | `MPNN_vs_MLP` | 500 | 48W-95L-357T | -1.85pt | [-2.65, -1.07]pt | -4.73 (143) | 2.25e-06 |
| `12st_b4` | `MPNN_vs_Random` | 500 | 137W-74L-289T | +1.60pt | [+0.73, +2.48]pt | +3.56 (211) | 0.0004 |
| `12st_b4` | `MLP_vs_Random` | 500 | 153W-37L-310T | +3.45pt | [+2.58, +4.32]pt | +7.83 (190) | 4.77e-15 |
| `12st_b4` | `Linear_vs_Random` | 500 | 151W-45L-304T | +3.20pt | [+2.35, +4.03]pt | +7.20 (196) | 5.83e-13 |
| `12st_b4` | `Static_vs_Random` | 500 | 123W-80L-297T | +1.25pt | [+0.32, +2.17]pt | +2.38 (203) | 0.0173 |
| `12st_b4` | `MPNN_vs_Static` | 500 | 99W-82L-319T | +0.35pt | [-0.62, +1.25]pt | +0.76 (181) | 0.4465 |
| `12st_b4` | `MLP_vs_Static` | 500 | 92W-24L-384T | +2.20pt | [+1.58, +2.87]pt | +6.64 (116) | 3.17e-11 |
| `12st_b4` | `Linear_vs_Static` | 500 | 87W-22L-391T | +1.95pt | [+1.37, +2.58]pt | +6.00 (109) | 2.01e-09 |
| `16st_b5` | `MLP_vs_Linear` | 500 | 65W-41L-394T | +0.63pt | [+0.17, +1.12]pt | +2.42 (106) | 0.0154 |
| `16st_b5` | `MPNN_vs_Linear` | 500 | 66W-97L-337T | -1.37pt | [-2.28, -0.47]pt | -3.18 (163) | 0.0015 |
| `16st_b5` | `MPNN_vs_MLP` | 500 | 57W-102L-341T | -2.00pt | [-2.90, -1.10]pt | -4.55 (159) | 5.24e-06 |
| `16st_b5` | `MPNN_vs_Random` | 500 | 133W-81L-286T | +2.02pt | [+0.92, +3.18]pt | +3.17 (214) | 0.0015 |
| `16st_b5` | `MLP_vs_Random` | 500 | 155W-45L-300T | +4.02pt | [+3.03, +5.03]pt | +7.58 (200) | 3.52e-14 |
| `16st_b5` | `Linear_vs_Random` | 500 | 153W-58L-289T | +3.38pt | [+2.42, +4.37]pt | +6.53 (211) | 6.50e-11 |
| `16st_b5` | `Static_vs_Random` | 500 | 133W-72L-295T | +2.02pt | [+1.02, +3.03]pt | +3.72 (205) | 0.0002 |
| `16st_b5` | `MPNN_vs_Static` | 500 | 90W-93L-317T | -0.00pt | [-1.02, +1.02]pt | -0.07 (183) | 0.9406 |
| `16st_b5` | `MLP_vs_Static` | 500 | 89W-31L-380T | +2.00pt | [+1.37, +2.65]pt | +5.81 (120) | 6.36e-09 |
| `16st_b5` | `Linear_vs_Static` | 500 | 80W-42L-378T | +1.37pt | [+0.77, +2.00]pt | +4.16 (122) | 3.18e-05 |
| `24st_b6` | `MLP_vs_Linear` | 100 | 8W-3L-89T | +0.42pt | [-0.42, +1.25]pt | +1.22 (11) | 0.2242 |
| `24st_b6` | `MPNN_vs_Linear` | 100 | 7W-9L-84T | +0.08pt | [-1.17, +1.50]pt | -0.23 (16) | 0.8145 |
| `24st_b6` | `MPNN_vs_MLP` | 100 | 7W-13L-80T | -0.33pt | [-1.92, +1.33]pt | -0.91 (20) | 0.3651 |
| `24st_b6` | `MPNN_vs_Random` | 100 | 16W-6L-78T | +2.42pt | [+0.83, +4.17]pt | +2.79 (22) | 0.0052 |
| `24st_b6` | `MLP_vs_Random` | 100 | 17W-2L-81T | +2.75pt | [+0.92, +4.75]pt | +2.87 (19) | 0.0041 |
| `24st_b6` | `Linear_vs_Random` | 100 | 16W-2L-82T | +2.33pt | [+0.75, +4.08]pt | +2.87 (18) | 0.0041 |
| `24st_b6` | `Static_vs_Random` | 100 | 17W-2L-81T | +2.25pt | [+0.50, +4.00]pt | +2.57 (19) | 0.0103 |
| `24st_b6` | `MPNN_vs_Static` | 100 | 7W-9L-84T | +0.17pt | [-1.08, +1.67]pt | -0.05 (16) | 0.9583 |
| `24st_b6` | `MLP_vs_Static` | 100 | 7W-3L-90T | +0.50pt | [-0.42, +1.42]pt | +1.18 (10) | 0.2371 |
| `24st_b6` | `Linear_vs_Static` | 100 | 1W-1L-98T | +0.08pt | [-0.25, +0.50]pt | +0.00 (2) | 1.0000 |

## 3. 50-Epoch Learning-Curve & Overfitting Diagnostics (10-Seed Mean ± Std, Shared 8-World Val Split)

| Model | Ep 50 Train Loss | Ep 50 Val Loss | Loss Gap (Val-Train) | Ep 50 Train Acc | Ep 50 Val Acc | Acc Gap (Train-Val) | Best Val Loss Ep |
|---|---:|---:|---:|---:|---:|---:|---:|
| `LinearOrderGuide` | 0.3805 ± 0.0377 | 0.3421 ± 0.0266 | -0.0384 | 83.92% ± 2.44% | 85.42% ± 1.70% | -1.50pt | ep 49 (0.3414) |
| `MLP_TaskOrderGuide` | 0.2748 ± 0.0453 | 0.3441 ± 0.0512 | +0.0693 | 87.08% ± 2.41% | 86.04% ± 2.21% | +1.04pt | ep 28 (0.2962) |
| `MPNN_OrderGuide` | 0.2853 ± 0.3031 | 0.8293 ± 0.2881 | +0.5440 | 82.33% ± 21.44% | 71.46% ± 8.14% | +10.87pt | ep 15 (0.5864) |

### Selected Learning-Curve Checkpoints (Epochs 1, 5, 10, 20, 30, 40, 50)

| Model | Epoch | Train Loss | Val Loss | Train Acc | Val Acc |
|---|---:|---:|---:|---:|---:|
| `LinearOrderGuide` | 1 | 0.6347 ± 0.0111 | 0.6341 ± 0.0365 | 66.0% ± 3.8% | 70.0% ± 11.4% |
| `LinearOrderGuide` | 5 | 0.5329 ± 0.0253 | 0.4934 ± 0.0259 | 74.6% ± 3.0% | 80.3% ± 2.9% |
| `LinearOrderGuide` | 10 | 0.4911 ± 0.0294 | 0.4487 ± 0.0294 | 77.6% ± 1.6% | 81.6% ± 2.8% |
| `LinearOrderGuide` | 20 | 0.4439 ± 0.0332 | 0.3960 ± 0.0226 | 80.2% ± 2.0% | 84.2% ± 1.8% |
| `LinearOrderGuide` | 30 | 0.4151 ± 0.0349 | 0.3705 ± 0.0246 | 82.3% ± 1.7% | 84.7% ± 2.1% |
| `LinearOrderGuide` | 40 | 0.3951 ± 0.0368 | 0.3545 ± 0.0246 | 83.3% ± 2.2% | 84.9% ± 1.8% |
| `LinearOrderGuide` | 50 | 0.3805 ± 0.0377 | 0.3421 ± 0.0266 | 83.9% ± 2.4% | 85.4% ± 1.7% |
| `MLP_TaskOrderGuide` | 1 | 0.5978 ± 0.0238 | 0.5797 ± 0.0533 | 69.5% ± 3.2% | 72.5% ± 11.5% |
| `MLP_TaskOrderGuide` | 5 | 0.4343 ± 0.0567 | 0.3895 ± 0.0555 | 78.7% ± 5.3% | 82.4% ± 3.9% |
| `MLP_TaskOrderGuide` | 10 | 0.3633 ± 0.0476 | 0.3459 ± 0.0419 | 82.6% ± 3.4% | 85.0% ± 2.1% |
| `MLP_TaskOrderGuide` | 20 | 0.3180 ± 0.0576 | 0.3205 ± 0.0513 | 85.8% ± 3.1% | 86.4% ± 2.9% |
| `MLP_TaskOrderGuide` | 30 | 0.2870 ± 0.0483 | 0.2977 ± 0.0252 | 87.0% ± 2.6% | 88.4% ± 2.1% |
| `MLP_TaskOrderGuide` | 40 | 0.2823 ± 0.0495 | 0.3089 ± 0.0477 | 87.3% ± 2.8% | 87.5% ± 2.4% |
| `MLP_TaskOrderGuide` | 50 | 0.2748 ± 0.0453 | 0.3441 ± 0.0512 | 87.1% ± 2.4% | 86.0% ± 2.2% |
| `MPNN_OrderGuide` | 1 | 0.6990 ± 0.0147 | 0.7007 ± 0.0319 | 51.0% ± 3.5% | 50.9% ± 12.3% |
| `MPNN_OrderGuide` | 5 | 0.6531 ± 0.0510 | 0.6735 ± 0.0889 | 59.3% ± 8.0% | 60.7% ± 11.4% |
| `MPNN_OrderGuide` | 10 | 0.6262 ± 0.0961 | 0.6368 ± 0.0675 | 60.5% ± 10.1% | 62.0% ± 8.1% |
| `MPNN_OrderGuide` | 20 | 0.5501 ± 0.2009 | 0.6213 ± 0.0988 | 65.3% ± 16.5% | 66.5% ± 12.4% |
| `MPNN_OrderGuide` | 30 | 0.4367 ± 0.2416 | 0.6470 ± 0.1146 | 74.8% ± 18.2% | 70.7% ± 8.5% |
| `MPNN_OrderGuide` | 40 | 0.3321 ± 0.2901 | 0.7564 ± 0.2819 | 80.0% ± 20.8% | 71.9% ± 8.7% |
| `MPNN_OrderGuide` | 50 | 0.2853 ± 0.3031 | 0.8293 ± 0.2881 | 82.3% ± 21.4% | 71.5% ± 8.1% |
