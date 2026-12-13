# Phase 4 (v4.0-final) Track 3: 5-Seed MPNN vs Linear vs MLP + Learning Curves (`Reality-B`)

- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)
- **Protocol**: 5 independent seeds (`0..4`), trained on 24 `12st_b4` worlds/seed, evaluated on 30 unseen worlds/seed at `12st_b4` and `16st_b5` (150 eval world-runs per setting).
- **Verification**: `false_accepted = 0`, `any_axioms = False`, `cli_verified = 80/80` (100% independent `lake env lean`)
- **Total Wall Time**: `838.03s`

## 5-Seed Held-Out Lv3 Solve Rates (Mean ± Std)

| Setting | Strategy | Mean ± Std | Pooled (150 worlds) | Paired vs Random |
|---|---|---:|---:|---|
| `12st_b4` | `RandomOrder` | **77.89% ± 0.97%** | 1402/1800 | 0W-0L-150T |
| `12st_b4` | `LinearOrderGuide` | **80.28% ± 0.52%** | 1445/1800 | 41W-13L-96T |
| `12st_b4` | `MLP_TaskOrderGuide` | **80.72% ± 0.25%** | 1453/1800 | 44W-13L-93T |
| `12st_b4` | `MPNN_OrderGuide` | **78.33% ± 1.71%** | 1410/1800 | 35W-30L-85T |
| `16st_b5` | `RandomOrder` | **70.22% ± 1.46%** | 1264/1800 | 0W-0L-150T |
| `16st_b5` | `LinearOrderGuide` | **73.61% ± 0.85%** | 1325/1800 | 51W-23L-76T |
| `16st_b5` | `MLP_TaskOrderGuide` | **75.61% ± 0.72%** | 1361/1800 | 55W-15L-80T |
| `16st_b5` | `MPNN_OrderGuide` | **73.89% ± 1.14%** | 1330/1800 | 48W-16L-86T |

## Pairwise W-L-T Comparisons (Pooled 150 Eval World-Runs)

- **`12st_b4`**: MPNN vs Random `35W-30L-85T`, MPNN vs Linear `9W-35L-106T`, MPNN vs MLP `11W-39L-100T`, Linear vs MLP `5W-11L-134T`
- **`16st_b5`**: MPNN vs Random `48W-16L-86T`, MPNN vs Linear `32W-28L-90T`, MPNN vs MLP `27W-27L-96T`, Linear vs MLP `7W-22L-121T`

## Learning-Curve Overfitting Diagnostics (5-Seed Mean, Epoch 25 vs Best Val Epoch)

| Model | Final Train Loss | Final Val Loss | Loss Gap (Val-Train) | Final Train Acc | Final Val Acc | Acc Gap (Train-Val) | Best Val Ep |
|---|---:|---:|---:|---:|---:|---:|---:|
| `LinearOrderGuide` | 0.4271 | 0.3777 | -0.0494 | 80.83% | 84.59% | -3.76pt | ep 25 (0.3777) |
| `MLP_TaskOrderGuide` | 0.3314 | 0.3515 | +0.0201 | 85.14% | 83.54% | +1.60pt | ep 24 (0.2948) |
| `MPNN_OrderGuide` | 0.5016 | 0.6635 | +0.1619 | 67.92% | 62.92% | +5.00pt | ep 22 (0.5983) |

### Selected Learning-Curve Checkpoints (Epochs 1, 5, 10, 15, 20, 25)

| Model | Epoch | Train Loss | Val Loss | Train Acc | Val Acc |
|---|---:|---:|---:|---:|---:|
| `LinearOrderGuide` | 1 | 0.6327 ± 0.0133 | 0.6193 ± 0.0152 | 67.8% | 75.4% |
| `LinearOrderGuide` | 5 | 0.5284 ± 0.0339 | 0.4891 ± 0.0309 | 75.7% | 81.5% |
| `LinearOrderGuide` | 10 | 0.4872 ± 0.0402 | 0.4450 ± 0.0352 | 78.3% | 81.2% |
| `LinearOrderGuide` | 15 | 0.4610 ± 0.0434 | 0.4147 ± 0.0319 | 79.1% | 83.3% |
| `LinearOrderGuide` | 20 | 0.4421 ± 0.0459 | 0.3949 ± 0.0296 | 80.9% | 84.0% |
| `LinearOrderGuide` | 25 | 0.4271 ± 0.0480 | 0.3777 ± 0.0277 | 80.8% | 84.6% |
| `MLP_TaskOrderGuide` | 1 | 0.5927 ± 0.0291 | 0.5659 ± 0.0435 | 71.2% | 78.1% |
| `MLP_TaskOrderGuide` | 5 | 0.4218 ± 0.0564 | 0.3924 ± 0.0605 | 79.8% | 83.1% |
| `MLP_TaskOrderGuide` | 10 | 0.3718 ± 0.0605 | 0.3662 ± 0.0456 | 82.3% | 83.8% |
| `MLP_TaskOrderGuide` | 15 | 0.3348 ± 0.0645 | 0.3107 ± 0.0251 | 85.1% | 86.7% |
| `MLP_TaskOrderGuide` | 20 | 0.3209 ± 0.0540 | 0.3218 ± 0.0293 | 85.6% | 86.7% |
| `MLP_TaskOrderGuide` | 25 | 0.3314 ± 0.0787 | 0.3515 ± 0.0611 | 85.1% | 83.5% |
| `MPNN_OrderGuide` | 1 | 0.7038 ± 0.0188 | 0.7200 ± 0.0310 | 49.3% | 43.8% |
| `MPNN_OrderGuide` | 5 | 0.6316 ± 0.0597 | 0.6207 ± 0.0639 | 62.6% | 68.1% |
| `MPNN_OrderGuide` | 10 | 0.6413 ± 0.0566 | 0.6274 ± 0.0716 | 59.1% | 60.0% |
| `MPNN_OrderGuide` | 15 | 0.5808 ± 0.1639 | 0.6054 ± 0.1073 | 63.2% | 66.2% |
| `MPNN_OrderGuide` | 20 | 0.5845 ± 0.1811 | 0.6676 ± 0.0595 | 63.2% | 62.3% |
| `MPNN_OrderGuide` | 25 | 0.5016 ± 0.2801 | 0.6635 ± 0.1221 | 67.9% | 62.9% |
