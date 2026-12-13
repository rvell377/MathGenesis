# Audit Track 3: Five-Strategy Task-Ordering Baselines Benchmark (`Reality-B`)

- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)
- **Protocol**: 24 train worlds (8-state, `step_budget=3`) x 2 seeds; 30 unseen eval worlds x 2 seeds = **60 eval worlds per setting** on the exact same full Lv3 task sets
- **Verification**: `false_accepted = 0`, `any_axioms = False`, `cli_verified_worlds = 20/60` per setting (10/30 per seed x 5 strategies = 100 CLI runs/setting, all PASS=True)
- **Total Wall Time**: `427.07s`

## Reality-B_12st_b4 (60 Unseen Eval Worlds, `cli_verified_worlds=20/60`, `196.87s`)

| Strategy | Solve% | Pooled | vs Random (pt) | W-L-T vs Random | vs Linear (pt) | W-L-T vs Linear | Mean CEGAR Steps | Total Composes | False Acc |
|---|---:|---|---:|---|---:|---|---:|---:|---:|
| `RandomOrder` | **85.97%** | 619/720 | +0.00 | 0W-0L-60T | -2.64 | 8W-19L-33T | 16.38 | 86 | 0 |
| `StaticHeuristicOrder` | **84.72%** | 610/720 | -1.25 | 13W-15L-32T | -3.89 | 3W-18L-39T | 17.08 | 100 | 0 |
| `FeatureBucketGreedyOrder` | **87.22%** | 628/720 | +1.25 | 15W-10L-35T | -1.39 | 10W-17L-33T | 15.82 | 100 | 0 |
| `LinearOrderGuide` | **88.61%** | 638/720 | +2.64 | 19W-8L-33T | +0.00 | 0W-0L-60T | 15.43 | 113 | 0 |
| `MLP_TaskOrderGuide` | **89.03%** | 641/720 | +3.06 | 18W-5L-37T | +0.42 | 8W-5L-47T | 15.33 | 112 | 0 |

- **MLP pairwise W-L-T vs all baselines**: `{'RandomOrder': '18W-5L-37T', 'StaticHeuristicOrder': '19W-3L-38T', 'FeatureBucketGreedyOrder': '17W-7L-36T', 'LinearOrderGuide': '8W-5L-47T'}`

### Per-Seed Breakdown

| Seed | RandomOrder | StaticHeuristicOrder | FeatureBucketGreedyOrder | LinearOrderGuide | MLP_TaskOrderGuide | CLI Worlds |
|---:|---:|---:|---:|---:|---:|---:|
| 0 (s=42) | 83.61% | 81.11% | 86.94% | 85.56% | **86.39%** | 10/30 |
| 1 (s=137) | 88.33% | 88.33% | 87.50% | 91.67% | **91.67%** | 10/30 |

## Reality-B_16st_b5 (60 Unseen Eval Worlds, `cli_verified_worlds=20/60`, `180.86s`)

| Strategy | Solve% | Pooled | vs Random (pt) | W-L-T vs Random | vs Linear (pt) | W-L-T vs Linear | Mean CEGAR Steps | Total Composes | False Acc |
|---|---:|---|---:|---|---:|---|---:|---:|---:|
| `RandomOrder` | **76.81%** | 553/720 | +0.00 | 0W-0L-60T | -4.17 | 5W-17L-38T | 26.57 | 105 | 0 |
| `StaticHeuristicOrder` | **79.03%** | 569/720 | +2.22 | 16W-9L-35T | -1.94 | 3W-11L-46T | 25.45 | 113 | 0 |
| `FeatureBucketGreedyOrder` | **76.25%** | 549/720 | -0.56 | 12W-13L-35T | -4.72 | 7W-17L-36T | 26.87 | 110 | 0 |
| `LinearOrderGuide` | **80.97%** | 583/720 | +4.17 | 17W-5L-38T | +0.00 | 0W-0L-60T | 24.35 | 122 | 0 |
| `MLP_TaskOrderGuide` | **79.44%** | 572/720 | +2.64 | 16W-9L-35T | -1.53 | 4W-13L-43T | 25.13 | 117 | 0 |

- **MLP pairwise W-L-T vs all baselines**: `{'RandomOrder': '16W-9L-35T', 'StaticHeuristicOrder': '9W-9L-42T', 'FeatureBucketGreedyOrder': '16W-11L-33T', 'LinearOrderGuide': '4W-13L-43T'}`

### Per-Seed Breakdown

| Seed | RandomOrder | StaticHeuristicOrder | FeatureBucketGreedyOrder | LinearOrderGuide | MLP_TaskOrderGuide | CLI Worlds |
|---:|---:|---:|---:|---:|---:|---:|
| 0 (s=42) | 73.61% | 75.56% | 73.89% | 76.94% | **75.83%** | 10/30 |
| 1 (s=137) | 80.00% | 82.50% | 78.61% | 85.00% | **83.06%** | 10/30 |

