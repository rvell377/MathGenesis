# MathGenesis v4.2: D1-D4 Transfer Benchmark & Break-Even Report

- Total elapsed: `620.165s`
- Budget per target: `1.5s` | Targets: `210` across `12` unseen schemas
- Part 1 Lean CLI: `cli_verified=True`, `used_axioms=[]`, `false_accepted=0`

## Part 1: 8-Condition Transfer Results

| Condition | Solved | Rate | Wall Time (s) | Mean Proof AST Nodes |
|---|---:|---:|---:|---:|
| `A` | 40/210 | **19.1%** | 0.9735 | 185.7 |
| `B` | 89/210 | **42.4%** | 13.7929 | 121.4 |
| `C` | 72/210 | **34.3%** | 5.4147 | 98.1 |
| `E` | 66/210 | **31.4%** | 2.7829 | 91.0 |
| `D1` | 0/210 | **0.0%** | 0.0178 | None |
| `D2` | 17/210 | **8.1%** | 1.5705 | 124.4 |
| `D3` | 89/210 | **42.4%** | 14.7371 | 121.4 |
| `D4` | 89/210 | **42.4%** | 16.1158 | 125.9 |

- D4 strategy breakdown: `{'D1': 0, 'D2': 17, 'D3': 72, 'none': 121}`

### Pairwise Comparisons (Exact Two-Sided McNemar + 2,000 Paired Bootstrap 95% CI)

| Comparison | A vs B Solved | Discordant (a_only, b_only) | Diff (95% CI) | Two-Sided McNemar p |
|---|---:|---:|---:|---:|
| `D2_vs_D1` | 17 vs 0 | (17, 0) | +0.0810 [+0.0476, +0.1190] | `1.53e-05` |
| `D3_vs_B` | 89 vs 89 | (0, 0) | +0.0000 [+0.0000, +0.0000] | `1.000000` |
| `D4_vs_B` | 89 vs 89 | (0, 0) | +0.0000 [+0.0000, +0.0000] | `1.000000` |
| `D4_vs_E` | 89 vs 66 | (23, 0) | +0.1095 [+0.0714, +0.1524] | `2.38e-07` |
| `D2_vs_E` | 17 vs 66 | (1, 50) | -0.2333 [-0.2905, -0.1762] | `4.62e-14` |

## Part 2: Multi-Order Break-Even Distribution & Non-Oracle Base-Axiom Speedup

- Schemas: `K=100` | Permutations: `20` | Formation time: `5.0236s`
- Base axiom time (full discovery): mean `5.12818s` -> **TRUE non-oracle bundle-guided** (decl+ops+obs-screening+all failed/proved induction): mean `0.47534s` (speedup `10.789x`)
- Non-oracle bundle axiom attempts/proved/matched bundles: `2484` attempted / `1067` proved / `0` matched bundles
- Solved counts: `D=428`, `E=416`
- Marginal transfer K*: `median=47.0`, `IQR=[44.0, 51.25]`, `min=39`, `max=57`, `crossing=100.0%`
- Total end-to-end K* (shared full base): `median=47.0`, `IQR=[44.0, 51.25]`, `min=39`, `max=57`, `crossing=100.0%`
- Total end-to-end K* (TRUE non-oracle guided base for D vs full base for E): `median=1.5`, `IQR=[1.0, 2.0]`, `min=1`, `max=3`, `crossing=100.0%`
- Part 2 Lean CLI: `cli_verified=True`, `used_axioms=[]`, `false_accepted=0`
