# MathGenesis Overnight Autonomous Suite v3 — Master Report

- **Total Wall Time**: `0.01` minutes (`0.00` hours) | **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO pretrained weights)
- **Track Timings (min)**: `{'track1_reality_c': 9.79, 'track2_cegar_scaling': 15.72, 'track3a_true_search_guide': 21.13, 'track3b_300gen_curriculum': 19.93, 'track4a_h1_200w': 70.69, 'track4b_b2_neural_60x60': 24.91, 'track5_non_reducibility_audit': 0.01}`

## Track 1: Reality-C Infinite Inductive Large-Scale (6 Explore + 3 Unseen Infinite Schemas)

| Condition | Proposals | Infinite Thms | Auto Lemmas | Multi-Op | Existentials | Homomorphisms | Bundles | Abstract Thms | Unseen Inst | Unseen Transfers | Ind Var Attempts | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `R0_no_induction` | 250 | **0** | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 0 | PASS |
| `R1_induction_only` | 250 | **63** | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 486 | PASS |
| `R2_full_abstraction` | 250 | **220** | 41 | 206 | 18 | 4 | 6 | 24 | 6 | **24** | 829 | PASS |
| `R3_neural_guide (5s)` | - | **221.4** | 42.4 | 206.0 | 20.4 | 4.0 | - | 24.0 | - | **24.0** | **816.0** (vs R2: 829) | PASS |

## Track 2: Budgeted CEGAR Contrasting Realities Scaling (ZERO BFS Oracle, 25 Worlds Each)

| Size/Budget | Reality | Cond | Lv2 ActionEq% | Lv3 ∞-Unreach% | Mean Invs | Reuses | Complements | Composes | MDL AST | Lean ms | False Acc | CLI |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `8st_b4` | `Reality-A` | `C0` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 1020 | 4.48 | 0 | PASS |
| `8st_b4` | `Reality-A` | `C1` | 100.0% | **100.0%** | 8.00 | 0.00 | 0.00 | 0.00 | 5228 | 20.77 | 0 | PASS |
| `8st_b4` | `Reality-A` | `C2` | 100.0% | **100.0%** | 2.00 | 6.00 | 1.00 | 0.00 | 2949 | 11.01 | 0 | PASS |
| `8st_b4` | `Reality-B` | `C0` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 917 | 4.36 | 0 | PASS |
| `8st_b4` | `Reality-B` | `C1` | 100.0% | **97.5%** | 7.80 | 0.00 | 0.00 | 0.00 | 5250 | 20.26 | 0 | PASS |
| `8st_b4` | `Reality-B` | `C2` | 100.0% | **99.0%** | 2.96 | 4.96 | 0.24 | 0.64 | 3242 | 11.92 | 0 | PASS |
| `8st_b4` | `Reality-D` | `C0` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 304 | 2.12 | 0 | PASS |
| `8st_b4` | `Reality-D` | `C1` | 100.0% | **40.0%** | 0.56 | 0.00 | 0.00 | 0.00 | 548 | 3.11 | 0 | PASS |
| `8st_b4` | `Reality-D` | `C2` | 100.0% | **40.0%** | 0.08 | 0.48 | 0.00 | 0.00 | 393 | 2.27 | 0 | PASS |
| `12st_b5` | `Reality-A` | `C0` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 1348 | 5.15 | 0 | PASS |
| `12st_b5` | `Reality-A` | `C1` | 100.0% | **100.0%** | 8.00 | 0.00 | 0.00 | 0.00 | 6676 | 24.17 | 0 | PASS |
| `12st_b5` | `Reality-A` | `C2` | 100.0% | **100.0%** | 2.00 | 6.00 | 1.00 | 0.00 | 3523 | 11.92 | 0 | PASS |
| `12st_b5` | `Reality-B` | `C0` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 492 | 2.77 | 0 | PASS |
| `12st_b5` | `Reality-B` | `C1` | 100.0% | **76.5%** | 6.12 | 0.00 | 0.00 | 0.00 | 4950 | 20.30 | 0 | PASS |
| `12st_b5` | `Reality-B` | `C2` | 100.0% | **93.0%** | 2.84 | 4.60 | 0.04 | 1.28 | 3115 | 13.81 | 0 | PASS |
| `12st_b5` | `Reality-D` | `C0` | N/A | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 270 | 2.38 | 0 | PASS |
| `12st_b5` | `Reality-D` | `C1` | N/A | **23.4%** | 0.60 | 0.00 | 0.00 | 0.00 | 598 | 3.83 | 0 | PASS |
| `12st_b5` | `Reality-D` | `C2` | N/A | **25.0%** | 0.12 | 0.52 | 0.00 | 0.04 | 413 | 2.68 | 0 | PASS |
| `16st_b6` | `Reality-A` | `C0` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 1658 | 8.13 | 0 | PASS |
| `16st_b6` | `Reality-A` | `C1` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 1658 | 7.73 | 0 | PASS |
| `16st_b6` | `Reality-A` | `C2` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 1599 | 8.32 | 0 | PASS |
| `16st_b6` | `Reality-B` | `C0` | 100.0% | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 411 | 2.91 | 0 | PASS |
| `16st_b6` | `Reality-B` | `C1` | 100.0% | **59.0%** | 4.72 | 0.00 | 0.00 | 0.00 | 4595 | 16.69 | 0 | PASS |
| `16st_b6` | `Reality-B` | `C2` | 100.0% | **83.0%** | 2.60 | 4.04 | 0.04 | 1.44 | 3127 | 14.05 | 0 | PASS |
| `16st_b6` | `Reality-D` | `C0` | N/A | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 303 | 2.31 | 0 | PASS |
| `16st_b6` | `Reality-D` | `C1` | N/A | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 303 | 2.38 | 0 | PASS |
| `16st_b6` | `Reality-D` | `C2` | N/A | **0.0%** | 0.00 | 0.00 | 0.00 | 0.00 | 303 | 2.46 | 0 | PASS |

## Track 3A: C3 True Search-Guide (Identical Full Lv3 Task Sets, NO Cherry-Picking, 30 Worlds x 3 Seeds)

| Suite | Random Solve% | TaskOrder Guide% | FullStep Guide% | Composes (Rnd/Task/Full) | CEGAR Steps (Rnd/Full) | TaskOrder W-L-T | FullStep W-L-T | False Acc | CLI |
|---|---:|---:|---:|---|---|---|---|---:|---|
| `Reality-B_12st_b4` | 80.6% | **84.5%** | **84.5%** | 138/164/164 | 1711/1596 | 28W-10L-52T | 28W-10L-52T | 0 | PASS |
| `Reality-B_16st_b5` | 66.9% | **71.1%** | **71.1%** | 141/153/153 | 2839/2699 | 27W-9L-54T | 27W-9L-54T | 0 | PASS |
| `Reality-A_12st_b4` | 0.0% | **0.0%** | **0.0%** | 0/0/0 | 4505/4580 | 0W-0L-90T | 0W-0L-90T | 0 | PASS |
| `Reality-D_12st_b4` | 3.3% | **3.3%** | **3.3%** | 2/2/2 | 1477/1547 | 0W-0L-90T | 0W-0L-90T | 0 | PASS |

## Track 3B: 300-Gen Exogenous Curriculum x 5 Seeds (Zero Intrinsic Rewards)

| Eval Split | N0 Random (mean ± std) | N1 Neural (mean ± std) | Paired W-L-T | CLI |
|---|---|---|---|---|
| `unseen_8st` (8st) | 27.2% ± 0.0% | **69.4% ± 0.7%** | 130W-0L-20T | PASS |
| `unseen_12st` (12st) | 22.2% ± 0.0% | **67.5% ± 0.7%** | 140W-0L-10T | PASS |
| `unseen_16st` (16st) | 23.9% ± 0.0% | **70.6% ± 2.0%** | 144W-0L-6T | PASS |
| `oos_24st` (24st) | 27.8% ± 0.0% | **64.8% ± 2.1%** | 133W-4L-13T | PASS |

## Track 4A: Stage 1 Large-Sample H1 Phase Diagram (Up to 200 Worlds)

| Suite | Cond | All Solve% | Unseen Props% | Unseen Ops% | OOS% | False Acc | Total(s) | Lib AST | CLI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `cliff16_80worlds` | `B0` | 83.6% | 83.8% | 70.9% | 94.7% | 0 | 2.06 | 18864 | PASS |
| `cliff16_80worlds` | `B1` | 91.5% | 96.5% | 70.9% | 94.7% | 0 | 5.04 | 32957 | PASS |
| `cliff16_80worlds` | `B2` | 91.7% | 96.5% | 71.9% | 94.7% | 0 | 8.06 | 41198 | PASS |
| `cliff27_60worlds` | `B0` | 98.7% | 100.0% | 100.0% | 93.6% | 0 | 2.48 | 30228 | PASS |
| `cliff27_60worlds` | `B1` | 98.7% | 100.0% | 100.0% | 93.6% | 0 | 5.53 | 38901 | PASS |
| `cliff27_60worlds` | `B2` | 98.7% | 100.0% | 100.0% | 93.6% | 0 | 9.27 | 48098 | PASS |
| `oos5_cliff25_60worlds` | `B0` | 83.2% | 82.8% | 73.1% | 98.6% | 0 | 1.94 | 19537 | PASS |
| `oos5_cliff25_60worlds` | `B1` | 91.5% | 95.3% | 73.1% | 98.6% | 0 | 5.08 | 34520 | PASS |
| `oos5_cliff25_60worlds` | `B2` | 91.6% | 95.3% | 74.0% | 98.6% | 0 | 8.68 | 42674 | PASS |

## Track 4B: B2_neural Exogenous Theory-Fit Filter (60 Train -> 60 Unseen Eval Worlds)

| Mode | All Solve% | Unseen Ops% | False Acc | Mean Util(s) | Lean Calls | Lean ms | Skipped | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `B2_all` | 91.1% | 72.4% | 0 | 2.906 | 200.4 | 38.34 | 0.00 | PASS |
| `B2_neural` | 91.1% | 72.2% | 0 | 2.389 | 174.8 | 33.95 | 20.08 | PASS |

## Track 5: Model-Theoretic Non-Reducibility Audit (Offline Only)

- **Reality-C (Infinite Inductive)**: Total Theories=`6`, Reducible to Standard Variety=`6`, Genuinely Non-Reducible=`0` (`0.0%`)
- **Stage 1 H1 (`cliff16_80worlds`)**: Total Theories=`160`, Reducible to Standard Variety=`114`, Genuinely Non-Reducible=`46` (`28.7%`)
