# MathGenesis v4.1 Fix 5: Head-to-Head vs QuickSpec 2 / Hipster Baseline

- **Foundation**: `F1` (zero classical axioms, `any_axioms = False`)
- **Independent Lean 4.24.0 CLI Verification**: `54 / 54` files passed (`all_cli_verified = True`)
- **Falsification Check**: `false_tested = 207`, `false_accepted = 0`
- **Schemas**: `18` total (`6` standard + `12` developer-isolated unknown from `sha256("v41_developer_isolated_unknown_worlds_2026")`)
- **Matched Wall-Clock Budgets**: `(5, 15, 30)` seconds per schema
- **Total Held-Out Complex Equations (size 6–11)**: `439`
- **Total Elapsed Time**: `355.1s`

## All 18 Schemas (6 Standard + 12 Unknown)

| Budget | System | Proved Discovery Thms | Concepts (`phi`) | Held-Out Solved | Held-Out Rate | Kernel Calls | Ind Attempts | Mean Wall Time |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 5s | `QuickSpec_Hipster_Baseline` | 652 | 0 | 128/439 | **29.2%** | 652 | 29985 | 3.60s |
| 5s | `MathGenesis_v3_Gen` | 669 | 0 | 133/439 | **30.3%** | 669 | 30350 | 3.79s |
| 5s | `MathGenesis_v4_Concept` | 791 | 80 | 143/439 | **32.6%** | 953 | 27216 | 4.21s |
| 15s | `QuickSpec_Hipster_Baseline` | 683 | 0 | 128/439 | **29.2%** | 683 | 33746 | 4.44s |
| 15s | `MathGenesis_v3_Gen` | 686 | 0 | 133/439 | **30.3%** | 686 | 33704 | 4.72s |
| 15s | `MathGenesis_v4_Concept` | 847 | 80 | 143/439 | **32.6%** | 1009 | 33354 | 6.19s |
| 30s | `QuickSpec_Hipster_Baseline` | 683 | 0 | 128/439 | **29.2%** | 683 | 33746 | 4.61s |
| 30s | `MathGenesis_v3_Gen` | 686 | 0 | 133/439 | **30.3%** | 686 | 33704 | 4.85s |
| 30s | `MathGenesis_v4_Concept` | 847 | 80 | 143/439 | **32.6%** | 1009 | 33354 | 6.37s |

### Paired Win-Loss-Tie (Held-Out Solved per Schema — All 18 Schemas (6 Standard + 12 Unknown))

| Budget | Comparison | Wins | Losses | Ties |
|---:|---|---:|---:|---:|
| 5s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 4 | 0 | 14 |
| 5s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 2 | 0 | 16 |
| 5s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 16 |
| 15s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 4 | 0 | 14 |
| 15s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 2 | 0 | 16 |
| 15s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 16 |
| 30s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 4 | 0 | 14 |
| 30s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 2 | 0 | 16 |
| 30s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 16 |

## 6 Standard Reality-C Schemas

| Budget | System | Proved Discovery Thms | Concepts (`phi`) | Held-Out Solved | Held-Out Rate | Kernel Calls | Ind Attempts | Mean Wall Time |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 5s | `QuickSpec_Hipster_Baseline` | 199 | 0 | 74/139 | **53.2%** | 199 | 7761 | 3.76s |
| 5s | `MathGenesis_v3_Gen` | 215 | 0 | 74/139 | **53.2%** | 215 | 8746 | 4.05s |
| 5s | `MathGenesis_v4_Concept` | 283 | 22 | 84/139 | **60.4%** | 327 | 6855 | 4.21s |
| 15s | `QuickSpec_Hipster_Baseline` | 230 | 0 | 74/139 | **53.2%** | 230 | 11522 | 6.25s |
| 15s | `MathGenesis_v3_Gen` | 231 | 0 | 74/139 | **53.2%** | 231 | 11522 | 6.27s |
| 15s | `MathGenesis_v4_Concept` | 326 | 22 | 84/139 | **60.4%** | 370 | 11172 | 9.29s |
| 30s | `QuickSpec_Hipster_Baseline` | 230 | 0 | 74/139 | **53.2%** | 230 | 11522 | 6.77s |
| 30s | `MathGenesis_v3_Gen` | 231 | 0 | 74/139 | **53.2%** | 231 | 11522 | 6.68s |
| 30s | `MathGenesis_v4_Concept` | 326 | 22 | 84/139 | **60.4%** | 370 | 11172 | 9.84s |

### Paired Win-Loss-Tie (Held-Out Solved per Schema — 6 Standard Reality-C Schemas)

| Budget | Comparison | Wins | Losses | Ties |
|---:|---|---:|---:|---:|
| 5s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 4 |
| 5s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 2 | 0 | 4 |
| 5s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 0 | 0 | 6 |
| 15s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 4 |
| 15s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 2 | 0 | 4 |
| 15s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 0 | 0 | 6 |
| 30s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 4 |
| 30s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 2 | 0 | 4 |
| 30s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 0 | 0 | 6 |

## 12 Developer-Isolated Unknown Hash-Generated Schemas

| Budget | System | Proved Discovery Thms | Concepts (`phi`) | Held-Out Solved | Held-Out Rate | Kernel Calls | Ind Attempts | Mean Wall Time |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 5s | `QuickSpec_Hipster_Baseline` | 453 | 0 | 54/300 | **18.0%** | 453 | 22224 | 3.53s |
| 5s | `MathGenesis_v3_Gen` | 454 | 0 | 59/300 | **19.7%** | 454 | 21604 | 3.66s |
| 5s | `MathGenesis_v4_Concept` | 508 | 58 | 59/300 | **19.7%** | 626 | 20361 | 4.20s |
| 15s | `QuickSpec_Hipster_Baseline` | 453 | 0 | 54/300 | **18.0%** | 453 | 22224 | 3.54s |
| 15s | `MathGenesis_v3_Gen` | 455 | 0 | 59/300 | **19.7%** | 455 | 22182 | 3.94s |
| 15s | `MathGenesis_v4_Concept` | 521 | 58 | 59/300 | **19.7%** | 639 | 22182 | 4.64s |
| 30s | `QuickSpec_Hipster_Baseline` | 453 | 0 | 54/300 | **18.0%** | 453 | 22224 | 3.54s |
| 30s | `MathGenesis_v3_Gen` | 455 | 0 | 59/300 | **19.7%** | 455 | 22182 | 3.94s |
| 30s | `MathGenesis_v4_Concept` | 521 | 58 | 59/300 | **19.7%** | 639 | 22182 | 4.64s |

### Paired Win-Loss-Tie (Held-Out Solved per Schema — 12 Developer-Isolated Unknown Hash-Generated Schemas)

| Budget | Comparison | Wins | Losses | Ties |
|---:|---|---:|---:|---:|
| 5s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 10 |
| 5s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 0 | 0 | 12 |
| 5s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 10 |
| 15s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 10 |
| 15s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 0 | 0 | 12 |
| 15s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 10 |
| 30s | `MathGenesis_v4_Concept_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 10 |
| 30s | `MathGenesis_v4_Concept_vs_MathGenesis_v3_Gen` | 0 | 0 | 12 |
| 30s | `MathGenesis_v3_Gen_vs_QuickSpec_Hipster_Baseline` | 2 | 0 | 10 |

## Per-Schema Breakdown at 30s Budget

| # | Group | Arity Sig | Ops | HeldOut | QuickSpec+Hipster | MG v3_Gen | MG v4_Concept | Concepts | CLI OK |
|---:|---|---|---:|---:|---:|---:|---:|---:|:---:|
| 0 | standard | `(0, 1)` | 2 | 15 | 15 (8 thms) | 15 (9 thms) | **15** (9 thms) | 0 | PASS |
| 1 | standard | `(0, 2)` | 8 | 24 | 21 (33 thms) | 21 (33 thms) | **21** (41 thms) | 3 | PASS |
| 2 | standard | `(0, 1, 1)` | 8 | 25 | 15 (58 thms) | 15 (58 thms) | **17** (86 thms) | 4 | PASS |
| 3 | standard | `(0, 1, 2)` | 8 | 25 | 12 (56 thms) | 12 (56 thms) | **12** (66 thms) | 5 | PASS |
| 4 | standard | `(0, 2, 2)` | 8 | 25 | 5 (36 thms) | 5 (36 thms) | **5** (43 thms) | 5 | PASS |
| 5 | standard | `(0, 1, 1, 1)` | 8 | 25 | 6 (39 thms) | 6 (39 thms) | **14** (81 thms) | 5 | PASS |
| 6 | unknown | `(0, 1, 1, 1, 2)` | 8 | 25 | 0 (31 thms) | 0 (31 thms) | **0** (37 thms) | 5 | PASS |
| 7 | unknown | `(0, 2, 2, 2, 3)` | 8 | 25 | 2 (16 thms) | 2 (16 thms) | **2** (16 thms) | 4 | PASS |
| 8 | unknown | `(0, 1, 3)` | 8 | 25 | 12 (63 thms) | 14 (66 thms) | **14** (80 thms) | 5 | PASS |
| 9 | unknown | `(0, 1, 2, 2, 2)` | 8 | 25 | 0 (24 thms) | 0 (24 thms) | **0** (30 thms) | 5 | PASS |
| 10 | unknown | `(0, 0, 1, 2, 3)` | 8 | 25 | 3 (44 thms) | 3 (44 thms) | **3** (45 thms) | 5 | PASS |
| 11 | unknown | `(0, 0, 1, 1, 2)` | 8 | 25 | 8 (52 thms) | 8 (52 thms) | **8** (59 thms) | 5 | PASS |
| 12 | unknown | `(0, 0, 0, 1, 3)` | 8 | 25 | 10 (62 thms) | 10 (62 thms) | **10** (69 thms) | 5 | PASS |
| 13 | unknown | `(0, 2, 3)` | 8 | 25 | 5 (36 thms) | 5 (36 thms) | **5** (43 thms) | 5 | PASS |
| 14 | unknown | `(0, 1, 2, 2)` | 8 | 25 | 3 (29 thms) | 3 (29 thms) | **3** (34 thms) | 5 | PASS |
| 15 | unknown | `(0, 2, 3, 3, 3)` | 8 | 25 | 2 (16 thms) | 2 (16 thms) | **2** (16 thms) | 4 | PASS |
| 16 | unknown | `(0, 0, 1, 2)` | 8 | 25 | 3 (44 thms) | 3 (44 thms) | **3** (50 thms) | 5 | PASS |
| 17 | unknown | `(0, 1, 2, 3)` | 8 | 25 | 6 (36 thms) | 9 (35 thms) | **9** (42 thms) | 5 | PASS |

