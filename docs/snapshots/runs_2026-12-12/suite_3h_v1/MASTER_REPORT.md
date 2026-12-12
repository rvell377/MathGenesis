# MathGenesis 3-Hour Autonomous Experimental Suite — Master Report

- **Total Wall Time**: `43.37` minutes | **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)

## Track 1: Stage 1 Large-Sample H1 Phase Diagram (`B0` vs `B1` vs `B2`, unused-var laws dropped)

| Suite | Condition | All Solve% | Unseen Props% | Unseen Ops% | OOS% | False Acc | Form(s) | Util(s) | Total(s) | Lib AST | CLI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `cliff16_40worlds` | `B0` | 83.2% | 83.0% | 72.3% | 94.4% | 0 | 0.49 | 1.58 | 2.07 | 19024 | PASS |
| `cliff16_40worlds` | `B1` | 91.3% | 95.7% | 72.3% | 94.4% | 0 | 2.32 | 2.64 | 4.96 | 33784 | PASS |
| `cliff16_40worlds` | `B2` | 91.4% | 95.7% | 72.6% | 94.7% | 0 | 4.85 | 4.59 | 9.44 | 43000 | PASS |
| `cliff27_40worlds` | `B0` | 98.8% | 100.0% | 100.0% | 94.4% | 0 | 0.48 | 2.12 | 2.60 | 30301 | PASS |
| `cliff27_40worlds` | `B1` | 98.8% | 100.0% | 100.0% | 94.4% | 0 | 2.41 | 3.05 | 5.46 | 39276 | PASS |
| `cliff27_40worlds` | `B2` | 98.8% | 100.0% | 100.0% | 94.7% | 0 | 4.81 | 4.86 | 9.67 | 48432 | PASS |
| `oos5_cliff25_20worlds` | `B0` | 83.9% | 84.2% | 72.8% | 99.0% | 0 | 0.38 | 1.51 | 1.89 | 19871 | PASS |
| `oos5_cliff25_20worlds` | `B1` | 91.9% | 96.5% | 72.8% | 99.0% | 0 | 2.48 | 2.69 | 5.17 | 34876 | PASS |
| `oos5_cliff25_20worlds` | `B2` | 92.0% | 96.5% | 73.6% | 99.0% | 0 | 3.98 | 4.49 | 8.47 | 42892 | PASS |

## Track 2: Stage 2 Multi-Family Grounded Worlds Scaling (`G0` vs `G1` vs `G2`, 20 worlds each)

| Family & Size | G0 Unreach% | G1 Unreach% | G2 Unreach% | G1->G2 MDL Change | G1->G2 Lean ms Change | G1->G2 Inv Change | CLI |
|---|---:|---:|---:|---:|---:|---:|---|
| `uniform_8st_2act` | 0.0% | 100.0% | 100.0% | -43.1% | -46.1% | -70.6% | PASS |
| `uniform_12st_2act` | 0.0% | 100.0% | 100.0% | -46.7% | -49.1% | -68.4% | PASS |
| `uniform_16st_3act` | 0.0% | 100.0% | 100.0% | -57.8% | -64.2% | -82.5% | PASS |
| `uniform_24st_3act` | 0.0% | 100.0% | 100.0% | -64.2% | -69.3% | -85.8% | PASS |
| `uniform_32st_3act` | 0.0% | 100.0% | 100.0% | -68.1% | -71.2% | -85.4% | PASS |
| `local_ring_8st_2act` | 0.0% | 100.0% | 100.0% | -39.0% | -38.3% | -57.9% | PASS |
| `local_ring_12st_2act` | 0.0% | 100.0% | 100.0% | -34.7% | -33.7% | -46.9% | PASS |
| `local_ring_16st_3act` | 0.0% | 100.0% | 100.0% | -42.8% | -43.9% | -55.0% | PASS |
| `local_ring_24st_3act` | 0.0% | 100.0% | 100.0% | -35.7% | -33.3% | -41.9% | PASS |
| `local_ring_32st_3act` | 0.0% | 100.0% | 100.0% | -28.9% | -27.2% | -33.1% | PASS |
| `irreversible_sink_8st_2act` | 0.0% | 100.0% | 100.0% | -42.2% | -44.4% | -63.1% | PASS |
| `irreversible_sink_12st_2act` | 0.0% | 100.0% | 100.0% | -47.2% | -46.7% | -65.0% | PASS |
| `irreversible_sink_16st_3act` | 0.0% | 100.0% | 100.0% | -50.9% | -50.4% | -63.7% | PASS |
| `irreversible_sink_24st_3act` | 0.0% | 100.0% | 100.0% | -56.5% | -53.9% | -66.9% | PASS |
| `irreversible_sink_32st_3act` | 0.0% | 100.0% | 100.0% | -59.0% | -56.1% | -66.9% | PASS |

## Track 3: Stage 3 150-Gen Curriculum x 5 Seeds (Exogenous Lean Signal ONLY)

| Eval Split | N0 Random (mean ± std) | N1 Neural (mean ± std) | Paired W-L-T (across seeds) | CLI Sample |
|---|---|---|---|---|
| `unseen_8st` (8st) | 27.2% ± 0.0% | **70.3% ± 0.7%** | 130W-0L-20T | PASS |
| `unseen_12st` (12st) | 22.2% ± 0.0% | **67.5% ± 1.0%** | 140W-0L-10T | PASS |
| `unseen_16st` (16st) | 23.9% ± 0.0% | **69.4% ± 1.1%** | 143W-0L-7T | PASS |
| `oos_24st` (24st) | 27.8% ± 0.0% | **67.0% ± 1.0%** | 137W-0L-13T | PASS |

## Track 4: Stage 1 x Stage 3 (`B2_all` vs `B2_neural` Exogenous Theory-Fit Filter, 30 unseen worlds)

| Mode | All Solve% | Unseen Ops% | False Acc | Mean Util(s) | Mean Lean Calls | Mean Lean ms | Mean Skipped | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `B2_all` | 91.5% | 71.1% | 0 | 2.850 | 195.1 | 37.75 | 0.00 | PASS |
| `B2_neural` | 91.5% | 71.1% | 0 | 2.610 | 168.0 | 33.46 | 21.00 | PASS |

## Track 5: Stage 4 Offline Utility x Novelty Audit (Unused-Var Laws Filtered)

- `cliff16_40worlds`: Total Theories = `95`, Non-Standard = `95`, Useful & Non-Standard = `95`