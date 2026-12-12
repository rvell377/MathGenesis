# MathGenesis Comparative Benchmark Report

- **Seeds**: `[42]`
- **Experiments**: `E00, E01, E02, E03, E04, E05, E06`

## Summary Comparison (Mean Across Seeds)

| Exp | Description | Defs | Proved Thms | Abstractions | Derived Thms | Rediscovery Rate | Total Reward | CLI Verify |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `E00` | Baseline random / uniform exploration without reward weighting | 12.00 | 23.00 | 0.00 | 0.00 | 69.2% (9.0/13) | 0.0000 | 1/1 PASS |
| `E01` | Prioritize raw proof count (constant reward per theorem) | 12.00 | 23.00 | 0.00 | 0.00 | 69.2% (9.0/13) | 3.5677 | 1/1 PASS |
| `E02` | Prioritize abstraction / generality (G) | 12.00 | 23.00 | 1.00 | 3.00 | 84.6% (11.0/13) | 5.3131 | 1/1 PASS |
| `E03` | Prioritize MDL library compression (C) | 12.00 | 23.00 | 1.00 | 3.00 | 84.6% (11.0/13) | 3.8004 | 1/1 PASS |
| `E04` | Prioritize fertility / future research generation (F) | 12.00 | 23.00 | 1.00 | 3.00 | 84.6% (11.0/13) | 11.5053 | 1/1 PASS |
| `E05` | Prioritize cross-theory unification (C + G + U) | 12.00 | 23.00 | 1.00 | 3.00 | 84.6% (11.0/13) | 2.0246 | 1/1 PASS |
| `E06` | Balanced full reward function (N, C, U, G, F - K) | 12.00 | 23.00 | 1.00 | 3.00 | 84.6% (11.0/13) | 7.2440 | 1/1 PASS |

## Category Rediscovery Breakdown (Mean Rate)

| Exp | Arithmetic Ops | Algebraic Laws | Abstract Structures |
|---|---:|---:|---:|
| `E00` | 100.0% | 83.3% | 0.0% |
| `E01` | 100.0% | 83.3% | 0.0% |
| `E02` | 100.0% | 83.3% | 66.7% |
| `E03` | 100.0% | 83.3% | 66.7% |
| `E04` | 100.0% | 83.3% | 66.7% |
| `E05` | 100.0% | 83.3% | 66.7% |
| `E06` | 100.0% | 83.3% | 66.7% |

## Per-Run Details

| Run ID | Seed | Defs | Thms | Abs | Derived | Rediscovery | Reward | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `E00_seed42_noabs` | 42 | 12 | 23 | 0 | 0 | 69.2% (9/13) | 0.0000 | PASS |
| `E01_seed42_noabs` | 42 | 12 | 23 | 0 | 0 | 69.2% (9/13) | 3.5677 | PASS |
| `E02_seed42_abs` | 42 | 12 | 23 | 1 | 3 | 84.6% (11/13) | 5.3131 | PASS |
| `E03_seed42_abs` | 42 | 12 | 23 | 1 | 3 | 84.6% (11/13) | 3.8004 | PASS |
| `E04_seed42_abs` | 42 | 12 | 23 | 1 | 3 | 84.6% (11/13) | 11.5053 | PASS |
| `E05_seed42_abs` | 42 | 12 | 23 | 1 | 3 | 84.6% (11/13) | 2.0246 | PASS |
| `E06_seed42_abs` | 42 | 12 | 23 | 1 | 3 | 84.6% (11/13) | 7.2440 | PASS |
