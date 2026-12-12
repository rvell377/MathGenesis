# E07 Multi-Generation 3-Way Ablation Report

- **Seeds**: `[42]`
- **Generations**: `5`
- **Proof Budget / Gen**: `12`

## Summary Comparison (Mean Across Seeds)

| Mode | Attempts | Proof Hits | Hit Rate | Total Thms | Semigroup Abs | Monoid Comp | Total Reward | Rediscovery | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `E06_budget` | 50.0 | 32.0 | 64.0% | 49.0 | 9.0 | 1.0 | 20.9074 | 100.0% | 1/1 PASS |
| `E07_frozen` | 50.0 | 32.0 | 64.0% | 49.0 | 9.0 | 1.0 | 20.8391 | 100.0% | 1/1 PASS |
| `E07_multigen` | 50.0 | 32.0 | 64.0% | 49.0 | 9.0 | 1.0 | 20.8789 | 100.0% | 1/1 PASS |

## Generation-by-Generation Trajectory (First Seed)

### `E06_budget` (seed=42)

| Gen | Attempts | Hits | Hit Rate | Cum Defs | Cum Thms | Abs | Comp | Cum Reward | Train Loss |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | 12 | 11 | 91.7% | 3 | 16 | 1 | 1 | 6.817 | - |
| 1 | 12 | 11 | 91.7% | 6 | 30 | 3 | 1 | 11.548 | - |
| 2 | 9 | 7 | 77.8% | 9 | 40 | 5 | 1 | 15.641 | - |
| 3 | 10 | 3 | 30.0% | 10 | 46 | 7 | 1 | 18.643 | - |
| 4 | 7 | 0 | 0.0% | 10 | 49 | 9 | 1 | 20.907 | - |

### `E07_frozen` (seed=42)

| Gen | Attempts | Hits | Hit Rate | Cum Defs | Cum Thms | Abs | Comp | Cum Reward | Train Loss |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | 12 | 11 | 91.7% | 3 | 16 | 1 | 1 | 6.791 | - |
| 1 | 12 | 11 | 91.7% | 6 | 30 | 3 | 1 | 11.485 | - |
| 2 | 9 | 7 | 77.8% | 9 | 40 | 5 | 1 | 15.578 | - |
| 3 | 10 | 3 | 30.0% | 10 | 46 | 7 | 1 | 18.575 | - |
| 4 | 7 | 0 | 0.0% | 10 | 49 | 9 | 1 | 20.839 | - |

### `E07_multigen` (seed=42)

| Gen | Attempts | Hits | Hit Rate | Cum Defs | Cum Thms | Abs | Comp | Cum Reward | Train Loss |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | 12 | 11 | 91.7% | 3 | 16 | 1 | 1 | 6.817 | 6.11 -> 2.48 |
| 1 | 12 | 11 | 91.7% | 6 | 30 | 3 | 1 | 11.524 | 2.13 -> 1.09 |
| 2 | 9 | 7 | 77.8% | 9 | 40 | 5 | 1 | 15.617 | 0.99 -> 0.70 |
| 3 | 10 | 3 | 30.0% | 10 | 46 | 7 | 1 | 18.615 | 0.65 -> 0.52 |
| 4 | 7 | 0 | 0.0% | 10 | 49 | 9 | 1 | 20.879 | 0.55 -> 0.39 |
