# Phase 4 (v4.0-final) Track 2: Algorithmic BFS + Lean Proof-Gen Baseline (`Reality-B`)

- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)
- **Verification**: `false_accepted = 0`, `any_axioms = False`, `cli_verified = 210/210` (100% independent `lake env lean`)
- **Total Wall Time**: `196.82s`

> **Honest Algorithmic Framing**: Standard $O(n+m)$ Python BFS (`BFS_Direct` and `BFS_Cached`) achieves **100.0% Lv3 solve rate** on finite transition graphs because exact forward reachability is polynomial-time decidable on finite graphs. Track 2 is therefore a **constrained-search concept-reuse benchmark** (measuring how invariant reuse & union composition amplify a bounded local solver under finite step budgets), NOT a claim of faster finite-graph reachability. Crucially, even when compiling proofs for Lean 4, cross-task invariant caching (`BFS_Cached` vs `BFS_Direct`) dramatically reduces Lean kernel proof-generation time and total proof MDL.

## Head-to-Head Comparison (Lv3 ∞-Step Unreachability + Lean F1 Proof Generation)

| States | Budget (C1/C2) | Method | Lv3 Solve% | Py Search (ms) | Lean Kernel (ms) | Lv3 Total (ms) | World MDL AST | Mean Invs | CLI |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 8 | 5 | `C1` | 97.5% (78/80) | 375.57 | 9.21 | 384.78 | 5207.6 | 7.80 | 10/10 |
| 8 | 5 | `C2` | 100.0% (80/80) | 193.75 | 4.49 | 198.24 | 3144.4 | 2.80 | 10/10 |
| 8 | ∞ (BFS) | `BFS_Direct` | 100.0% (80/80) | 396.28 | 9.47 | 405.75 | 5294.8 | 8.00 | 10/10 |
| 8 | ∞ (BFS) | `BFS_Cached` | 100.0% (80/80) | 182.95 | 4.45 | 187.40 | 3121.8 | 2.70 | 10/10 |
| 8 | 6 | `C1` | 100.0% (80/80) | 1144.90 | 9.60 | 1154.51 | 5294.8 | 8.00 | 10/10 |
| 8 | 6 | `C2` | 100.0% (80/80) | 361.55 | 4.59 | 366.13 | 3144.4 | 2.80 | 10/10 |
| 8 | ∞ (BFS) | `BFS_Direct` | 100.0% (80/80) | 396.28 | 9.47 | 405.75 | 5294.8 | 8.00 | 10/10 |
| 8 | ∞ (BFS) | `BFS_Cached` | 100.0% (80/80) | 182.95 | 4.45 | 187.40 | 3121.8 | 2.70 | 10/10 |
| 12 | 5 | `C1` | 77.5% (62/80) | 307.63 | 8.05 | 315.68 | 4812.0 | 6.20 | 10/10 |
| 12 | 5 | `C2` | 91.2% (73/80) | 194.46 | 5.32 | 199.78 | 3258.6 | 3.30 | 10/10 |
| 12 | ∞ (BFS) | `BFS_Direct` | 100.0% (80/80) | 402.44 | 10.43 | 412.87 | 5923.8 | 8.00 | 10/10 |
| 12 | ∞ (BFS) | `BFS_Cached` | 100.0% (80/80) | 204.16 | 5.53 | 209.69 | 3330.6 | 3.30 | 10/10 |
| 12 | 6 | `C1` | 86.2% (69/80) | 369.06 | 8.40 | 377.46 | 5257.2 | 6.90 | 10/10 |
| 12 | 6 | `C2` | 92.5% (74/80) | 239.53 | 5.13 | 244.66 | 3313.2 | 3.40 | 10/10 |
| 12 | ∞ (BFS) | `BFS_Direct` | 100.0% (80/80) | 402.44 | 10.43 | 412.87 | 5923.8 | 8.00 | 10/10 |
| 12 | ∞ (BFS) | `BFS_Cached` | 100.0% (80/80) | 204.16 | 5.53 | 209.69 | 3330.6 | 3.30 | 10/10 |
| 16 | 5 | `C1` | 51.2% (41/80) | 223.82 | 5.75 | 229.57 | 4135.4 | 4.10 | 10/10 |
| 16 | 5 | `C2` | 75.0% (60/80) | 161.21 | 4.24 | 165.45 | 2856.0 | 2.20 | 10/10 |
| 16 | ∞ (BFS) | `BFS_Direct` | 100.0% (80/80) | 421.28 | 11.77 | 433.05 | 7215.8 | 8.00 | 10/10 |
| 16 | ∞ (BFS) | `BFS_Cached` | 100.0% (80/80) | 197.07 | 5.03 | 202.10 | 3430.0 | 2.70 | 10/10 |
| 16 | 6 | `C1` | 61.3% (49/80) | 284.95 | 7.14 | 292.09 | 4804.2 | 4.90 | 10/10 |
| 16 | 6 | `C2` | 85.0% (68/80) | 190.17 | 4.83 | 195.00 | 3205.4 | 2.60 | 10/10 |
| 16 | ∞ (BFS) | `BFS_Direct` | 100.0% (80/80) | 421.28 | 11.77 | 433.05 | 7215.8 | 8.00 | 10/10 |
| 16 | ∞ (BFS) | `BFS_Cached` | 100.0% (80/80) | 197.07 | 5.03 | 202.10 | 3430.0 | 2.70 | 10/10 |
| 24 | 5 | `C1` | 32.5% (13/40) | 137.80 | 4.36 | 142.16 | 3736.0 | 2.60 | 5/5 |
| 24 | 5 | `C2` | 42.5% (17/40) | 96.49 | 2.76 | 99.25 | 2390.8 | 1.40 | 5/5 |
| 24 | ∞ (BFS) | `BFS_Direct` | 100.0% (40/40) | 455.66 | 13.76 | 469.42 | 9750.4 | 8.00 | 5/5 |
| 24 | ∞ (BFS) | `BFS_Cached` | 100.0% (40/40) | 232.09 | 6.90 | 238.99 | 4946.8 | 3.40 | 5/5 |
| 24 | 6 | `C1` | 32.5% (13/40) | 146.51 | 4.47 | 150.98 | 3736.0 | 2.60 | 5/5 |
| 24 | 6 | `C2` | 50.0% (20/40) | 137.04 | 3.89 | 140.93 | 2982.4 | 2.00 | 5/5 |
| 24 | ∞ (BFS) | `BFS_Direct` | 100.0% (40/40) | 455.66 | 13.76 | 469.42 | 9750.4 | 8.00 | 5/5 |
| 24 | ∞ (BFS) | `BFS_Cached` | 100.0% (40/40) | 232.09 | 6.90 | 238.99 | 4946.8 | 3.40 | 5/5 |
