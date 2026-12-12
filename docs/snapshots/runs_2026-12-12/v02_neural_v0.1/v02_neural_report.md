# MathGenesis v0.2 Neural-Guided Open-Ended Discovery Report (`V02_random` vs `V02_neural`)

- **Foundation**: `F1` (ZERO pre-given data types, ZERO `Nat`, ZERO axioms)
- **Seed**: `42` | **Generations**: `5` | **Proof Budget/Gen**: `12`

## Comparative Summary

| Mode | Attempts | Proved Thms | Hit Rate | Cross-Type Abs | Active MAP-Elites Niches | Total $R_{\text{v0.2}}$ | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---|
| `V02_random` | 60 | 22 | 36.7% | 3 | 5 | 4.201 | PASS |
| `V02_neural` | 60 | 27 | 45.0% | 3 | 4 | 3.995 | PASS |

## Generation Trajectory (`V02_neural`)

| Gen | Eligible Pool | Attempts | Hits | Hit Rate | Train Loss |
|---:|---:|---:|---:|---:|---|
| 0 | 42 | 12 | 6 | 50.0% | 6.14 -> 2.81 |
| 1 | 81 | 12 | 7 | 58.3% | 2.64 -> 1.05 |
| 2 | 93 | 12 | 8 | 66.7% | 1.20 -> 0.53 |
| 3 | 97 | 12 | 3 | 25.0% | 0.76 -> 0.39 |
| 4 | 109 | 12 | 3 | 25.0% | 0.85 -> 0.42 |

## Discovered Cross-Type Abstractions (`V02_neural`)

| Structure | Niche | Distinct Types | Instances | $R_{\text{v0.2}}$ | Law |
|---|---|---:|---:|---:|---|
| `MG.XAbs.0001` | `exists_solvability` | 2 | 15 | 1.026 | `⟨A, f : A→A→A, e : A | ∀ x, MG.F1.Exists(A, fun y => f(x, y) = e)⟩` |
| `MG.XAbs.0002` | `equational` | 2 | 6 | 0.970 | `⟨A, f : A→A→A, e : A | ∀ x, f(x, e) = x⟩` |
| `MG.XAbs.0003` | `equational` | 2 | 3 | 0.787 | `⟨A, f : A→A→A | ∀ x y, f(x, y) = f(y, x)⟩` |

## MAP-Elites Archive Summary (`V02_neural`)

| Niche | Elites | Top Score | Top Structure |
|---|---:|---:|---|
| `equational:cross_type` | 2 | 0.874 | `MG.XAbs.0002` |
| `equational:single_type` | 8 | 0.000 | `MG.VT.0002` |
| `exists_solvability:cross_type` | 1 | 1.000 | `MG.XAbs.0001` |
| `exists_solvability:single_type` | 8 | 0.114 | `MG.VT.0001` |