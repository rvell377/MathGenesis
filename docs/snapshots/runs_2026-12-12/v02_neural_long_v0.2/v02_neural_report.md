# MathGenesis v0.2 Neural-Guided Open-Ended Discovery Report (`V02_random` vs `V02_neural`)

- **Foundation**: `F1` (ZERO pre-given data types, ZERO `Nat`, ZERO axioms)
- **Seed**: `42` | **Generations**: `12` | **Proof Budget/Gen**: `14`

## Comparative Summary

| Mode | Attempts | Proved Thms | Hit Rate | Cross-Type Abs | Active MAP-Elites Niches | Total $R_{\text{v0.2}}$ | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---|
| `V02_random` | 168 | 47 | 28.0% | 8 | 6 | 10.170 | PASS |
| `V02_neural` | 168 | 59 | 35.1% | 8 | 6 | 14.985 | PASS |

## Generation Trajectory (`V02_neural`)

| Gen | Eligible Pool | Attempts | Hits | Hit Rate | Cum Hits | Cum XAbs | Niches | Train Loss |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | 42 | 14 | 7 | 50.0% | 7 | 0 | 2 | 6.15 -> 2.80 |
| 1 | 79 | 14 | 7 | 50.0% | 14 | 0 | 3 | 2.56 -> 1.04 |
| 2 | 89 | 14 | 8 | 57.1% | 22 | 0 | 3 | 1.18 -> 0.57 |
| 3 | 92 | 14 | 5 | 35.7% | 27 | 0 | 3 | 0.78 -> 0.45 |
| 4 | 103 | 14 | 3 | 21.4% | 30 | 0 | 3 | 0.58 -> 0.36 |
| 5 | 148 | 14 | 2 | 14.3% | 32 | 5 | 5 | 0.83 -> 0.42 |
| 6 | 173 | 14 | 4 | 28.6% | 36 | 5 | 5 | 0.54 -> 0.36 |
| 7 | 178 | 14 | 8 | 57.1% | 44 | 5 | 5 | 0.44 -> 0.32 |
| 8 | 167 | 14 | 5 | 35.7% | 49 | 8 | 6 | 0.46 -> 0.29 |
| 9 | 156 | 14 | 2 | 14.3% | 51 | 8 | 6 | 0.32 -> 0.28 |
| 10 | 145 | 14 | 4 | 28.6% | 55 | 8 | 6 | 0.32 -> 0.27 |
| 11 | 134 | 14 | 4 | 28.6% | 59 | 8 | 6 | 0.29 -> 0.24 |

## Discovered Cross-Type Abstractions (`V02_neural`)

| Structure | Niche | Distinct Types | Instances | $R_{\text{v0.2}}$ | Law |
|---|---|---:|---:|---:|---|
| `MG.XAbs.0001` | `equational` | 3 | 7 | 1.252 | `⟨A, f : A→A→A, e : A | ∀ x, f(x, e) = x⟩` |
| `MG.XAbs.0002` | `equational` | 3 | 5 | 1.223 | `⟨A, f : A→A→A | ∀ x y z, f(f(x, y), z) = f(x, f(y, z))⟩` |
| `MG.XAbs.0003` | `relational_horn` | 2 | 6 | 0.970 | `⟨A | (A) → (A) → Prop; ∀ x, _law1(x, x)⟩` |
| `MG.XAbs.0004` | `relational_horn` | 2 | 4 | 0.930 | `⟨A | (A) → (A) → Prop; ∀ x y z, (_law1(x, y)) → (_law1(y, z)) → _law1(x, z)⟩` |
| `MG.XAbs.0005` | `equational` | 2 | 2 | 0.621 | `⟨A, u : A→A | ∀ x, u(u(x)) = x⟩` |
| `MG.XAbs.0006` | `equational` | 4 | 8 | 1.532 | `⟨A, f : A→A→A | ∀ x y z, f(f(x, y), z) = f(x, f(y, z))⟩` |
| `MG.XAbs.0007` | `equational` | 4 | 4 | 1.470 | `⟨A, u : A→A | ∀ x, u(u(x)) = x⟩` |
| `MG.XAbs.0008` | `exists_solvability` | 2 | 15 | 1.026 | `⟨A, f : A→A→A, e : A | ∀ x, MG.F1.Exists(A, fun y => f(x, y) = e)⟩` |

## MAP-Elites Archive Summary (`V02_neural`)

| Niche | Elites | Top Score | Top Structure |
|---|---:|---:|---|
| `equational:cross_type` | 5 | 1.258 | `MG.XAbs.0006` |
| `equational:single_type` | 8 | 0.000 | `MG.VT.0002` |
| `exists_solvability:cross_type` | 1 | 1.000 | `MG.XAbs.0008` |
| `exists_solvability:single_type` | 8 | 0.114 | `MG.VT.0001` |
| `relational_horn:cross_type` | 2 | 0.952 | `MG.XAbs.0003` |
| `relational_horn:single_type` | 8 | 0.386 | `MG.VT.0023` |