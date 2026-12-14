# MathGenesis v4.2 — Dynamic-Signature Dependent Telescope Anti-Unification Report

- **Foundation**: `F1` (zero classical axioms: `True`)
- **Independent `lean` CLI verification**: `True`
- **Schemas**: `8` (`[[0, 1, 1, 1], [0, 1, 1], [0, 1], [0, 0, 1], [0, 1, 2], [0, 2], [0, 1, 1, 2], [0, 0, 1, 1]]`)
- **Heterogeneous Concrete Theorem Pool**: `140` theorems
  - Binary cross-type equations: `71`
  - Unary-op homomorphisms: `10`
  - Single-type unary endomorphisms: `20`
  - Single-type binary endomorphisms: `20`
  - Relation-preserving monotone maps: `11`
  - 2-op structure homomorphisms: `8`
- **Autonomously Discovered Dynamic Predicates**: `10`
- **Distinct Inferred Telescope Arities**: `[3, 4, 5, 7]`
- **Verified Generic Composition Theorems**: `6`
- **1-Step Composed Theorem Instantiations**: `38`
- **Total Lean Declarations**: `480` (elapsed: `10.39s`)

## Discovered Dynamic Predicates

| Predicate | Arity | Carriers | Inferred Dependent Telescope | Instances | Comp Verified | Comp Mode | 1-Step Insts |
|---|---:|---:|---|---:|---|---|---:|
| `MG.DynPred.P_0001` | 4 | 2 | `(T0 : Type) (T1 : Type) (v0 : T0 -> T0 -> T0) (v1 : T0 -> T1)` | 28 | `False` | `None` | 0 |
| `MG.DynPred.P_0002` | 4 | 2 | `(T0 : Type) (T1 : Type) (v0 : T1 -> T1 -> T1) (v1 : T0 -> T1)` | 22 | `False` | `None` | 0 |
| `MG.DynPred.P_0003` | 3 | 1 | `(T0 : Type) (v0 : T0 -> T0) (v1 : T0 -> T0 -> T0)` | 20 | `True` | `single_carrier` | 10 |
| `MG.DynPred.P_0004` | 3 | 1 | `(T0 : Type) (v0 : T0 -> T0) (v1 : T0 -> T0)` | 20 | `True` | `single_carrier` | 10 |
| `MG.DynPred.P_0005` | 5 | 2 | `(T0 : Type) (T1 : Type) (v0 : T0 -> T0 -> Prop) (v1 : T1 -> T1 -> Prop) (v2 : T0 -> T1)` | 11 | `True` | `two_carrier` | 9 |
| `MG.DynPred.P_0006` | 5 | 2 | `(T0 : Type) (T1 : Type) (v0 : T0 -> T0 -> T0) (v1 : T1 -> T1 -> T1) (v2 : T0 -> T1)` | 11 | `True` | `two_carrier` | 9 |
| `MG.DynPred.P_0007` | 5 | 2 | `(T0 : Type) (T1 : Type) (v0 : T0 -> T0) (v1 : T1 -> T1) (v2 : T0 -> T1)` | 10 | `True` | `two_carrier` | 0 |
| `MG.DynPred.P_0008` | 7 | 2 | `(T0 : Type) (T1 : Type) (v0 : T0 -> T0) (v1 : T1 -> T1) (v2 : T0 -> T0 -> T0) (v3 : T1 -> T1 -> T1) (v4 : T0 -> T1)` | 8 | `True` | `two_carrier` | 0 |
| `MG.DynPred.P_0009` | 4 | 2 | `(T0 : Type) (T1 : Type) (v0 : T1 -> T1 -> T1) (v1 : T0 -> T1)` | 6 | `False` | `None` | 0 |
| `MG.DynPred.P_0010` | 4 | 2 | `(T0 : Type) (T1 : Type) (v0 : T1 -> T1 -> T1) (v1 : T0 -> T1)` | 4 | `False` | `None` | 0 |
