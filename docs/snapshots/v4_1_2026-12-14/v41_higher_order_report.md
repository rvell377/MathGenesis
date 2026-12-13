# MathGenesis v4.1 — Automated Higher-Order Predicate Anti-Unification & Polymorphic Composition Proof Search

## Headline Results
- **Foundation**: `F1` (zero axioms: `used_axioms == []`, `false_accepted == 0`)
- **Independent `lean` CLI Verification**: `PASS (100%)`
- **Total Declarations**: `255` (runtime: `6.17s`)
- **Infinite Inductive Schemas**: `5` (`(0,1)`, `(0,1,1)`, `(0,1,1,1)`, `(0,1,1,1,1)`, `(0,1,2)`)
- **Concrete Cross-Type Equations Proved (Template-Free)**: `59`
- **Polymorphic Higher-Order Predicates Autonomously Anti-Unified (`MG.Pred.Abs_*`)**: `4`
- **Polymorphic Composition Theorems Proved by Generic BFS (`MG.Pred.Abs_*_comp`)**: `4`
- **1-Step Polymorphic Instantiations**: `27`

## Directed Schema Pairs (Template-Free Discovery)
| Pair | Maps | Src B2 | Dst B2 | Tested | Obs. Survivors | Proved Cross Eqs | Hom-Shape Eqs |
|---|---:|---:|---:|---:|---:|---:|---:|
| `MG.Type.0004->MG.Type.0003` | 3 | 2 | 2 | 300 | 0 | 0 | 0 |
| `MG.Type.0004->MG.Type.0002` | 3 | 2 | 2 | 300 | 40 | 12 | 4 |
| `MG.Type.0003->MG.Type.0002` | 3 | 2 | 2 | 300 | 80 | 24 | 6 |
| `MG.Type.0002->MG.Type.0001` | 3 | 2 | 1 | 150 | 16 | 9 | 1 |
| `MG.Type.0005->MG.Type.0002` | 3 | 2 | 2 | 300 | 66 | 8 | 0 |
| `MG.Type.0005->MG.Type.0001` | 3 | 2 | 1 | 150 | 12 | 6 | 0 |

## Autonomously Anti-Unified Higher-Order Predicates & Generic Composition Proof Search
| Predicate | Abstracted Equation | Instances | Plotkin Varied Roles | Comp Proof Found | BFS Depth | Nodes | 1-Step Insts |
|---|---|---:|---|---|---:|---:|---:|
| `MG.Pred.Abs_0001` | `∀ x y : A, h(x) = h(f(y, x))` | 26 | `A, B, h, f` | YES (`MG.Pred.Abs_0001_comp`) | 1 | 1 | 22 |
| `MG.Pred.Abs_0002` | `∀ x y : A, h(x) = g(h(y), h(x))` | 12 | `A, h, g` | YES (`MG.Pred.Abs_0002_comp`) | 1 | 1 | 0 |
| `MG.Pred.Abs_0003` | `∀ x y : A, h(f(x, y)) = g(h(x), h(y))` | 11 | `A, B, h, f, g` | YES (`MG.Pred.Abs_0003_comp`) | 2 | 2 | 5 |
| `MG.Pred.Abs_0004` | `∀ x y : A, g(h(x), h(y)) = g(h(y), h(x))` | 10 | `A, h` | YES (`MG.Pred.Abs_0004_comp`) | 1 | 1 | 0 |

## Explicit Autonomy Boundary (Addressing External Review §2.2)
### Autonomously Discovered & Proved
- Concrete cross-type equations via template-free typed term grammar (max_size=5) + structural induction
- Polymorphic higher-order predicates MG.Pred.Abs_* via Plotkin AST anti-unification over concrete proved Core ASTs (zero hardcoded IsHom AST)
- Polymorphic composition proofs MG.Pred.Abs_*_comp via generic bounded BFS equational proof search (depth <= 3) over {H1, H2, eq_refl, eq_symm, eq_trans, congr_arg, congr_arg2}
- 1-step polymorphic instantiations on all composable concrete (h, k) pairs

### Human-Supplied Meta-Schemas
- 5-argument higher-order predicate binder signature: (A B : Type 0) -> (f : A->A->A) -> (g : B->B->B) -> (h : A->B) -> Prop
- Composition theorem goal shape: ∀ A B C f g p h k, P A B f g h -> P B C g p k -> P A C f p (fun x => k (h x))
- Inductive schema arity signatures [(0,1), (0,1,1), (0,1,1,1), (0,1,1,1,1), (0,1,2)]
