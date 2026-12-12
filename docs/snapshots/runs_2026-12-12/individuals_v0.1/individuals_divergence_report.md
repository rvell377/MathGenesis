# MathGenesis Multi-Individual Divergence Report

- **Mode**: `E08_neural_abs`
- **Individuals (Seeds)**: `[101, 202, 303]` (3 independent runs from scratch)
- **Generations**: `8`
- **Mean Pairwise Abstract-Law Jaccard Similarity**: **0.0%** (0% = completely distinct, 100% = identical)
- **Total Distinct Canonical Abstract Laws**: `24` (Convergent >=2 inds: `0`, Unique to 1 ind: `24`)

## Per-Individual Summary

| Individual | Seed | Proved Thms | Hit Rate | Abstract Structures | Instances | Clustered % | Isolated % | Largest CC | Total $R_{\text{abs}}$ | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Ind_01_seed101` | 101 | 28 | 58.3% | 8 | 24 | 75.0% | 21.4% | 15 | 23.194 | PASS |
| `Ind_02_seed202` | 202 | 29 | 60.4% | 5 | 28 | 89.7% | 10.3% | 59 | 26.128 | PASS |
| `Ind_03_seed303` | 303 | 46 | 95.8% | 11 | 36 | 67.4% | 19.6% | 29 | 33.442 | PASS |

## Pairwise Abstract-Law Jaccard Similarity Matrix

| Individual | `Ind_01_seed101` | `Ind_02_seed202` | `Ind_03_seed303` |
|---|---:|---:|---:|
| `Ind_01_seed101` | 100.0% | 0.0% | 0.0% |
| `Ind_02_seed202` | 0.0% | 100.0% | 0.0% |
| `Ind_03_seed303` | 0.0% | 0.0% | 100.0% |

## Convergent Abstractions (Discovered Independently by >= 2 Individuals)

_No shared canonical abstractions across individuals (100% divergent)._

## Individual-Unique Abstractions (Divergent Mathematical Cultures)

| Individual | Instances | Formula |
|---|---:|---|
| `Ind_02_seed202` | 14 | `⟨A, f : A→A→A, e : A, g : A→A→A | ∀ x, f(e, g(x, e)) = g(e, f(e, x))⟩` |
| `Ind_03_seed303` | 11 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(g(e, e), x) = g(g(x, e), f(e, e))⟩` |
| `Ind_02_seed202` | 6 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(e, f(e, x)) = f(x, e)⟩` |
| `Ind_01_seed101` | 4 | `⟨A, f : A→A→A, g : A→A→A, e : A, u : A→A | ∀ x, g(f(e, e), x) = f(e, u(x))⟩` |
| `Ind_03_seed303` | 4 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(f(e, x), e) = g(x, f(e, e))⟩` |
| `Ind_01_seed101` | 3 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(f(x, e), f(e, e)) = f(f(e, e), u(x))⟩` |
| `Ind_01_seed101` | 3 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(f(x, e), e) = f(e, u(x))⟩` |
| `Ind_01_seed101` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(f(e, x), e) = f(g(e, e), g(x, e))⟩` |
| `Ind_01_seed101` | 3 | `⟨A, f : A→A→A, u : A→A, e : A | ∀ x, f(u(e), f(e, x)) = f(f(e, e), u(x))⟩` |
| `Ind_01_seed101` | 3 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(f(e, e), x) = f(e, u(x))⟩` |
| `Ind_01_seed101` | 3 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(f(e, e), x) = f(u(e), f(x, e))⟩` |
| `Ind_02_seed202` | 3 | `⟨A, f : A→A→A, e : A | ∀ x, f(f(x, e), f(e, e)) = f(f(e, e), f(e, x))⟩` |
| `Ind_02_seed202` | 3 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(f(x, e), f(e, e)) = f(u(e), f(e, x))⟩` |
| `Ind_03_seed303` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A, u : A→A | ∀ x, g(x, f(e, e)) = u(x)⟩` |
| `Ind_03_seed303` | 3 | `⟨A, f : A→A→A, e : A | ∀ x, f(f(e, x), e) = f(x, f(e, e))⟩` |
| `Ind_03_seed303` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(e, f(x, e)) = g(g(e, e), g(x, e))⟩` |
| `Ind_01_seed101` | 2 | `⟨A, f : A→A→A, u : A→A, e : A | ∀ x, u(f(x, e)) = f(u(e), x)⟩` |
| `Ind_02_seed202` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(e, f(e, x)) = f(x, e)⟩` |
| `Ind_03_seed303` | 2 | `⟨A, f : A→A→A, g : A→A→A, e : A, u : A→A | ∀ x y, g(g(y, e), f(x, e)) = g(u(y), x)⟩` |
| `Ind_03_seed303` | 2 | `⟨A, f : A→A→A, u : A→A, e : A | ∀ x, f(u(e), f(x, e)) = u(f(e, x))⟩` |
| `Ind_03_seed303` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(f(x, e), u(e)) = f(u(x), e)⟩` |
| `Ind_03_seed303` | 2 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(f(e, e), x) = f(u(e), e)⟩` |
| `Ind_03_seed303` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(f(x, e), f(x, e)) = f(f(e, x), f(e, x))⟩` |
| `Ind_03_seed303` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(f(e, e), x) = f(f(x, e), f(e, e))⟩` |