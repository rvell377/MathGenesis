# E08 Alien / Abstraction-Only Autonomous Theory Report

- **Seed**: `42`
- **Generations**: `8`
- **Grammar Candidates / Gen**: `180`
- **Scarce Proof Budget / Gen**: `6`

## Comparative Cohesion & Abstraction Summary

| Mode | Attempts | Proved Thms | Hit Rate | Abstract Structures | Instances | Clustered Thms | Isolated Rate | Largest CC | Total $R_{\text{abs}}$ | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `E08_random` | 48 | 24 | 50.0% | 4 | 15 | 15 (62.5%) | 29.2% | 13 | 14.441 | PASS |
| `E08_neural_abs` | 48 | 23 | 47.9% | 3 | 8 | 8 (34.8%) | 30.4% | 22 | 7.725 | PASS |

## Discovered Abstract Theory Catalog (`E08_neural_abs`)

| Structure | Instances | Formal Abstract Law (Auto-Translated) | Concrete Ops |
|---|---:|---|---|
| `MG.GAbs.0001` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(e, x) = u(x)⟩` | `(MG.D.0002), (MG.D.0009)` |
| `MG.GAbs.0002` | 4 | `⟨A, f : A→A→A, e : A | ∀ x, f(e, x) = f(x, e)⟩` | `(MG.D.0002), (MG.D.0001), (MG.D.0006), (MG.D.0007)` |
| `MG.GAbs.0003` | 2 | `⟨A, u : A→A, f : A→A→A, e : A, v : A→A | ∀ x, f(f(e, x), e) = f(u(x), v(e))⟩` | `(MG.D.0004, MG.D.0009), (MG.D.0004, MG.D.0009)` |

## Discovered Abstract Theory Catalog (`E08_random`)

| Structure | Instances | Formal Abstract Law (Auto-Translated) | Concrete Ops |
|---|---:|---|---|
| `MG.GAbs.0001` | 3 | `⟨A, u : A→A, f : A→A→A, v : A→A, e : A | ∀ x, f(v(e), f(x, e)) = u(f(e, x))⟩` | `(MG.D.0005, MG.D.0006), (MG.D.0004, MG.D.0006), (MG.D.0005, MG.D.0010)` |
| `MG.GAbs.0002` | 4 | `⟨A, u : A→A, f : A→A→A, e : A, v : A→A | ∀ x, f(e, x) = f(v(e), u(x))⟩` | `(MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0006), (MG.D.0004, MG.D.0006)` |
| `MG.GAbs.0003` | 6 | `⟨A, u : A→A, f : A→A→A, g : A→A→A, e : A | ∀ x, f(u(x), g(e, e)) = f(f(e, x), f(e, e))⟩` | `(MG.D.0003, MG.D.0010), (MG.D.0003, MG.D.0005, MG.D.0010), (MG.D.0003, MG.D.0008), (MG.D.0003, MG.D.0005, MG.D.0006), (MG.D.0008, MG.D.0010), (MG.D.0006, MG.D.0008)` |
| `MG.GAbs.0004` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(e, x) = u(x)⟩` | `(MG.D.0002), (MG.D.0009)` |

## Autonomous Abstraction Hierarchy (`E08_neural_abs`)

```mermaid
flowchart LR
    MG_GAbs_0001["MG.GAbs.0001 (2 inst)"]
    MG_GInst_0001_1["MG.GInst.0001_1: MG.T.0002"] --> MG_GAbs_0001
    MG_GInst_0001_2["MG.GInst.0001_2: MG.T.0010"] --> MG_GAbs_0001
    MG_GAbs_0002["MG.GAbs.0002 (4 inst)"]
    MG_GInst_0002_1["MG.GInst.0002_1: MG.T.0003"] --> MG_GAbs_0002
    MG_GInst_0002_2["MG.GInst.0002_2: MG.T.0009"] --> MG_GAbs_0002
    MG_GInst_0002_3["MG.GInst.0002_3: MG.T.0012"] --> MG_GAbs_0002
    MG_GInst_0002_4["MG.GInst.0002_4: MG.T.0013"] --> MG_GAbs_0002
    MG_GAbs_0003["MG.GAbs.0003 (2 inst)"]
    MG_GInst_0003_1["MG.GInst.0003_1: MG.T.0017"] --> MG_GAbs_0003
    MG_GInst_0003_2["MG.GInst.0003_2: MG.T.0022"] --> MG_GAbs_0003
```