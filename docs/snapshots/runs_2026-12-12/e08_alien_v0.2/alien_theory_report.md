# E08 Alien / Abstraction-Only Autonomous Theory Report

- **Seed**: `42`
- **Generations**: `8`
- **Grammar Candidates / Gen**: `180`
- **Scarce Proof Budget / Gen**: `6`

## Comparative Cohesion & Abstraction Summary

| Mode | Attempts | Proved Thms | Hit Rate | Abstract Structures | Instances | Clustered Thms | Isolated Rate | Largest CC | Total $R_{\text{abs}}$ | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `E08_random` | 48 | 37 | 77.1% | 13 | 36 | 24 (64.9%) | 13.5% | 46 | 33.532 | PASS |
| `E08_neural_abs` | 48 | 32 | 66.7% | 15 | 45 | 24 (75.0%) | 0.0% | 78 | 38.946 | PASS |

## Discovered Abstract Theory Catalog (`E08_neural_abs`)

| Structure | Instances | Formal Abstract Law (Auto-Translated) | Concrete Ops |
|---|---:|---|---|
| `MG.GAbs.0001` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(e, u(x)) = f(u(x), e)⟩` | `(MG.D.0001), (MG.D.0002)` |
| `MG.GAbs.0002` | 2 | `⟨A, f : A→A→A, u : A→A, e : A | ∀ x, u(f(e, u(x))) = u(f(u(x), e))⟩` | `(MG.D.0001), (MG.D.0002)` |
| `MG.GAbs.0003` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(e, u(u(x))) = f(u(u(x)), e)⟩` | `(MG.D.0001), (MG.D.0002)` |
| `MG.GAbs.0004` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(e, u(u(u(x)))) = f(u(u(u(x))), e)⟩` | `(MG.D.0001), (MG.D.0002)` |
| `MG.GAbs.0005` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(e, u(u(u(u(x))))) = f(u(u(u(u(x)))), e)⟩` | `(MG.D.0001), (MG.D.0002)` |
| `MG.GAbs.0006` | 2 | `⟨A, f : A→A→A, u : A→A, e : A, g : A→A→A | ∀ x, f(u(e), f(e, x)) = f(g(e, e), f(e, x))⟩` | `(MG.D.0001, MG.D.0002), (MG.D.0002)` |
| `MG.GAbs.0007` | 2 | `⟨A, f : A→A→A, u : A→A, e : A | ∀ x, u(f(e, u(u(x)))) = u(f(u(u(x)), e))⟩` | `(MG.D.0001), (MG.D.0002)` |
| `MG.GAbs.0008` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(x, f(e, e)) = f(e, f(e, x))⟩` | `(MG.D.0002), (MG.D.0001)` |
| `MG.GAbs.0009` | 5 | `⟨A, u : A→A, f : A→A→A, e : A, v : A→A | ∀ x, f(e, v(v(v(u(x))))) = f(v(v(v(u(x)))), e)⟩` | `(MG.D.0001), (MG.D.0002), (MG.D.0001, MG.D.0005), (MG.D.0002, MG.D.0005), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0010` | 5 | `⟨A, f : A→A→A, e : A, u : A→A, v : A→A | ∀ x, f(e, u(u(u(v(x))))) = f(u(u(u(v(x)))), e)⟩` | `(MG.D.0001), (MG.D.0002), (MG.D.0001, MG.D.0005), (MG.D.0002, MG.D.0005), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0011` | 5 | `⟨A, f : A→A→A, u : A→A, e : A, v : A→A | ∀ x, f(e, v(v(v(u(x))))) = f(v(v(v(u(x)))), e)⟩` | `(MG.D.0001), (MG.D.0002), (MG.D.0001, MG.D.0005), (MG.D.0002, MG.D.0005), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0012` | 4 | `⟨A, u : A→A, f : A→A→A, e : A, v : A→A | ∀ x, f(e, v(v(u(x)))) = f(v(v(u(x))), e)⟩` | `(MG.D.0001), (MG.D.0002), (MG.D.0001, MG.D.0005), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0013` | 4 | `⟨A, f : A→A→A, u : A→A, e : A, v : A→A | ∀ x, f(e, v(v(u(x)))) = f(v(v(u(x))), e)⟩` | `(MG.D.0001), (MG.D.0002), (MG.D.0001, MG.D.0005), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0014` | 3 | `⟨A, u : A→A, v : A→A, f : A→A→A, e : A | ∀ x, v(f(e, v(v(u(x))))) = v(f(v(v(u(x))), e))⟩` | `(MG.D.0002), (MG.D.0001), (MG.D.0001, MG.D.0005)` |
| `MG.GAbs.0015` | 3 | `⟨A, f : A→A→A, u : A→A, v : A→A, e : A | ∀ x, v(f(e, v(v(u(x))))) = v(f(v(v(u(x))), e))⟩` | `(MG.D.0002), (MG.D.0001), (MG.D.0001, MG.D.0005)` |

## Discovered Abstract Theory Catalog (`E08_random`)

| Structure | Instances | Formal Abstract Law (Auto-Translated) | Concrete Ops |
|---|---:|---|---|
| `MG.GAbs.0001` | 4 | `⟨A, f : A→A→A, u : A→A, e : A, g : A→A→A | ∀ x, f(u(e), f(e, x)) = f(g(e, e), f(e, x))⟩` | `(MG.D.0001, MG.D.0002), (MG.D.0002), (MG.D.0002, MG.D.0003), (MG.D.0003, MG.D.0007)` |
| `MG.GAbs.0002` | 4 | `⟨A, f : A→A→A, u : A→A, g : A→A→A, e : A | ∀ x, f(u(g(u(e), x)), x) = f(u(g(g(e, x), e)), x)⟩` | `(MG.D.0002, MG.D.0006), (MG.D.0002), (MG.D.0002, MG.D.0009), (MG.D.0002, MG.D.0008)` |
| `MG.GAbs.0003` | 2 | `⟨A, f : A→A→A, g : A→A→A, u : A→A, e : A | ∀ x, f(x, g(u(e), x)) = f(x, g(g(e, x), e))⟩` | `(MG.D.0002, MG.D.0003), (MG.D.0001, MG.D.0002)` |
| `MG.GAbs.0004` | 2 | `⟨A, u : A→A, f : A→A→A, v : A→A, e : A | ∀ x, u(f(v(e), x)) = u(f(f(e, x), e))⟩` | `(MG.D.0002), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0005` | 4 | `⟨A, f : A→A→A, g : A→A→A, u : A→A, e : A | ∀ x, g(u(e), g(e, x)) = g(f(e, e), g(e, x))⟩` | `(MG.D.0001, MG.D.0002), (MG.D.0002), (MG.D.0002, MG.D.0003), (MG.D.0003, MG.D.0007)` |
| `MG.GAbs.0006` | 4 | `⟨A, f : A→A→A, g : A→A→A, u : A→A, e : A | ∀ x, f(u(e), f(e, x)) = f(g(e, e), f(e, x))⟩` | `(MG.D.0001, MG.D.0002), (MG.D.0002), (MG.D.0002, MG.D.0003), (MG.D.0003, MG.D.0007)` |
| `MG.GAbs.0007` | 2 | `⟨A, u : A→A, f : A→A→A, v : A→A, e : A | ∀ x, u(u(f(v(e), x))) = u(u(f(f(e, x), e)))⟩` | `(MG.D.0002), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0008` | 2 | `⟨A, f : A→A→A, g : A→A→A, u : A→A, e : A | ∀ x y, f(y, g(u(e), x)) = f(y, g(g(e, x), e))⟩` | `(MG.D.0002, MG.D.0003), (MG.D.0002, MG.D.0006)` |
| `MG.GAbs.0009` | 2 | `⟨A, f : A→A→A, u : A→A, g : A→A→A, e : A | ∀ x, f(x, u(g(u(e), x))) = f(x, u(g(g(e, x), e)))⟩` | `(MG.D.0002, MG.D.0006), (MG.D.0002, MG.D.0007)` |
| `MG.GAbs.0010` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(f(e, x), f(e, e)) = f(e, g(x, e))⟩` | `(MG.D.0001, MG.D.0010), (MG.D.0001, MG.D.0008), (MG.D.0006, MG.D.0008)` |
| `MG.GAbs.0011` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, f(g(e, x), g(e, e)) = g(e, f(x, e))⟩` | `(MG.D.0001, MG.D.0010), (MG.D.0001, MG.D.0008), (MG.D.0006, MG.D.0008)` |
| `MG.GAbs.0012` | 2 | `⟨A, u : A→A, f : A→A→A, v : A→A, e : A | ∀ x, f(u(f(v(e), x)), x) = f(u(f(f(e, x), e)), x)⟩` | `(MG.D.0002), (MG.D.0002, MG.D.0004)` |
| `MG.GAbs.0013` | 2 | `⟨A, f : A→A→A, g : A→A→A, e : A, u : A→A | ∀ x, g(f(e, x), f(e, e)) = f(u(x), e)⟩` | `(MG.D.0006, MG.D.0008), (MG.D.0002, MG.D.0008)` |

## Autonomous Abstraction Hierarchy (`E08_neural_abs`)

```mermaid
flowchart LR
    MG_GAbs_0001["MG.GAbs.0001 (2 inst)"]
    MG_GInst_0001_1["MG.GInst.0001_1: MG.T.0002"] --> MG_GAbs_0001
    MG_GInst_0001_2["MG.GInst.0001_2: MG.T.0005"] --> MG_GAbs_0001
    MG_GAbs_0002["MG.GAbs.0002 (2 inst)"]
    MG_GInst_0002_1["MG.GInst.0002_1: MG.T.0003"] --> MG_GAbs_0002
    MG_GInst_0002_2["MG.GInst.0002_2: MG.T.0010"] --> MG_GAbs_0002
    MG_GAbs_0003["MG.GAbs.0003 (2 inst)"]
    MG_GInst_0003_1["MG.GInst.0003_1: MG.T.0004"] --> MG_GAbs_0003
    MG_GInst_0003_2["MG.GInst.0003_2: MG.T.0009"] --> MG_GAbs_0003
    MG_GAbs_0004["MG.GAbs.0004 (2 inst)"]
    MG_GInst_0004_1["MG.GInst.0004_1: MG.T.0007"] --> MG_GAbs_0004
    MG_GInst_0004_2["MG.GInst.0004_2: MG.T.0013"] --> MG_GAbs_0004
    MG_GAbs_0005["MG.GAbs.0005 (2 inst)"]
    MG_GInst_0005_1["MG.GInst.0005_1: MG.T.0012"] --> MG_GAbs_0005
    MG_GInst_0005_2["MG.GInst.0005_2: MG.T.0015"] --> MG_GAbs_0005
    MG_GAbs_0006["MG.GAbs.0006 (2 inst)"]
    MG_GInst_0006_1["MG.GInst.0006_1: MG.T.0001"] --> MG_GAbs_0006
    MG_GInst_0006_2["MG.GInst.0006_2: MG.T.0016"] --> MG_GAbs_0006
    MG_GAbs_0007["MG.GAbs.0007 (2 inst)"]
    MG_GInst_0007_1["MG.GInst.0007_1: MG.T.0008"] --> MG_GAbs_0007
    MG_GInst_0007_2["MG.GInst.0007_2: MG.T.0020"] --> MG_GAbs_0007
    MG_GAbs_0008["MG.GAbs.0008 (2 inst)"]
    MG_GInst_0008_1["MG.GInst.0008_1: MG.T.0017"] --> MG_GAbs_0008
    MG_GInst_0008_2["MG.GInst.0008_2: MG.T.0021"] --> MG_GAbs_0008
    MG_GAbs_0009["MG.GAbs.0009 (5 inst)"]
    MG_GInst_0009_1["MG.GInst.0009_1: MG.T.0012"] --> MG_GAbs_0009
    MG_GInst_0009_2["MG.GInst.0009_2: MG.T.0015"] --> MG_GAbs_0009
    MG_GInst_0009_3["MG.GInst.0009_3: MG.T.0025"] --> MG_GAbs_0009
    MG_GInst_0009_4["MG.GInst.0009_4: MG.T.0026"] --> MG_GAbs_0009
    MG_GInst_0009_5["MG.GInst.0009_5: MG.T.0027"] --> MG_GAbs_0009
    MG_GAbs_0010["MG.GAbs.0010 (5 inst)"]
    MG_GInst_0010_1["MG.GInst.0010_1: MG.T.0012"] --> MG_GAbs_0010
    MG_GInst_0010_2["MG.GInst.0010_2: MG.T.0015"] --> MG_GAbs_0010
    MG_GInst_0010_3["MG.GInst.0010_3: MG.T.0025"] --> MG_GAbs_0010
    MG_GInst_0010_4["MG.GInst.0010_4: MG.T.0026"] --> MG_GAbs_0010
    MG_GInst_0010_5["MG.GInst.0010_5: MG.T.0027"] --> MG_GAbs_0010
    MG_GAbs_0011["MG.GAbs.0011 (5 inst)"]
    MG_GInst_0011_1["MG.GInst.0011_1: MG.T.0012"] --> MG_GAbs_0011
    MG_GInst_0011_2["MG.GInst.0011_2: MG.T.0015"] --> MG_GAbs_0011
    MG_GInst_0011_3["MG.GInst.0011_3: MG.T.0025"] --> MG_GAbs_0011
    MG_GInst_0011_4["MG.GInst.0011_4: MG.T.0026"] --> MG_GAbs_0011
    MG_GInst_0011_5["MG.GInst.0011_5: MG.T.0027"] --> MG_GAbs_0011
    MG_GAbs_0012["MG.GAbs.0012 (4 inst)"]
    MG_GInst_0012_1["MG.GInst.0012_1: MG.T.0007"] --> MG_GAbs_0012
    MG_GInst_0012_2["MG.GInst.0012_2: MG.T.0013"] --> MG_GAbs_0012
    MG_GInst_0012_3["MG.GInst.0012_3: MG.T.0028"] --> MG_GAbs_0012
    MG_GInst_0012_4["MG.GInst.0012_4: MG.T.0029"] --> MG_GAbs_0012
    MG_GAbs_0013["MG.GAbs.0013 (4 inst)"]
    MG_GInst_0013_1["MG.GInst.0013_1: MG.T.0007"] --> MG_GAbs_0013
    MG_GInst_0013_2["MG.GInst.0013_2: MG.T.0013"] --> MG_GAbs_0013
    MG_GInst_0013_3["MG.GInst.0013_3: MG.T.0028"] --> MG_GAbs_0013
    MG_GInst_0013_4["MG.GInst.0013_4: MG.T.0029"] --> MG_GAbs_0013
    MG_GAbs_0014["MG.GAbs.0014 (3 inst)"]
    MG_GInst_0014_1["MG.GInst.0014_1: MG.T.0023"] --> MG_GAbs_0014
    MG_GInst_0014_2["MG.GInst.0014_2: MG.T.0030"] --> MG_GAbs_0014
    MG_GInst_0014_3["MG.GInst.0014_3: MG.T.0031"] --> MG_GAbs_0014
    MG_GAbs_0015["MG.GAbs.0015 (3 inst)"]
    MG_GInst_0015_1["MG.GInst.0015_1: MG.T.0023"] --> MG_GAbs_0015
    MG_GInst_0015_2["MG.GInst.0015_2: MG.T.0030"] --> MG_GAbs_0015
    MG_GInst_0015_3["MG.GInst.0015_3: MG.T.0031"] --> MG_GAbs_0015
```