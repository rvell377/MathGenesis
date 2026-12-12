# E08 Alien / Abstraction-Only Autonomous Theory Report

- **Seed**: `42`
- **Generations**: `12`
- **Grammar Candidates / Gen**: `260`
- **Scarce Proof Budget / Gen**: `10`

## Comparative Cohesion & Abstraction Summary

| Mode | Attempts | Proved Thms | Hit Rate | Abstract Structures | Instances | Clustered Thms | Isolated Rate | Largest CC | Total $R_{\text{abs}}$ | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `E08_random` | 118 | 74 | 62.7% | 19 | 56 | 54 (73.0%) | 1.4% | 125 | 60.999 | PASS |
| `E08_neural_abs` | 118 | 82 | 69.5% | 14 | 89 | 74 (90.2%) | 6.1% | 68 | 77.981 | PASS |

## Discovered Abstract Theory Catalog (`E08_neural_abs`)

| Structure | Instances | Formal Abstract Law (Auto-Translated) | Concrete Ops |
|---|---:|---|---|
| `MG.GAbs.0001` | 2 | `⟨A, f : A→A→A, u : A→A, e : A | ∀ x, f(x, u(e)) = u(u(x))⟩` | `(MG.D.0003), (MG.D.0002)` |
| `MG.GAbs.0002` | 5 | `⟨A, u : A→A, f : A→A→A, e : A, v : A→A | ∀ x, f(u(e), v(x)) = f(x, v(e))⟩` | `(MG.D.0001, MG.D.0005), (MG.D.0002, MG.D.0005), (MG.D.0001, MG.D.0004), (MG.D.0004, MG.D.0008), (MG.D.0005, MG.D.0008)` |
| `MG.GAbs.0003` | 3 | `⟨A, f : A→A→A, u : A→A, e : A, g : A→A→A | ∀ x, f(x, u(e)) = g(x, e)⟩` | `(MG.D.0001, MG.D.0002), (MG.D.0002, MG.D.0007), (MG.D.0002, MG.D.0008)` |
| `MG.GAbs.0004` | 13 | `⟨A, u : A→A, f : A→A→A, e : A, v : A→A | ∀ x, f(f(e, x), e) = v(u(e))⟩` | `(MG.D.0004, MG.D.0008), (MG.D.0004, MG.D.0008), (MG.D.0004, MG.D.0010), (MG.D.0004, MG.D.0006), (MG.D.0005, MG.D.0008), (MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0010), (MG.D.0004, MG.D.0005, MG.D.0006), (MG.D.0004, MG.D.0005, MG.D.0010), (MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0010), (MG.D.0004, MG.D.0005, MG.D.0008), (MG.D.0004, MG.D.0005, MG.D.0012)` |
| `MG.GAbs.0005` | 7 | `⟨A, f : A→A→A, e : A, g : A→A→A | ∀ x, f(e, e) = g(g(e, e), x)⟩` | `(MG.D.0006, MG.D.0008), (MG.D.0006, MG.D.0010), (MG.D.0006), (MG.D.0008, MG.D.0010), (MG.D.0006, MG.D.0010), (MG.D.0006, MG.D.0012), (MG.D.0010)` |
| `MG.GAbs.0006` | 20 | `⟨A, f : A→A→A, u : A→A, v : A→A, e : A | ∀ x, f(u(x), v(e)) = f(v(e), f(x, e))⟩` | `(MG.D.0002, MG.D.0005), (MG.D.0005, MG.D.0008), (MG.D.0004, MG.D.0005, MG.D.0008), (MG.D.0005, MG.D.0008), (MG.D.0004, MG.D.0005, MG.D.0006), (MG.D.0004, MG.D.0008), (MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0010), (MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0005, MG.D.0010), (MG.D.0004, MG.D.0010), (MG.D.0005, MG.D.0010), (MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0008), (MG.D.0004, MG.D.0005, MG.D.0006), (MG.D.0004, MG.D.0010), (MG.D.0004, MG.D.0005, MG.D.0008), (MG.D.0004, MG.D.0005, MG.D.0010), (MG.D.0005, MG.D.0007)` |
| `MG.GAbs.0007` | 6 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(f(e, x), e) = u(u(e))⟩` | `(MG.D.0004, MG.D.0008), (MG.D.0005, MG.D.0008), (MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0010), (MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0010)` |
| `MG.GAbs.0008` | 3 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(u(e), f(x, e)) = f(f(e, e), u(x))⟩` | `(MG.D.0006), (MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0010)` |
| `MG.GAbs.0009` | 7 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(u(x), u(e)) = f(u(e), f(x, e))⟩` | `(MG.D.0005, MG.D.0008), (MG.D.0004, MG.D.0008), (MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0010), (MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0010), (MG.D.0005, MG.D.0007)` |
| `MG.GAbs.0010` | 7 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(f(x, e), f(e, e)) = f(f(e, x), u(e))⟩` | `(MG.D.0010), (MG.D.0006), (MG.D.0007), (MG.D.0005, MG.D.0010), (MG.D.0004, MG.D.0010), (MG.D.0005, MG.D.0006), (MG.D.0004, MG.D.0006)` |
| `MG.GAbs.0011` | 7 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(u(e), f(e, x)) = f(f(e, x), f(e, e))⟩` | `(MG.D.0006), (MG.D.0005, MG.D.0006), (MG.D.0004, MG.D.0006), (MG.D.0011), (MG.D.0005, MG.D.0010), (MG.D.0004, MG.D.0010), (MG.D.0010)` |
| `MG.GAbs.0012` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(e, e) = f(f(e, e), x)⟩` | `(MG.D.0006), (MG.D.0010)` |
| `MG.GAbs.0013` | 4 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(f(e, e), u(x)) = f(e, f(x, e))⟩` | `(MG.D.0005, MG.D.0010), (MG.D.0005, MG.D.0006), (MG.D.0010), (MG.D.0006)` |
| `MG.GAbs.0014` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(g(e, x), g(e, e)) = g(e, f(e, e))⟩` | `(MG.D.0006, MG.D.0010), (MG.D.0006, MG.D.0008), (MG.D.0006, MG.D.0011)` |

## Discovered Abstract Theory Catalog (`E08_random`)

| Structure | Instances | Formal Abstract Law (Auto-Translated) | Concrete Ops |
|---|---:|---|---|
| `MG.GAbs.0001` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, f(x, g(e, e)) = g(g(e, e), g(e, x))⟩` | `(MG.D.0001, MG.D.0003), (MG.D.0001), (MG.D.0006)` |
| `MG.GAbs.0002` | 2 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x y, f(x, e) = f(u(x), f(e, y))⟩` | `(MG.D.0006), (MG.D.0005, MG.D.0006)` |
| `MG.GAbs.0003` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(f(x, e), x) = f(f(x, x), e)⟩` | `(MG.D.0001), (MG.D.0003)` |
| `MG.GAbs.0004` | 5 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, g(g(x, e), f(x, x)) = g(f(e, e), g(x, e))⟩` | `(MG.D.0006, MG.D.0008), (MG.D.0006, MG.D.0009), (MG.D.0006, MG.D.0007), (MG.D.0009, MG.D.0010), (MG.D.0002, MG.D.0006)` |
| `MG.GAbs.0005` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A | ∀ x, f(g(e, x), g(x, e)) = g(g(e, x), g(x, x))⟩` | `(MG.D.0001, MG.D.0006), (MG.D.0006, MG.D.0008), (MG.D.0001, MG.D.0010)` |
| `MG.GAbs.0006` | 3 | `⟨A, f : A→A→A, u : A→A, e : A | ∀ x, f(x, u(e)) = u(u(x))⟩` | `(MG.D.0003), (MG.D.0002), (MG.D.0009)` |
| `MG.GAbs.0007` | 9 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(f(x, e), u(e)) = f(u(e), f(e, x))⟩` | `(MG.D.0002), (MG.D.0002, MG.D.0005), (MG.D.0007), (MG.D.0002, MG.D.0004), (MG.D.0001), (MG.D.0001, MG.D.0005), (MG.D.0004, MG.D.0010), (MG.D.0004, MG.D.0011), (MG.D.0001, MG.D.0004)` |
| `MG.GAbs.0008` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(x, f(e, e)) = f(f(e, e), f(e, x))⟩` | `(MG.D.0001), (MG.D.0006)` |
| `MG.GAbs.0009` | 2 | `⟨A, u : A→A, f : A→A→A, e : A | ∀ x, f(f(e, e), f(x, x)) = f(u(e), f(e, x))⟩` | `(MG.D.0005, MG.D.0006), (MG.D.0006)` |
| `MG.GAbs.0010` | 6 | `⟨A, f : A→A→A, g : A→A→A, u : A→A, e : A | ∀ x, g(u(e), f(e, x)) = g(x, u(e))⟩` | `(MG.D.0001, MG.D.0007), (MG.D.0007, MG.D.0008), (MG.D.0001, MG.D.0008), (MG.D.0001, MG.D.0006), (MG.D.0005, MG.D.0007, MG.D.0008), (MG.D.0001, MG.D.0010)` |
| `MG.GAbs.0011` | 2 | `⟨A, f : A→A→A, u : A→A, e : A, g : A→A→A | ∀ x, f(u(x), f(e, e)) = g(f(e, e), x)⟩` | `(MG.D.0002, MG.D.0003), (MG.D.0002, MG.D.0007)` |
| `MG.GAbs.0012` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(e, x) = f(u(x), f(e, e))⟩` | `(MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0010)` |
| `MG.GAbs.0013` | 3 | `⟨A, f : A→A→A, g : A→A→A, e : A, u : A→A | ∀ x, f(g(x, e), f(x, e)) = f(e, u(x))⟩` | `(MG.D.0001, MG.D.0011), (MG.D.0010, MG.D.0011), (MG.D.0005, MG.D.0010, MG.D.0011)` |
| `MG.GAbs.0014` | 2 | `⟨A, f : A→A→A, e : A | ∀ x, f(x, e) = f(e, f(e, x))⟩` | `(MG.D.0001), (MG.D.0011)` |
| `MG.GAbs.0015` | 2 | `⟨A, f : A→A→A, u : A→A, e : A, g : A→A→A | ∀ x, f(x, u(e)) = g(x, e)⟩` | `(MG.D.0001, MG.D.0002), (MG.D.0002, MG.D.0008)` |
| `MG.GAbs.0016` | 2 | `⟨A, f : A→A→A, g : A→A→A, e : A, u : A→A | ∀ x, g(g(x, e), f(e, e)) = f(u(e), g(e, x))⟩` | `(MG.D.0001, MG.D.0006), (MG.D.0001, MG.D.0007)` |
| `MG.GAbs.0017` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(x, f(x, e)) = f(e, u(x))⟩` | `(MG.D.0004, MG.D.0006), (MG.D.0004, MG.D.0010)` |
| `MG.GAbs.0018` | 2 | `⟨A, f : A→A→A, e : A, u : A→A | ∀ x, f(f(e, e), x) = f(x, u(e))⟩` | `(MG.D.0002), (MG.D.0011)` |
| `MG.GAbs.0019` | 2 | `⟨A, u : A→A, f : A→A→A, v : A→A, e : A | ∀ x, f(v(e), f(x, x)) = f(f(e, x), u(x))⟩` | `(MG.D.0005, MG.D.0006), (MG.D.0005, MG.D.0006)` |

## Autonomous Abstraction Hierarchy (`E08_neural_abs`)

```mermaid
flowchart LR
    MG_GAbs_0001["MG.GAbs.0001 (2 inst)"]
    MG_GInst_0001_1["MG.GInst.0001_1: MG.T.0003"] --> MG_GAbs_0001
    MG_GInst_0001_2["MG.GInst.0001_2: MG.T.0005"] --> MG_GAbs_0001
    MG_GAbs_0002["MG.GAbs.0002 (5 inst)"]
    MG_GInst_0002_1["MG.GInst.0002_1: MG.T.0007"] --> MG_GAbs_0002
    MG_GInst_0002_2["MG.GInst.0002_2: MG.T.0010"] --> MG_GAbs_0002
    MG_GInst_0002_3["MG.GInst.0002_3: MG.T.0015"] --> MG_GAbs_0002
    MG_GInst_0002_4["MG.GInst.0002_4: MG.T.0022"] --> MG_GAbs_0002
    MG_GInst_0002_5["MG.GInst.0002_5: MG.T.0070"] --> MG_GAbs_0002
    MG_GAbs_0003["MG.GAbs.0003 (3 inst)"]
    MG_GInst_0003_1["MG.GInst.0003_1: MG.T.0004"] --> MG_GAbs_0003
    MG_GInst_0003_2["MG.GInst.0003_2: MG.T.0008"] --> MG_GAbs_0003
    MG_GInst_0003_3["MG.GInst.0003_3: MG.T.0009"] --> MG_GAbs_0003
    MG_GAbs_0004["MG.GAbs.0004 (13 inst)"]
    MG_GInst_0004_1["MG.GInst.0004_1: MG.T.0016"] --> MG_GAbs_0004
    MG_GInst_0004_2["MG.GInst.0004_2: MG.T.0019"] --> MG_GAbs_0004
    MG_GInst_0004_3["MG.GInst.0004_3: MG.T.0020"] --> MG_GAbs_0004
    MG_GInst_0004_4["MG.GInst.0004_4: MG.T.0023"] --> MG_GAbs_0004
    MG_GInst_0004_5["MG.GInst.0004_5: MG.T.0026"] --> MG_GAbs_0004
    MG_GInst_0004_6["MG.GInst.0004_6: MG.T.0029"] --> MG_GAbs_0004
    MG_GInst_0004_7["MG.GInst.0004_7: MG.T.0033"] --> MG_GAbs_0004
    MG_GInst_0004_8["MG.GInst.0004_8: MG.T.0034"] --> MG_GAbs_0004
    MG_GInst_0004_9["MG.GInst.0004_9: MG.T.0038"] --> MG_GAbs_0004
    MG_GInst_0004_10["MG.GInst.0004_10: MG.T.0042"] --> MG_GAbs_0004
    MG_GInst_0004_11["MG.GInst.0004_11: MG.T.0043"] --> MG_GAbs_0004
    MG_GInst_0004_12["MG.GInst.0004_12: MG.T.0051"] --> MG_GAbs_0004
    MG_GInst_0004_13["MG.GInst.0004_13: MG.T.0075"] --> MG_GAbs_0004
    MG_GAbs_0005["MG.GAbs.0005 (7 inst)"]
    MG_GInst_0005_1["MG.GInst.0005_1: MG.T.0011"] --> MG_GAbs_0005
    MG_GInst_0005_2["MG.GInst.0005_2: MG.T.0018"] --> MG_GAbs_0005
    MG_GInst_0005_3["MG.GInst.0005_3: MG.T.0025"] --> MG_GAbs_0005
    MG_GInst_0005_4["MG.GInst.0005_4: MG.T.0028"] --> MG_GAbs_0005
    MG_GInst_0005_5["MG.GInst.0005_5: MG.T.0035"] --> MG_GAbs_0005
    MG_GInst_0005_6["MG.GInst.0005_6: MG.T.0053"] --> MG_GAbs_0005
    MG_GInst_0005_7["MG.GInst.0005_7: MG.T.0067"] --> MG_GAbs_0005
    MG_GAbs_0006["MG.GAbs.0006 (20 inst)"]
    MG_GInst_0006_1["MG.GInst.0006_1: MG.T.0012"] --> MG_GAbs_0006
    MG_GInst_0006_2["MG.GInst.0006_2: MG.T.0021"] --> MG_GAbs_0006
    MG_GInst_0006_3["MG.GInst.0006_3: MG.T.0027"] --> MG_GAbs_0006
    MG_GInst_0006_4["MG.GInst.0006_4: MG.T.0030"] --> MG_GAbs_0006
    MG_GInst_0006_5["MG.GInst.0006_5: MG.T.0036"] --> MG_GAbs_0006
    MG_GInst_0006_6["MG.GInst.0006_6: MG.T.0037"] --> MG_GAbs_0006
    MG_GInst_0006_7["MG.GInst.0006_7: MG.T.0041"] --> MG_GAbs_0006
    MG_GInst_0006_8["MG.GInst.0006_8: MG.T.0044"] --> MG_GAbs_0006
    MG_GInst_0006_9["MG.GInst.0006_9: MG.T.0045"] --> MG_GAbs_0006
    MG_GInst_0006_10["MG.GInst.0006_10: MG.T.0047"] --> MG_GAbs_0006
    MG_GInst_0006_11["MG.GInst.0006_11: MG.T.0049"] --> MG_GAbs_0006
    MG_GInst_0006_12["MG.GInst.0006_12: MG.T.0050"] --> MG_GAbs_0006
    MG_GInst_0006_13["MG.GInst.0006_13: MG.T.0052"] --> MG_GAbs_0006
    MG_GInst_0006_14["MG.GInst.0006_14: MG.T.0054"] --> MG_GAbs_0006
    MG_GInst_0006_15["MG.GInst.0006_15: MG.T.0055"] --> MG_GAbs_0006
    MG_GInst_0006_16["MG.GInst.0006_16: MG.T.0062"] --> MG_GAbs_0006
    MG_GInst_0006_17["MG.GInst.0006_17: MG.T.0063"] --> MG_GAbs_0006
    MG_GInst_0006_18["MG.GInst.0006_18: MG.T.0064"] --> MG_GAbs_0006
    MG_GInst_0006_19["MG.GInst.0006_19: MG.T.0071"] --> MG_GAbs_0006
    MG_GInst_0006_20["MG.GInst.0006_20: MG.T.0080"] --> MG_GAbs_0006
    MG_GAbs_0007["MG.GAbs.0007 (6 inst)"]
    MG_GInst_0007_1["MG.GInst.0007_1: MG.T.0019"] --> MG_GAbs_0007
    MG_GInst_0007_2["MG.GInst.0007_2: MG.T.0026"] --> MG_GAbs_0007
    MG_GInst_0007_3["MG.GInst.0007_3: MG.T.0029"] --> MG_GAbs_0007
    MG_GInst_0007_4["MG.GInst.0007_4: MG.T.0033"] --> MG_GAbs_0007
    MG_GInst_0007_5["MG.GInst.0007_5: MG.T.0042"] --> MG_GAbs_0007
    MG_GInst_0007_6["MG.GInst.0007_6: MG.T.0043"] --> MG_GAbs_0007
    MG_GAbs_0008["MG.GAbs.0008 (3 inst)"]
    MG_GInst_0008_1["MG.GInst.0008_1: MG.T.0013"] --> MG_GAbs_0008
    MG_GInst_0008_2["MG.GInst.0008_2: MG.T.0032"] --> MG_GAbs_0008
    MG_GInst_0008_3["MG.GInst.0008_3: MG.T.0059"] --> MG_GAbs_0008
    MG_GAbs_0009["MG.GAbs.0009 (7 inst)"]
    MG_GInst_0009_1["MG.GInst.0009_1: MG.T.0030"] --> MG_GAbs_0009
    MG_GInst_0009_2["MG.GInst.0009_2: MG.T.0037"] --> MG_GAbs_0009
    MG_GInst_0009_3["MG.GInst.0009_3: MG.T.0044"] --> MG_GAbs_0009
    MG_GInst_0009_4["MG.GInst.0009_4: MG.T.0045"] --> MG_GAbs_0009
    MG_GInst_0009_5["MG.GInst.0009_5: MG.T.0047"] --> MG_GAbs_0009
    MG_GInst_0009_6["MG.GInst.0009_6: MG.T.0050"] --> MG_GAbs_0009
    MG_GInst_0009_7["MG.GInst.0009_7: MG.T.0080"] --> MG_GAbs_0009
    MG_GAbs_0010["MG.GAbs.0010 (7 inst)"]
    MG_GInst_0010_1["MG.GInst.0010_1: MG.T.0024"] --> MG_GAbs_0010
    MG_GInst_0010_2["MG.GInst.0010_2: MG.T.0039"] --> MG_GAbs_0010
    MG_GInst_0010_3["MG.GInst.0010_3: MG.T.0048"] --> MG_GAbs_0010
    MG_GInst_0010_4["MG.GInst.0010_4: MG.T.0060"] --> MG_GAbs_0010
    MG_GInst_0010_5["MG.GInst.0010_5: MG.T.0061"] --> MG_GAbs_0010
    MG_GInst_0010_6["MG.GInst.0010_6: MG.T.0069"] --> MG_GAbs_0010
    MG_GInst_0010_7["MG.GInst.0010_7: MG.T.0074"] --> MG_GAbs_0010
    MG_GAbs_0011["MG.GAbs.0011 (7 inst)"]
    MG_GInst_0011_1["MG.GInst.0011_1: MG.T.0040"] --> MG_GAbs_0011
    MG_GInst_0011_2["MG.GInst.0011_2: MG.T.0056"] --> MG_GAbs_0011
    MG_GInst_0011_3["MG.GInst.0011_3: MG.T.0057"] --> MG_GAbs_0011
    MG_GInst_0011_4["MG.GInst.0011_4: MG.T.0065"] --> MG_GAbs_0011
    MG_GInst_0011_5["MG.GInst.0011_5: MG.T.0066"] --> MG_GAbs_0011
    MG_GInst_0011_6["MG.GInst.0011_6: MG.T.0068"] --> MG_GAbs_0011
    MG_GInst_0011_7["MG.GInst.0011_7: MG.T.0073"] --> MG_GAbs_0011
    MG_GAbs_0012["MG.GAbs.0012 (2 inst)"]
    MG_GInst_0012_1["MG.GInst.0012_1: MG.T.0025"] --> MG_GAbs_0012
    MG_GInst_0012_2["MG.GInst.0012_2: MG.T.0067"] --> MG_GAbs_0012
    MG_GAbs_0013["MG.GAbs.0013 (4 inst)"]
    MG_GInst_0013_1["MG.GInst.0013_1: MG.T.0058"] --> MG_GAbs_0013
    MG_GInst_0013_2["MG.GInst.0013_2: MG.T.0076"] --> MG_GAbs_0013
    MG_GInst_0013_3["MG.GInst.0013_3: MG.T.0077"] --> MG_GAbs_0013
    MG_GInst_0013_4["MG.GInst.0013_4: MG.T.0081"] --> MG_GAbs_0013
    MG_GAbs_0014["MG.GAbs.0014 (3 inst)"]
    MG_GInst_0014_1["MG.GInst.0014_1: MG.T.0072"] --> MG_GAbs_0014
    MG_GInst_0014_2["MG.GInst.0014_2: MG.T.0078"] --> MG_GAbs_0014
    MG_GInst_0014_3["MG.GInst.0014_3: MG.T.0082"] --> MG_GAbs_0014
```