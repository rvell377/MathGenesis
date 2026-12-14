# MathGenesis v4.5: `2x2` Factorial (`{Random, Enum} x {weak, factor}`) + 3 Reference Conditions (`Q0, Q1, Q4`) Ablation Report

- **Git commit**: `60cd62c` | **Schemas**: 12 | **Binary ops**: 115
- **Design**: `2x2` Factorial (`{Random, Enum} x {weak, factor}`: `Q2_weak`, `Q3_weak`, `Q2_factor`, `Q3_factor`) + 3 Reference Conditions (`Q0`, `Q1`, `Q4`)
- **v4.5 Certification**: 5-certificate non-degeneracy (incl. `CertNonIdentityPhi`) & strict Lean theorem guards
- **Budget**: `max_candidates=1000`, `max_lean_retries=5` (retry-on-proof-failure enabled for `Q2_*`/`Q3_*`)
- **Seeds (for `Q2_weak`, `Q2_factor`)**: `[4401, 4402, 4403, 4404, 4405]` (5 seeds)
- **Timing Isolation**: `Q4` post-search diagnostic candidate re-scan (`1.015s`) is excluded from both `search_time_sec` and `wall_time_sec`
- **All runs independently verified by Lean 4 CLI (`used_axioms == []`)**: `True`

## 1. 7-Condition Summary (`2x2` Factorial + 3 Reference Conditions)
| Cond | Description | Two-Sided | **Cert. Non-Deg** | RProj / Const | Non-Deg Elev (Assoc) | Clean Gain (Non-Deg / RProj) | Cands Tested | Search Time | Wall Time | CLI |
| --- | --- | --- | --- | --- | --- | --- | ---: | ---: | ---: | :---: |
| `Q0` | Ref: No quotient (baseline) | 0 | **0** | 0 / 0 | 0 (0) | +0 (+0 / +0) | 0 | 0.0s | 185.6s | `PASS` |
| `Q1` | Ref: Constant map `phi(x)=c0` | 115 | **0** | 0 / 115 | 0 (0) | +0 (+0 / +0) | 115 | 77.7s | 287.1s | `PASS` |
| `Q2_weak` | 2x2: Random (idem+cong2, 5 seeds) | 80.6 ± 2.2 | **60.0 ± 3.8** | 20.6 ± 2.4 / 0.0 ± 0.0 | 48.6 ± 6.8 (3.4 ± 0.9) | +1.6 ± 1.7 (+0.0 ± 0.0 / +1.6 ± 1.7) | 21991.6 ± 294.8 | 151.2 ± 17.6s | 417.5 ± 43.8s | `PASS` |
| `Q3_weak` | 2x2: Enum (idem+cong2) | 82 | **44** | 38 / 0 | 41 (1) | +0 (+0 / +0) | 7384 | 124.4s | 408.2s | `PASS` |
| `Q2_factor` | 2x2: Random (idem+cong2+factorL, 5 seeds) | 67.8 ± 2.2 | **60.4 ± 0.9** | 7.4 ± 1.5 / 0.0 ± 0.0 | 42.0 ± 3.1 (3.8 ± 0.4) | +2.0 ± 0.0 (+0.0 ± 0.0 / +2.0 ± 0.0) | 36357.2 ± 518.4 | 180.8 ± 36.4s | 487.4 ± 41.5s | `PASS` |
| `Q3_factor` | 2x2: Enum (idem+cong2+factorL) | 71 | **61** | 10 / 0 | 68 (4) | +2 (+0 / +2) | 12921 | 112.0s | 404.7s | `PASS` |
| `Q4` | Ref: MG behavioral partition | 43 | **35** | 8 / 0 | 40 (1) | +19 (+3 / +16) | 14537 | 59.6s | 328.9s | `PASS` |

## 2. Pairwise Statistical Tests: Q4 vs. Q2/Q3 Baselines

### 2.1 Op-Level Exact Paired Sign Test & Schema-Level Paired Permutation Test (10,000 perms)
| Comparison | Cert. Non-Deg (Sign / Schema Perm) | Non-Deg Elev (Sign / Schema Perm) | Clean Gain (Sign / Schema Perm) | Clean Gain Non-Deg (Sign / Schema Perm) |
| --- | --- | --- | --- | --- |
| `Q4 vs Q2_weak` | 14W-36L ($p=0.0026$) / $p_\text{perm}=0.0082$ | 18W-24L ($p=0.4408$) / $p_\text{perm}=0.4667$ | 5W-0L ($p=0.0625$) / $p_\text{perm}=0.1238$ | 3W-0L ($p=0.2500$) / $p_\text{perm}=0.4946$ |
| `Q4 vs Q3_weak` | 11W-20L ($p=0.1496$) / $p_\text{perm}=0.3360$ | 11W-16L ($p=0.4421$) / $p_\text{perm}=1.0000$ | 5W-0L ($p=0.0625$) / $p_\text{perm}=0.1276$ | 3W-0L ($p=0.2500$) / $p_\text{perm}=0.4955$ |
| `Q4 vs Q2_factor` | 3W-33L ($p=0.0000$) / $p_\text{perm}=0.0021$ | 16W-17L ($p=1.0000$) / $p_\text{perm}=0.8667$ | 5W-0L ($p=0.0625$) / $p_\text{perm}=0.1174$ | 3W-0L ($p=0.2500$) / $p_\text{perm}=0.4980$ |
| `Q4 vs Q3_factor` | 0W-26L ($p=0.0000$) / $p_\text{perm}=0.0041$ | 0W-18L ($p=0.0000$) / $p_\text{perm}=0.0022$ | 5W-0L ($p=0.0625$) / $p_\text{perm}=0.1287$ | 3W-0L ($p=0.2500$) / $p_\text{perm}=0.4986$ |

### 2.2 Schema-Level Cluster Bootstrap 95% CI & Schema x Seed 2-Stage Hierarchical Bootstrap 95% CI (10,000 resamples)
| Comparison | Cert. Non-Deg (Cluster / Hierarchical 95% CI) | Non-Deg Elev (Cluster / Hierarchical 95% CI) | Clean Gain (Cluster / Hierarchical 95% CI) | Clean Gain Non-Deg (Cluster / Hierarchical 95% CI) |
| --- | --- | --- | --- | --- |
| `Q4 vs Q2_weak` | `-25.0` `[-41.4, -10.6]` / H: `[-41.4, -10.0]` | `-8.6` `[-29.2, +12.6]` / H: `[-29.4, +12.8]` | `+17.4` `[+2.0, +38.0]` / H: `[+2.0, +37.4]` | `+3.0` `[+0.0, +8.0]` / H: `[+0.0, +8.0]` |
| `Q4 vs Q3_weak` | `-9.0` `[-23.0, +6.0]` | `-1.0` `[-16.0, +21.0]` | `+19.0` `[+2.0, +41.0]` | `+3.0` `[+0.0, +8.0]` |
| `Q4 vs Q2_factor` | `-25.4` `[-42.2, -12.0]` / H: `[-41.4, -11.8]` | `-2.0` `[-19.6, +17.2]` / H: `[-20.4, +17.8]` | `+17.0` `[+2.0, +37.0]` / H: `[+2.0, +37.0]` | `+3.0` `[+0.0, +8.0]` / H: `[+0.0, +7.0]` |
| `Q4 vs Q3_factor` | `-26.0` `[-42.0, -13.0]` | `-28.0` `[-44.0, -15.0]` | `+17.0` `[+2.0, +36.0]` | `+3.0` `[+0.0, +8.0]` |
