# MathGenesis v4.4: 2x2+1 Factorial Q0-Q4 Quotient Discovery Ablation Report

- **Git commit**: `065de98` | **Schemas**: 12 | **Binary ops**: 115
- **Budget**: `max_candidates=1000`, `max_lean_retries=5` (retry-on-proof-failure enabled for `Q2_*`/`Q3_*`)
- **Seeds (for `Q2_weak`, `Q2_factor`)**: `[4401, 4402, 4403, 4404, 4405]`
- **All runs independently verified by Lean 4 CLI (`used_axioms == []`)**: `True`

## 1. 7-Condition Factorial Summary (Unified Candidate & Wall-Time Accounting)
| Cond | Description | Two-Sided | **Cert. Non-Deg** | RProj / Const | Non-Deg Elev (Assoc) | Clean Gain (Non-Deg / RProj) | Cands Tested | Wall Time | CLI |
| --- | --- | --- | --- | --- | --- | --- | ---: | ---: | :---: |
| `Q0` | No quotient (baseline) | 0 | **0** | 0 / 0 | 0 (0) | +0 (+0 / +0) | 0 | 222.6s | `PASS` |
| `Q1` | Constant map `phi(x)=c0` | 115 | **0** | 0 / 115 | 0 (0) | +0 (+0 / +0) | 115 | 336.8s | `PASS` |
| `Q2_weak` | Random (idem+cong2) | 80.6 ± 2.2 | **60.0 ± 3.8** | 20.6 ± 2.4 / 0.0 ± 0.0 | 48.6 ± 6.8 (3.4 ± 0.9) | +1.6 ± 1.7 (+0.0 ± 0.0 / +1.6 ± 1.7) | 21991.6 ± 294.8 | 412.4 ± 12.6s | `PASS` |
| `Q3_weak` | Enum (idem+cong2) | 82 | **44** | 38 / 0 | 41 (1) | +0 (+0 / +0) | 7384 | 397.2s | `PASS` |
| `Q2_factor` | Random (idem+cong2+factorL) | 67.8 ± 2.2 | **60.4 ± 0.9** | 7.4 ± 1.5 / 0.0 ± 0.0 | 42.0 ± 3.1 (3.8 ± 0.4) | +2.0 ± 0.0 (+0.0 ± 0.0 / +2.0 ± 0.0) | 36357.2 ± 518.4 | 408.9 ± 4.8s | `PASS` |
| `Q3_factor` | Enum (idem+cong2+factorL) | 71 | **61** | 10 / 0 | 68 (4) | +2 (+0 / +2) | 12921 | 380.9s | `PASS` |
| `Q4` | MG behavioral partition | 43 | **35** | 8 / 0 | 40 (1) | +19 (+3 / +16) | 14537 | 319.0s | `PASS` |

## 2. Pairwise Statistical Tests: Q4 vs. Q2/Q3 Baselines
(Op-level Exact Paired Sign Test + 10,000-resample Schema-level Cluster Bootstrap 95% CI on total difference)

| Comparison | Cert. Non-Deg (Sign Test / Total Diff 95% CI) | Non-Deg Elev (Sign Test / Total Diff 95% CI) | Clean Gain (Sign Test / Total Diff 95% CI) | Clean Gain Non-Deg (Sign Test / Total Diff 95% CI) |
| --- | --- | --- | --- | --- |
| `Q4 vs Q2_weak` | 14W-36L ($p=0.0026$) / `-25.0` `[-41.4, -10.6]` | 18W-24L ($p=0.4408$) / `-8.6` `[-29.2, +12.6]` | 5W-0L ($p=0.0625$) / `+17.4` `[+2.0, +38.0]` | 3W-0L ($p=0.2500$) / `+3.0` `[+0.0, +8.0]` |
| `Q4 vs Q3_weak` | 11W-20L ($p=0.1496$) / `-9.0` `[-23.0, +6.0]` | 11W-16L ($p=0.4421$) / `-1.0` `[-16.0, +21.0]` | 5W-0L ($p=0.0625$) / `+19.0` `[+2.0, +41.0]` | 3W-0L ($p=0.2500$) / `+3.0` `[+0.0, +8.0]` |
| `Q4 vs Q2_factor` | 3W-33L ($p=0.0000$) / `-25.4` `[-42.2, -12.0]` | 16W-17L ($p=1.0000$) / `-2.0` `[-19.6, +17.2]` | 5W-0L ($p=0.0625$) / `+17.0` `[+2.0, +37.0]` | 3W-0L ($p=0.2500$) / `+3.0` `[+0.0, +8.0]` |
| `Q4 vs Q3_factor` | 0W-26L ($p=0.0000$) / `-26.0` `[-42.0, -13.0]` | 0W-18L ($p=0.0000$) / `-28.0` `[-44.0, -15.0]` | 5W-0L ($p=0.0625$) / `+17.0` `[+2.0, +36.0]` | 3W-0L ($p=0.2500$) / `+3.0` `[+0.0, +8.0]` |
