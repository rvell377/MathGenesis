# MathGenesis v4.5: Claim-to-Theorem Lean-Certified Quotient Discovery, Causal Attribution & All-Candidate Exact MDL Report

## 1. Reproducibility Manifest & Independent CLI Verification
- **Git commit**: `60cd62c` | **Schemas**: 36/36 | **Binary ops**: 355
- **Polymorphic general lifting theorems proved (`used_axioms == []`)**: ['MG.Lift.FactorL_OpIdem']
- **Total committed declarations (library + all evaluation proofs)**: 10005 (eval proofs: 1343)
- **Independent Lean 4 CLI verification**: `True` (`used_axioms == []`)
- **1-to-1 Certificate Manifest (`certificates_manifest.jsonl`)**: 2301 entries | **Compressed Export (`v45_quotient_export.lean.gz`)**: 328,961 bytes
- **Elapsed wall time**: 1406.48s

## 2. Claim-to-Theorem Lean-Certified Algebraic Classification (Zero Sample Inputs)
| Lean-Certified Algebraic Class (Two-Sided Quotients) | Count |
| --- | ---: |
| `lean_certified_idempotent_monoid` | 7 |
| `lean_certified_non_associative_left_unital_magma` | 54 |
| `lean_certified_non_commutative_non_idempotent_monoid` | 1 |
| `lean_certified_non_degenerate_unclassified` | 5 |
| `lean_certified_non_idempotent_monoid` | 15 |
| `lean_certified_right_projection` | 16 |

### Lean-Backed Degeneracy Breakdown (Two-Sided Quotients = 98)
| Degeneracy Class | Count |
| --- | ---: |
| `certified_non_degenerate` | 82 |
| `proved_right_projection` | 16 |

### Observational (Unproved) Notes on Certified Non-Degenerate Two-Sided Quotients
- Observationally commutative (`comm = unknown` in Lean): 22
- Sampled closed subalgebra Cayley table classes (`|phi(S)| <= 6`, observational): 4

## 3. Clean Held-Out Evaluation (4-Condition Causal Separation: B / B+C / B+Q / B+C+Q)
- **Clean held-out equations**: 2951
- **B (Baseline induction)**: 1040 / 2951 (35.24%)
- **B+C (Baseline + Concept)**: 1056 / 2951 (35.78%, +16)
- **B+Q (Baseline + Quotient)**: 1059 / 2951 (35.89%, +19)
- **B+C+Q (Augmented)**: 1059 / 2951 (35.89%, +19)
- **Causal Gain Decomposition**: `c_only_gain=0`, `q_only_gain=3`, `cq_both_gain=16`
  - Certified non-degenerate two-sided (+3): `c_only=0`, `q_only=3`, `cq_both=0`
  - Proved right-projection two-sided (+16): `c_only=0`, `q_only=0`, `cq_both=16`
- **Schema-level 10,000-resample Cluster Bootstrap 95% CI (all gains)**: `+0.64 pp` `[0.03, 1.46]`
- **Schema-level Cluster Bootstrap 95% CI (certified non-degenerate gains)**: `+0.10 pp` `[0.00, 0.27]`
- **Schema-level Paired Sign-Flip Permutation Test (10,000 perms, seed=4501)**: All gains `obs=19` ($p=0.1296$); Non-deg `obs=3` ($p=0.5075$); B+Q vs B+C `obs=3` ($p=0.5075$)
- **Op-level Exact Paired Sign Test (`n=355` ops)**: All gains `5W-0L-350T` ($p=0.0625$); Non-deg `3W-0L-352T` ($p=0.2500$)

## 4. Stratified Analysis: By Grammar, Leave-One-Grammar-Out (LOGO), and Standard vs. Fresh
### 4.1 By Grammar
| Grammar | Ops | Two-Sided | Cert. Non-Deg | Lean Monoids | Non-Deg Elev (Assoc) | Clean Gain (Non-Deg) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `left_rec` | 211 | 66 | 50 | 20 | 72 (1) | +19 (+3) |
| `nested_rec` | 72 | 0 | 0 | 0 | 0 (0) | +0 (+0) |
| `shallow_case` | 72 | 32 | 32 | 3 | 44 (0) | +0 (+0) |

### 4.2 Leave-One-Grammar-Out (LOGO) Sensitivity
| Excluded Grammar | Remaining Ops | Cert. Non-Deg | Lean Monoids | Non-Deg Elev | Clean Gain (Non-Deg) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Drop `left_rec` | 144 | 32 | 3 | 44 | +0 (+0) |
| Drop `nested_rec` | 283 | 82 | 23 | 116 | +19 (+3) |
| Drop `shallow_case` | 283 | 50 | 20 | 72 | +19 (+3) |

### 4.3 Standard (6) vs. Fresh (30) Schemas
| Split | Schemas | Ops | Cert. Non-Deg | Lean Monoids | Non-Deg Elev | Clean Gain (Non-Deg) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `fresh` | 30 | 300 | 64 | 11 | 98 | +9 (+1) |
| `standard` | 6 | 55 | 18 | 12 | 18 | +10 (+2) |

## 5. Conditional Quotient-Lifted Goals (Strictly Separated)
- **Quotient-lifted**: 89 / 89 vs baseline 31 / 89

## 6. Exact Optimum Over All Retained Proof Candidates (Baseline / Concept / Quotient)
- **Optimizer**: `exact_connected_component_all_candidates` (`is_exact_over_retained_candidates=True`, max combinations/component=59049)
- **Baseline MDL AST**: 152,146 | **Greedy**: 152,682 | **Exact Optimal**: 152,146 (delta=+0, selected=0)
