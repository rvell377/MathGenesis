# MathGenesis v4.4: Claim-to-Theorem Lean-Certified Quotient Discovery & All-Candidate Exact MDL Report

## 1. Reproducibility Manifest & Independent CLI Verification
- **Git commit**: `065de98` | **Schemas**: 36/36 | **Binary ops**: 355
- **Polymorphic general lifting theorems proved (`used_axioms == []`)**: ['MG.Lift.FactorL_OpIdem']
- **Total committed declarations (library + all evaluation proofs)**: 9700 (eval proofs: 1343)
- **Independent Lean 4 CLI verification**: `True` (`used_axioms == []`)
- **Elapsed wall time**: 924.46s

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

## 3. Clean Held-Out Evaluation (No Exact Normalized Overlap with Baseline Lemmas)
- **Clean held-out equations**: 2951
- **Baseline induction**: 1040 / 2951 (35.24%)
- **Augmented**: 1059 / 2951 (35.89%)
- **Net gains**: **+19** (certified non-degenerate: **+3**; proved right-projection: +16)
- **Schema-level 10,000-resample Cluster Bootstrap 95% CI (all gains)**: `+0.64 pp` `[0.03, 1.49]`
- **Schema-level Cluster Bootstrap 95% CI (certified non-degenerate gains)**: `+0.10 pp` `[0.00, 0.27]`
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
