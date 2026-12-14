# MathGenesis v4.3: Audit-Rigorous Quotient Algebra & Exact 0-1 Global MDL Report

## 1. Reproducibility Manifest & Verification Coverage
- **Git commit**: `43a3df5`
- **Schemas completed**: 36 / 36 (smoke=False)
- **Binary ops evaluated**: 355 (`left_rec`=211, `shallow_case`=72, `nested_rec`=72)
- **Total committed declarations (library + evaluation proofs)**: 9051 (evaluation proofs committed: 1343)
- **Independent Lean 4 CLI verification (`used_axioms == []`)**: `True` (covers 100% of library declarations AND 100% of Clean held-out & lifted evaluation proofs)
- **Elapsed wall time**: 1014.22s

## 2. Logically Sound 3-State Quotient Classification (Proved / Refuted / Unknown)
| Classification | Count |
| --- | ---: |
| `left_congruence_only` | 2 |
| `one_sided_proved_other_unknown` | 70 |
| `refuted_non_idempotent` | 76 |
| `two_sided_quotient_algebra` | 98 |
| `unproved_unknown` | 59 |

### Property-Level 3-State Breakdown (with Zero-Axiom Lean Refutations)
| Property | Proved | Refuted (Lean Certified) | Unknown |
| --- | ---: | ---: | ---: |
| `idem` | 190 | 76 (76) | 39 |
| `cong_left` | 158 | 45 (45) | 102 |
| `cong_right` | 144 | 80 (80) | 81 |
| `cong2` | 98 | 80 (80) | 127 |

## 3. Zero-Axiom Non-Degeneracy Certification & Isomorphism Classes
- **Two-sided quotient algebras (`two_sided_quotient_algebra`)**: **98**
  - **Formally certified non-degenerate (`certified_non_degenerate`)**: **82**
  - Right-projection degenerate (`right_projection`): 16
  - Left-projection / constant degenerate: 0
- **Algebraic families among certified non-degenerate two-sided quotients**:
  - `boolean_semilattice_2`: 7
  - `commutative_monoid_like`: 15
  - `non_associative_magma`: 59
  - `non_commutative_monoid_like`: 1
- **Unique finite Cayley isomorphism classes (`|Im(phi)| <= 6`, certified non-degenerate two-sided)**: 4

### Law Elevation Breakdown (Certified Non-Degenerate Two-Sided vs Degenerate/Other)
- **Certified non-degenerate two-sided quotient Law Elevations**: **116** (associativity elevations: **1**)
- Right-projection two-sided Law Elevations: 48 (associativity: 13)
- All other (non-two-sided) Law Elevations: 205
- Total Law Elevations: 369 (raw Lean refutations: 369)

## 4. Strictly Separated Clean Held-Out Evaluation (Zero Data Leakage)
- **Clean held-out equations evaluated (zero overlap with `baseline_lemmas`)**: 2951
- **Baseline induction proved**: 1040 / 2951 (35.24%)
- **Augmented (baseline ∪ concept ∪ quotient) proved**: 1059 / 2951 (35.89%)
- **Net concept/quotient-only gains on Clean held-out**: **+19** (from certified non-degenerate two-sided quotients: **+3**; from right-projection quotients: +16)

## 5. Conditional Quotient-Lifted Goals (Reported Separately, Excluded from Clean MDL)
- **Quotient-lifted goals proved**: 89 / 89 vs baseline induction 31 / 89

## 6. Exact Connected-Component 0-1 Global MDL (Clean Held-Out Only)
- **Optimizer method**: `exact_connected_component_01` (`is_exact_global_opt=True`)
- **Dependency coupling graph**: max concept component size = `1`, max goal component size = `10`
- **Shared Clean held-out goals**: 1040 (unresolved refs: `0`)
- **Baseline MDL AST**: 152,146 (proofs=108,902, deps=43,244)
- **Per-proof greedy MDL AST**: 152,682 (delta=-536)
- **Exact Global Optimal MDL AST**: 152,146 (delta=+0, selected concepts=0)
- **Amortization analysis** (concepts with >=1 shorter shared Clean proof): 2 concepts
  - `concept_0006`: 2 goals, saving=-132 AST (avg -66.0/goal), overhead=+402 AST, min_goals_to_amortize=7
  - `concept_0079`: 2 goals, saving=-152 AST (avg -76.0/goal), overhead=+418 AST, min_goals_to_amortize=6

## 7. Generator Grammar Bias Analysis
- Ops with a sample left-identity base constructor `f(c_i, y) = y`: 352 / 355 (99.2%)
- Ops with a sample left-absorbing base constructor `f(c_i, y) = c_i`: 8 / 355 (2.3%)
