# MathGenesis v4.0-alpha: Autonomous Concept Invention Report

- **Foundation**: `F1` (zero classical axioms, `any_axioms = False`)
- **Independent Lean 4.24.0 CLI Verification**: `cli_verified = True`
- **Falsification Check**: `false_tested = 54`, `false_accepted = 0`
- **Elapsed Time**: `46.24s`
- **Schemas Tested**: `6` (`[[0, 1], [0, 1, 1], [0, 1, 1, 1], [0, 2], [0, 1, 2], [0, 0, 1]]`)
- **Binary Ops Synthesized**: `41`
- **Behavioral Collapses Triggered**: `32`
- **Concepts Formalized (`phi` + `Ker`)**: `32`
- **Concepts with Proved Factorization + Congruence**: `27`
- **Total Concept Theorems Proved in F1**: `121`

## Aggregate Held-Out Solve Rate & MDL Compression

| Metric | Value |
|---|---|
| Total Held-Out Complex Equations (size 6-12) | 443 |
| Structural Induction Only | 159 / 443 (35.9%) |
| Concrete Lemmas + Induction | 242 / 443 (54.6%) |
| **Invented Concept `phi` (Induction-Free Rewriting)** | **86 / 443 (19.4%)** |
| **Invented Concept `phi` + Fallback Induction** | **270 / 443 (61.0%)** |
| Shared Equations (IndOnly ∩ ConceptOnly) | 14 |
| Gross Proof AST (IndOnly on Shared) | 1722 |
| Gross Proof AST (ConceptOnly on Shared Ind) | 854 |
| **Gross Proof Savings vs IndOnly** | **868 AST nodes** |
| Shared Compressed Equations (ConcreteLemmas ∩ ConceptOnly) | 58 |
| Baseline Total Library AST (incl. concrete lemmas overhead) | 40468 |
| Concept Library Total AST (incl. concept overhead) | 40110 |
| Net MDL Delta (BaselineLib - ConceptLib) | 358 |
| Concepts with Positive Net MDL Compression | 13 / 27 |

## Per-Schema Summary

| Schema | Binary Ops | Triggered | Concepts Formalized | With Congruence | Concept Theorems |
|---|---|---|---|---|---|
| `(0, 1)` | 1 | 0 | 0 | 0 | 0 |
| `(0, 1, 1)` | 8 | 6 | 6 | 6 | 26 |
| `(0, 1, 1, 1)` | 8 | 8 | 8 | 8 | 32 |
| `(0, 2)` | 8 | 5 | 5 | 4 | 14 |
| `(0, 1, 2)` | 8 | 8 | 8 | 4 | 24 |
| `(0, 0, 1)` | 8 | 5 | 5 | 5 | 25 |

## Per-Concept Results (Held-Out Solve Rate & Honest MDL)

| ID | Schema | Op | Part | Laws | HeldOut | IndOnly | Lemmas | ConceptOnly | Concept+Ind | SaveVsInd | Overhead | NetMDL |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `(0, 1, 1)` | `MG.Op.0006` | 3/12 | `cong_left,factor_left,idem,img_right` | 20 | 4 | 20 | 17 | 20 | 128 | 498 | 470 |
| 2 | `(0, 1, 1)` | `MG.Op.0007` | 3/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 19 | 10 | 13 | 0 | 13 | 0 | 618 | 396 |
| 3 | `(0, 1, 1)` | `MG.Op.0008` | 4/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 19 | 10 | 13 | 0 | 13 | 0 | 618 | 396 |
| 4 | `(0, 1, 1)` | `MG.Op.0009` | 4/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 10 | 14 | 0 | 14 | 0 | 686 | 536 |
| 5 | `(0, 1, 1)` | `MG.Op.0011` | 4/12 | `cong_left,factor_left,idem,img_right` | 20 | 2 | 2 | 16 | 16 | 132 | 498 | -366 |
| 6 | `(0, 1, 1)` | `MG.Op.0013` | 4/12 | `cong_left,factor_left,idem` | 20 | 6 | 6 | 0 | 6 | 0 | 448 | -234 |
| 7 | `(0, 1, 1, 1)` | `MG.Op.0017` | 2/12 | `cong_left,factor_left,idem,img_right` | 17 | 7 | 17 | 10 | 17 | 90 | 564 | 508 |
| 8 | `(0, 1, 1, 1)` | `MG.Op.0018` | 2/12 | `cong_left,factor_left,idem,img_right` | 17 | 7 | 17 | 10 | 17 | 90 | 564 | 508 |
| 9 | `(0, 1, 1, 1)` | `MG.Op.0019` | 2/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 9 | 2 | 3 | 0 | 3 | 0 | 690 | 432 |
| 10 | `(0, 1, 1, 1)` | `MG.Op.0020` | 3/12 | `cong_left,factor_left,idem,img_right` | 20 | 4 | 20 | 17 | 20 | 248 | 564 | 508 |
| 11 | `(0, 1, 1, 1)` | `MG.Op.0021` | 3/12 | `cong_left,factor_left,idem,img_right` | 20 | 2 | 2 | 16 | 16 | 180 | 606 | -426 |
| 12 | `(0, 1, 1, 1)` | `MG.Op.0022` | 6/12 | `cong_left,factor_left,idem` | 0 | 0 | 0 | 0 | 0 | 0 | 494 | -494 |
| 13 | `(0, 1, 1, 1)` | `MG.Op.0023` | 6/12 | `cong_left,factor_left,idem` | 0 | 0 | 0 | 0 | 0 | 0 | 494 | -494 |
| 14 | `(0, 1, 1, 1)` | `MG.Op.0024` | 3/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 7 | 7 | 0 | 7 | 0 | 690 | -476 |
| 15 | `(0, 2)` | `MG.Op.0028` | 3/12 | `cong_left,factor_left,idem` | 13 | 2 | 2 | 0 | 2 | 0 | 432 | -160 |
| 16 | `(0, 2)` | `MG.Op.0030` | 3/12 | `cong_left,factor_left,idem` | 3 | 0 | 0 | 0 | 0 | 0 | 426 | -52 |
| 18 | `(0, 2)` | `MG.Op.0033` | 3/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 13 | 2 | 2 | 0 | 2 | 0 | 648 | -452 |
| 19 | `(0, 2)` | `MG.Op.0035` | 4/12 | `cong_left,factor_left,idem` | 13 | 2 | 2 | 0 | 2 | 0 | 432 | -224 |
| 24 | `(0, 1, 2)` | `MG.Op.0043` | 3/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 13 | 14 | 0 | 14 | 0 | 682 | 432 |
| 25 | `(0, 1, 2)` | `MG.Op.0044` | 3/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 13 | 14 | 0 | 14 | 0 | 682 | 432 |
| 26 | `(0, 1, 2)` | `MG.Op.0045` | 3/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 9 | 9 | 0 | 9 | 0 | 750 | -510 |
| 27 | `(0, 1, 2)` | `MG.Op.0046` | 3/12 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 9 | 9 | 0 | 9 | 0 | 750 | -510 |
| 28 | `(0, 0, 1)` | `MG.Op.0050` | 4/8 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 13 | 14 | 0 | 14 | 0 | 568 | 376 |
| 29 | `(0, 0, 1)` | `MG.Op.0051` | 2/8 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 7 | 16 | 0 | 16 | 0 | 498 | 120 |
| 30 | `(0, 0, 1)` | `MG.Op.0053` | 2/8 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 7 | 13 | 0 | 13 | 0 | 498 | 174 |
| 31 | `(0, 0, 1)` | `MG.Op.0055` | 2/8 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 5 | 6 | 0 | 6 | 0 | 498 | -182 |
| 32 | `(0, 0, 1)` | `MG.Op.0057` | 2/8 | `cong_left,factor_left,idem,img_absorb_right,img_endo` | 20 | 6 | 7 | 0 | 7 | 0 | 498 | -350 |

## Case Study Spotlight: `(0, 1, 1)` Constructor-Counting Normalizer (`N_2`)

- **Operation**: `MG.Op.0006` with branches `["('var', 'y')", "('var', 'ih0')", "('ctor', 1, (('var', 'ih0'),))"]`
- **Behavioral Partition (left)**: `3/12` classes (ratio `0.25`)
- **Autonomously Synthesized Concept**: `MG.Concept.Phi_0001` with branches `["('ctor', 0, ())", "('var', 'ih0')", "('ctor', 2, (('var', 'ih0'),))"]`
- **Kernel Equivalence Relation**: `MG.Rel.Ker_0001` (`Eq T (phi x1) (phi x2)`, zero `Quotient` axiom)
- **Proved Laws**: `['factor_left', 'cong_left', 'idem', 'img_right']`
- **Held-Out Solve Rate**: IndOnly `4/20` vs ConcreteLemmas `20/20` vs **ConceptOnly (induction-free) `17/20`**
- **MDL**: Gross Proof Savings vs IndOnly = `128` AST nodes (`490` -> `362` on `4` shared equations), Concept Overhead = `498` AST nodes, Baseline Lemmas Overhead = `968` AST nodes, Net MDL Delta (BaselineLib - ConceptLib) = `470` AST nodes.

