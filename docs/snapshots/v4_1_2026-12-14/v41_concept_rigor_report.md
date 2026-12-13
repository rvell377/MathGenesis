# MathGenesis v4.1 Fix 1: Concept Invention Rigor & Honest MDL Report

- **Foundation**: `F1` (zero classical axioms, `any_axioms = False`)
- **Independent Lean 4.24.0 CLI Verification**: `cli_verified = True`
- **Falsification Check**: `false_tested = 94`, `false_accepted = 0`
- **Per-Equation Wall-Clock Budget**: `0.5s` (matched across all 4 strategies)
- **Elapsed Time**: `114.57s`
- **Standard 6 Schemas**: `[[0, 1], [0, 1, 1], [0, 1, 1, 1], [0, 2], [0, 1, 2], [0, 0, 1]]`
- **Fresh 6 Schemas** (`sha256('v41_heldout_schemas_2026')`): `[[0, 0, 2], [0, 0, 0, 2], [0, 2, 2, 2], [0, 0, 0, 1], [0, 0, 1, 1], [0, 1, 1, 2]]`
- **Total Binary Ops Evaluated (100% unbiased)**: `89`
- **Concepts Formalized (with Congruence)**: `47` (Full Bidirectional `RevEquiv`: `47`, Forward-Only: `0`)

## Unbiased All-Ops vs Triggered-Ops Solve Rates & Exact Dep-Closure MDL

| Slice | Ops | HeldOut | IndOnly | ConcreteLemmas | ConceptOnly | Concept+Fallback | Base DepMDL | C+FB DepMDL | Net MDL Delta (+=win) | +/0/- Ops |
|---|---|---|---|---|---|---|---|---|---|---|
| ALL 12 Schemas (All Ops) | 89 | 1258 | 349 (27.7%) | 680 (54.0%) | 102 (8.1%) | 722 (57.4%) | 84012 | 84842 | -830 | 0/86/3 |
| ALL 12 Schemas (Triggered Ops) | 47 | 727 | 258 (35.5%) | 398 (54.8%) | 102 (14.0%) | 440 (60.5%) | 50846 | 51676 | -830 | 0/44/3 |
| Standard 6 (All Ops) | 41 | 573 | 180 (31.4%) | 304 (53.0%) | 86 (15.0%) | 332 (57.9%) | 38820 | 39384 | -564 | 0/39/2 |
| Standard 6 (Triggered Ops) | 27 | 443 | 159 (35.9%) | 242 (54.6%) | 86 (19.4%) | 270 (61.0%) | 31566 | 32130 | -564 | 0/25/2 |
| Fresh 6 (All Ops) | 48 | 685 | 169 (24.7%) | 376 (54.9%) | 16 (2.3%) | 390 (56.9%) | 45192 | 45458 | -266 | 0/47/1 |
| Fresh 6 (Triggered Ops) | 20 | 284 | 99 (34.9%) | 156 (54.9%) | 16 (5.6%) | 170 (59.9%) | 19280 | 19546 | -266 | 0/19/1 |

## Matched Budget Efficiency (ALL 12 Schemas, All Ops)

| Strategy | Solved / Total | Total Wall Time (s) | Lean Kernel Calls |
|---|---|---|---|
| Structural Induction Only | 349 / 1258 | 0.548 | 349 |
| Concrete Lemmas + Induction | 680 / 1258 | 3.685 | 680 |
| Invented Concept Only (Induction-Free) | 102 / 1258 | 0.871 | 102 |
| Invented Concept + Fallback | 722 / 1258 | 6.770 | 722 |

## Reverse-Direction Observational Equivalence (`RevEquiv`) in Zero-Axiom F1

- **Total Concepts with Congruence**: `47`
- **Full Bidirectional (`Cong` + `RevEquiv`, zero axioms)**: `47` (Standard 6: `27/27`, Fresh 6: `20/20`)
- **Forward-Only (`Cong` without `RevEquiv`)**: `0`
- **Spotlight `(0, 1, 1)` `N_2` (`MG.Op.0006`)**: `has_rev_equiv = True`, laws = `['cong_left', 'factor_left', 'idem', 'img_right', 'rev_equiv']`, IndOnly = `4/20`, Lemmas = `20/20`, ConceptOnly = `17/20`, Base DepMDL = `2486`, C+FB DepMDL = `2486`, Net MDL Delta = `0`.

