# Phase 1c (v3.3 S2): Track 5 Bidirectional Entailment, Variable-Preservation & ETP Audit

- **Elapsed**: `4.60s` (offline read-only SQLite audit, zero search feedback)
- **Binary-Language `Group` Clarification**: `Group` is annotated as `finite_group_subclass_of_semigroup` (In a 1-binary-op signature without inv/e, group equational identities coincide with semigroup identities; Group is tracked as a finite-model subclass of Semigroup rather than a distinct equational variety.). Both 6-variety (equational, excluding `Group`) and 7-variety counts are reported.

## 1. 4-State Bidirectional Entailment Breakdown (6-Variety Equational vs 7-Variety)

| Cohort | Tested 1-op | 6-Var Equiv | 6-Var Entailed-Only | 6-Var Entailed(Rev-Undet) | 6-Var Stronger-Only | 6-Var Incomparable | 7-Var Breakdown |
|---|---:|---:|---:|---:|---:|---:|---|
| Reality-C R2 (Full Abstraction) | 6 | 1 | 5 | 0 | 0 | 0 | `provably_equivalent=1, entailed_by_ref_only=5` |
| Reality-C All Arms (Track 1) | 36 | 6 | 30 | 0 | 0 | 0 | `provably_equivalent=6, entailed_by_ref_only=30` |
| Grammar-Sensitivity (4 Orders) | 22 | 5 | 17 | 0 | 0 | 0 | `provably_equivalent=5, entailed_by_ref_only=17` |
| Stage 1 Cliff-16 (80 Worlds) | 160 | 43 | 71 | 0 | 0 | 46 | `provably_equivalent=43, entailed_by_ref_only=71, incomparable=46` |
| Stage 1 All (200 Worlds) | 412 | 107 | 191 | 0 | 0 | 114 | `provably_equivalent=107, entailed_by_ref_only=191, incomparable=114` |

## 2. Semantic Deduplication & World-Clustered Bootstrap 95% CIs (6-Variety)

| Cohort | Raw 1-op | Unique Semantic | Dedup Incomp. | Dedup 95% CP CI | Worlds | Cluster Boot Incomp. (95% CI) | Cluster Boot Entailed-Only (95% CI) |
|---|---:|---:|---:|---|---:|---|---|
| Reality-C R2 (Full Abstraction) | 6 | 6 | 0 (0.0%) | `[0.0000, 0.4593]` | 1 | `0.0000` `[0.0000, 0.0000]` | `0.8333` `[0.8333, 0.8333]` |
| Reality-C All Arms (Track 1) | 36 | 6 | 0 (0.0%) | `[0.0000, 0.4593]` | 6 | `0.0000` `[0.0000, 0.0000]` | `0.8333` `[0.8333, 0.8333]` |
| Grammar-Sensitivity (4 Orders) | 22 | 10 | 0 (0.0%) | `[0.0000, 0.3085]` | 4 | `0.0000` `[0.0000, 0.0000]` | `0.7727` `[0.6667, 0.9000]` |
| Stage 1 Cliff-16 (80 Worlds) | 160 | 39 | 19 (48.7%) | `[0.3242, 0.6522]` | 71 | `0.2875` `[0.2216, 0.3576]` | `0.4437` `[0.3750, 0.5090]` |
| Stage 1 All (200 Worlds) | 412 | 53 | 30 (56.6%) | `[0.4228, 0.7016]` | 184 | `0.2767` `[0.2374, 0.3144]` | `0.4636` `[0.4231, 0.5048]` |

## 3. Variable-Preservation Bias Diagnostics (1-Op Binary Equations)

| Cohort | Binary Theories | Binary Laws | Law Var-Set Preserved | Law Var-Multiset Preserved | Law Var-Order Preserved | Theory All-Var-Set |
|---|---:|---:|---:|---:|---:|---:|
| Reality-C R2 (Full Abstraction) | 5 | 28 | 28 (100.0%) | 18 (64.3%) | 6 (21.4%) | 5 (100.0%) |
| Reality-C All Arms (Track 1) | 30 | 168 | 168 (100.0%) | 108 (64.3%) | 36 (21.4%) | 30 (100.0%) |
| Grammar-Sensitivity (4 Orders) | 16 | 79 | 79 (100.0%) | 61 (77.2%) | 47 (59.5%) | 16 (100.0%) |
| Stage 1 Cliff-16 (80 Worlds) | 117 | 319 | 243 (76.2%) | 56 (17.5%) | 25 (7.8%) | 71 (60.7%) |
| Stage 1 All (200 Worlds) | 305 | 833 | 642 (77.1%) | 132 (15.8%) | 55 (6.6%) | 191 (62.6%) |

## 4. Offline Equational Theories Project (ETP) Catalog Alignment

| Cohort | Binary Theories w/ ETP Match | Matched Binary Laws | Top ETP / Named Magma Law Matches |
|---|---:|---:|---|
| Reality-C R2 (Full Abstraction) | 5/5 | 15/28 | `Named:left_commutativity:6, Named:left_square_absorption:4, Named:right_alternative:3, Eq37:2` |
| Reality-C All Arms (Track 1) | 30/30 | 90/168 | `Named:left_commutativity:36, Named:left_square_absorption:24, Named:right_alternative:18, Eq37:12` |
| Grammar-Sensitivity (4 Orders) | 16/16 | 53/79 | `Named:right_alternative:14, Eq4512:10, Named:left_alternative:7, Named:left_square_absorption:6, Named:left_commutativity:6, Eq37:4, Named:flexible:4, Named:right_absorption_square:2` |
| Stage 1 Cliff-16 (80 Worlds) | 84/117 | 127/319 | `Named:square_absorb_left:32, Named:left_absorption_square:21, Eq40:19, Eq1485:18, Eq43:17, Eq3:11, Eq37:7, Named:left_absorption_x:2` |
| Stage 1 All (200 Worlds) | 234/305 | 356/833 | `Named:square_absorb_left:84, Named:left_absorption_square:60, Eq40:54, Eq43:41, Eq37:40, Eq1485:37, Eq3:31, Named:left_absorption_x:7` |
