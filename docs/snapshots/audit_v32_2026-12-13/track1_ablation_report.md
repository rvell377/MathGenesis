# Audit v3.2 Track 1 Fine-Grained Ablation Report

- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates)
- **Exploration Schemas (6)**: `[[0, 1], [0, 2], [0, 1, 1], [0, 1, 2], [0, 2, 2], [0, 1, 1, 1]]`
- **Unseen Schemas (3)**: `[[0, 3], [0, 1, 1, 2], [0, 2, 2, 1]]`
- **Total Elapsed**: `108.505s` | **All Zero Axioms**: `True` | **All CLI Verified**: `True`

| Condition | Proposals | Proved Proposals | Auto Lemmas | Total Inf Thms | Ind Thms | Multi-Op | Existentials | Homomorphisms | Bundles | Abstract Thms | Known Xfers | Unseen Inst | Unseen Xfers | Ind Var Attempts | Lean Calls | Elapsed(s) | Axioms | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `R0_no_induction` | 250 | **0** | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 0 | 51 | 2.159 | NONE | PASS |
| `R1_induction_only` | 250 | **63** | 0 | 63 | 63 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 486 | 114 | 3.075 | NONE | PASS |
| `R1b_reuse_only` | 250 | **75** | 0 | 75 | 28 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 1153 | 126 | 5.837 | NONE | PASS |
| `R2a_auto_no_gen` | 250 | **85** | 23 | 108 | 29 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 1134 | 159 | 12.064 | NONE | PASS |
| `R2b_auto_plus_gen` | 250 | **179** | 41 | 220 | 47 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 829 | 271 | 10.252 | NONE | PASS |
| `R2c_full_abstraction` | 250 | **179** | 41 | 220 | 47 | 206 | 18 | 4 | 6 | 24 | 96 | 4 | **16** | 829 | 888 | 75.075 | NONE | PASS |

## Per-Schema Proved Proposals vs Auto Lemmas

| Schema | `R0_no_induction` | `R1_induction_only` | `R1b_reuse_only` | `R2a_auto_no_gen` | `R2b_auto_plus_gen` | `R2c_full_abstraction` |
|---|---:|---:|---:|---:|---:|---:|
| `[0, 1]` | 0/12 (+0L) | 1/12 (+0L) | 2/12 (+0L) | 12/12 (+10L) | 12/12 (+10L) | 12/12 (+10L) |
| `[0, 2]` | 0/37 (+0L) | 17/37 (+0L) | 23/37 (+0L) | 23/37 (+8L) | 23/37 (+8L) | 23/37 (+8L) |
| `[0, 1, 1]` | 0/57 (+0L) | 14/57 (+0L) | 17/57 (+0L) | 17/57 (+3L) | 45/57 (+8L) | 45/57 (+8L) |
| `[0, 1, 2]` | 0/47 (+0L) | 11/47 (+0L) | 12/47 (+0L) | 12/47 (+1L) | 27/47 (+4L) | 27/47 (+4L) |
| `[0, 2, 2]` | 0/46 (+0L) | 10/46 (+0L) | 10/46 (+0L) | 10/46 (+0L) | 25/46 (+3L) | 25/46 (+3L) |
| `[0, 1, 1, 1]` | 0/51 (+0L) | 10/51 (+0L) | 11/51 (+0L) | 11/51 (+1L) | 47/51 (+8L) | 47/51 (+8L) |
