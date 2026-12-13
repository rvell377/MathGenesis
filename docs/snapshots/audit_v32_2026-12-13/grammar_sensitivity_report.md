# Audit v3.2 Null Hypothesis 2: Grammar / Enumeration-Order Sensitivity Report

- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates)
- **Schemas (4)**: `[[0, 1], [0, 2], [0, 1, 1], [0, 1, 2]]` | **Bundling**: `include_multi_op=False` (1-op auditable bundles, `max_bundles=6`)
- **Total Elapsed**: `56.667s` | **All Zero Axioms**: `True` | **All CLI Verified**: `True`

| Order | Ops (U/B) | Proposals | Proved Proposals | Auto Lemmas | Bundles | Abstract Thms | Provably Entailed | Not Entailed (Ref) | Undetermined | Eval Err | Varieties Entailed | Elapsed(s) | Axioms | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| `default_order` | 25 (12/13) | 153 | **107** | 30 | 6 | 23 | 6 | **0** | 0 | 0 | `CommSemigroup, Semigroup, Semilattice, UnaryIdempotent` | 17.474 | NONE | PASS |
| `reversed_order` | 25 (12/13) | 96 | **63** | 22 | 4 | 16 | 4 | **0** | 0 | 0 | `CommSemigroup, Semigroup, Semilattice` | 12.242 | NONE | PASS |
| `shuffled_seed1` | 25 (12/13) | 121 | **86** | 28 | 6 | 23 | 6 | **0** | 0 | 0 | `CommSemigroup, Semigroup, Semilattice, UnaryIdempotent` | 13.96 | NONE | PASS |
| `shuffled_seed2` | 25 (12/13) | 149 | **103** | 31 | 6 | 23 | 6 | **0** | 0 | 0 | `CommSemigroup, Semigroup, Semilattice, UnaryIdempotent` | 12.874 | NONE | PASS |

## Per-Order Bundled Theory Entailment Details

### `default_order`

| Theory | Arity | Laws | Novel Laws | Status | Provably Entailed By | Matched Standard Laws |
|---|---:|---:|---:|---|---|---|
| `MG.Theory.0001` | 2 | 10 | 10 | `provably_entailed` | `['Semilattice']` | `[]` |
| `MG.Theory.0002` | 1 | 3 | 2 | `provably_entailed` | `['UnaryIdempotent']` | `['unary_idempotence']` |
| `MG.Theory.0003` | 2 | 2 | 2 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0004` | 1 | 2 | 1 | `provably_entailed` | `['UnaryIdempotent']` | `['unary_stabilize2']` |
| `MG.Theory.0005` | 2 | 3 | 3 | `provably_entailed` | `['CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0006` | 2 | 3 | 3 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |

### `reversed_order`

| Theory | Arity | Laws | Novel Laws | Status | Provably Entailed By | Matched Standard Laws |
|---|---:|---:|---:|---|---|---|
| `MG.Theory.0001` | 2 | 2 | 2 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0002` | 2 | 3 | 2 | `provably_entailed` | `['Semilattice']` | `['right_absorption_square']` |
| `MG.Theory.0003` | 2 | 3 | 3 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0004` | 2 | 3 | 3 | `provably_entailed` | `['CommSemigroup', 'Semilattice']` | `[]` |

### `shuffled_seed1`

| Theory | Arity | Laws | Novel Laws | Status | Provably Entailed By | Matched Standard Laws |
|---|---:|---:|---:|---|---|---|
| `MG.Theory.0001` | 2 | 12 | 12 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0002` | 1 | 3 | 2 | `provably_entailed` | `['UnaryIdempotent']` | `['unary_idempotence']` |
| `MG.Theory.0003` | 2 | 5 | 5 | `provably_entailed` | `['Semilattice']` | `[]` |
| `MG.Theory.0004` | 1 | 2 | 1 | `provably_entailed` | `['UnaryIdempotent']` | `['unary_stabilize2']` |
| `MG.Theory.0005` | 2 | 3 | 3 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0006` | 2 | 2 | 2 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |

### `shuffled_seed2`

| Theory | Arity | Laws | Novel Laws | Status | Provably Entailed By | Matched Standard Laws |
|---|---:|---:|---:|---|---|---|
| `MG.Theory.0001` | 2 | 12 | 12 | `provably_entailed` | `['Semigroup', 'CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0002` | 1 | 3 | 2 | `provably_entailed` | `['UnaryIdempotent']` | `['unary_idempotence']` |
| `MG.Theory.0003` | 2 | 8 | 8 | `provably_entailed` | `['CommSemigroup', 'Semilattice']` | `[]` |
| `MG.Theory.0004` | 1 | 2 | 1 | `provably_entailed` | `['UnaryIdempotent']` | `['unary_stabilize2']` |
| `MG.Theory.0005` | 2 | 5 | 5 | `provably_entailed` | `['Semilattice']` | `[]` |
| `MG.Theory.0006` | 2 | 3 | 3 | `provably_entailed` | `['CommSemigroup', 'Semilattice']` | `[]` |
