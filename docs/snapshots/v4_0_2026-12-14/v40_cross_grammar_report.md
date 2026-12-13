# Phase 4 (v4.0-final) Cross-Grammar Diversity Study (H0-2)

- **Carriers**: `[(0, 1), (0, 1, 1), (0, 1, 2), (0, 2)]` (exact same 4 infinite inductive types across all grammars)
- **Foundation**: `F1` (zero `Nat`, zero axioms, zero pretrained weights)
- **Verification**: `any_axioms = False`, `cli_all_passed = True`
- **Total Wall Time**: `67.86s`

## Cross-Grammar Comparison

| Grammar | Target Ops (U/B) | Proposals | Proved Thms | Auto-Lemmas | 1-Op Bundles | Provably Entailed | Not Entailed | Varieties Entailed | CLI | Time (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| `structural_rec` | 25 (12/13) | 153 | 137 | 30 | 6 | 6/6 | 0 | Band:2, CommSemigroup:3, Group:2, Semigroup:2, Semilattice:4, UnaryIdempotent:2 | PASS | 20.75 |
| `non_recursive_case` | 32 (16/16) | 172 | 143 | 40 | 8 | 8/8 | 0 | Semilattice:7, UnaryIdempotent:1 | PASS | 33.89 |
| `nested_composed_rec` | 15 (6/9) | 165 | 106 | 40 | 4 | 4/4 | 0 | Band:1, CommSemigroup:1, Group:1, Semigroup:1, Semilattice:2, UnaryIdempotent:2 | PASS | 13.16 |

## Discovered Bundles by Grammar

### `structural_rec`
- **`MG.Theory.0001`** (arity=2, laws=10, matched_std=[], novel=10): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = f(x, x); ∀ x y, f(x, f(y, y)) = f(y, f(x, y)); ∀ x y, f(x, f(y, x)) = f(y, f(x, x)); ∀ x y, f(f(y, x), y) = f(x, y); ∀ x y, f(f(x, x), y) = f(x, y); ∀ x y, f(f(y, y), x) = f(y, x); ∀ x y, f(f(x, y), x) = f(y, x); ∀ x y z, f(x, f(y, z)) = f(y, f(x, z)); ∀ x y z, f(x, f(z, y)) = f(z, f(x, y)); ∀ x y z, f(y, f(z, x)) = f(z, f(y, x))⟩`
- **`MG.Theory.0002`** (arity=1, laws=3, matched_std=['unary_idempotence'], novel=2): status=`provably_entailed`, entailed_by=`['UnaryIdempotent']`
  - `⟨A, u : A→A | ∀ x, u(u(u(u(x)))) = u(x); ∀ x, u(u(u(x))) = u(x); ∀ x, u(u(x)) = u(x)⟩`
- **`MG.Theory.0003`** (arity=2, laws=2, matched_std=[], novel=2): status=`provably_entailed`, entailed_by=`['Semigroup', 'CommSemigroup', 'Band', 'Semilattice', 'Group']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = f(x, f(x, x)); ∀ x y, f(f(y, x), x) = f(y, f(x, x))⟩`
- **`MG.Theory.0004`** (arity=1, laws=2, matched_std=['unary_stabilize2'], novel=1): status=`provably_entailed`, entailed_by=`['UnaryIdempotent']`
  - `⟨A, u : A→A | ∀ x, u(u(u(u(x)))) = u(u(x)); ∀ x, u(u(u(x))) = u(u(x))⟩`
- **`MG.Theory.0005`** (arity=2, laws=3, matched_std=[], novel=3): status=`provably_entailed`, entailed_by=`['CommSemigroup', 'Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = f(x, f(x, x)); ∀ x y, f(x, f(y, x)) = f(y, f(x, x)); ∀ x y, f(f(y, x), x) = f(y, f(x, x))⟩`
- **`MG.Theory.0006`** (arity=2, laws=3, matched_std=[], novel=3): status=`provably_entailed`, entailed_by=`['Semigroup', 'CommSemigroup', 'Band', 'Semilattice', 'Group']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = f(x, f(x, x)); ∀ x y, f(f(y, y), x) = f(y, f(y, x)); ∀ x y, f(f(y, x), x) = f(y, f(x, x))⟩`

### `non_recursive_case`
- **`MG.Theory.0001`** (arity=2, laws=8, matched_std=['left_absorption_square'], novel=7): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(x, f(x, x)) = f(x, x); ∀ x, f(f(x, x), x) = x; ∀ x y, f(x, f(y, y)) = f(y, f(x, y)); ∀ x y, f(x, f(x, y)) = f(x, y); ∀ x y, f(y, f(y, x)) = f(y, x); ∀ x y z, f(x, f(y, z)) = f(y, f(x, z)); ∀ x y z, f(x, f(z, y)) = f(z, f(x, y)); ∀ x y z, f(y, f(z, x)) = f(z, f(y, x))⟩`
- **`MG.Theory.0002`** (arity=1, laws=3, matched_std=['unary_idempotence'], novel=2): status=`provably_entailed`, entailed_by=`['UnaryIdempotent']`
  - `⟨A, u : A→A | ∀ x, u(u(u(u(x)))) = u(x); ∀ x, u(u(u(x))) = u(x); ∀ x, u(u(x)) = u(x)⟩`
- **`MG.Theory.0003`** (arity=2, laws=12, matched_std=['left_absorption_square'], novel=11): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(x, f(x, x)) = f(x, x); ∀ x, f(f(x, x), x) = x; ∀ x y, f(x, f(y, y)) = f(y, f(x, y)); ∀ x y, f(x, f(y, x)) = f(y, f(x, y)); ∀ x y, f(y, f(x, x)) = f(y, f(x, y)); ∀ x y, f(f(x, x), y) = f(f(y, x), y); ∀ x y, f(x, f(x, y)) = f(x, y); ∀ x y, f(f(x, y), x) = f(f(y, y), x); ∀ x y, f(y, f(y, x)) = f(y, x); ∀ x y z, f(x, f(y, z)) = f(y, f(x, z)); ∀ x y z, f(x, f(z, y)) = f(z, f(x, y)); ∀ x y z, f(y, f(z, x)) = f(z, f(y, x))⟩`
- **`MG.Theory.0004`** (arity=2, laws=5, matched_std=[], novel=5): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = x; ∀ x y, f(x, f(y, y)) = f(y, f(x, y)); ∀ x y z, f(x, f(y, z)) = f(y, f(x, z)); ∀ x y z, f(x, f(z, y)) = f(z, f(x, y)); ∀ x y z, f(y, f(z, x)) = f(z, f(y, x))⟩`
- **`MG.Theory.0005`** (arity=2, laws=4, matched_std=['left_absorption_square'], novel=3): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(x, f(x, x)) = f(x, x); ∀ x, f(f(x, x), x) = x; ∀ x y, f(x, f(x, y)) = f(x, y); ∀ x y, f(y, f(y, x)) = f(y, x)⟩`
- **`MG.Theory.0006`** (arity=2, laws=6, matched_std=[], novel=6): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = x; ∀ x y, f(x, f(y, y)) = f(y, f(x, y)); ∀ x y, f(x, f(y, x)) = f(y, f(x, x)); ∀ x y z, f(x, f(y, z)) = f(y, f(x, z)); ∀ x y z, f(x, f(z, y)) = f(z, f(x, y)); ∀ x y z, f(y, f(z, x)) = f(z, f(y, x))⟩`
- **`MG.Theory.0007`** (arity=2, laws=5, matched_std=['left_absorption_square'], novel=4): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(x, f(x, x)) = f(x, x); ∀ x y, f(x, f(y, x)) = f(x, f(y, y)); ∀ x y, f(y, f(x, x)) = f(y, f(x, y)); ∀ x y, f(x, f(x, y)) = f(x, y); ∀ x y, f(y, f(y, x)) = f(y, x)⟩`
- **`MG.Theory.0008`** (arity=2, laws=3, matched_std=[], novel=3): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = f(x, x); ∀ x y, f(f(x, x), y) = f(x, y); ∀ x y, f(f(y, y), x) = f(y, x)⟩`

### `nested_composed_rec`
- **`MG.Theory.0001`** (arity=2, laws=10, matched_std=[], novel=10): status=`provably_entailed`, entailed_by=`['Semilattice']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = f(x, x); ∀ x y, f(x, f(y, y)) = f(y, f(x, y)); ∀ x y, f(x, f(y, x)) = f(y, f(x, x)); ∀ x y, f(f(y, x), y) = f(x, y); ∀ x y, f(f(x, x), y) = f(x, y); ∀ x y, f(f(y, y), x) = f(y, x); ∀ x y, f(f(x, y), x) = f(y, x); ∀ x y z, f(x, f(y, z)) = f(y, f(x, z)); ∀ x y z, f(x, f(z, y)) = f(z, f(x, y)); ∀ x y z, f(y, f(z, x)) = f(z, f(y, x))⟩`
- **`MG.Theory.0002`** (arity=1, laws=3, matched_std=['unary_idempotence'], novel=2): status=`provably_entailed`, entailed_by=`['UnaryIdempotent']`
  - `⟨A, u : A→A | ∀ x, u(u(u(u(x)))) = u(x); ∀ x, u(u(u(x))) = u(x); ∀ x, u(u(x)) = u(x)⟩`
- **`MG.Theory.0003`** (arity=2, laws=2, matched_std=[], novel=2): status=`provably_entailed`, entailed_by=`['Semigroup', 'CommSemigroup', 'Band', 'Semilattice', 'Group']`
  - `⟨A, f : A→A→A | ∀ x, f(f(x, x), x) = f(x, f(x, x)); ∀ x y, f(f(y, x), x) = f(y, f(x, x))⟩`
- **`MG.Theory.0004`** (arity=1, laws=2, matched_std=['unary_stabilize2'], novel=1): status=`provably_entailed`, entailed_by=`['UnaryIdempotent']`
  - `⟨A, u : A→A | ∀ x, u(u(u(u(x)))) = u(u(x)); ∀ x, u(u(u(x))) = u(u(x))⟩`
