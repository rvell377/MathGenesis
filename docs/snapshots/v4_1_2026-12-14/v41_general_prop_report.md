# MathGenesis v4.1 — Template-Free General `Prop` Relation Grammar & Explicit `NotSymm` Refutations

- **Schemas**: `[[0, 1], [0, 1, 1], [0, 1, 1, 1], [0, 2], [0, 1, 2], [0, 0, 1]]` (6 infinite inductive types)
- **Total candidate `Prop` formulas enumerated**: `1629`
- **Trivial discarded (True / False / Eq)**: `479`
- **Observational duplicates discarded**: `820`
- **Non-trivial observationally distinct survivors**: `330`
- **Relations Lean-defined & analyzed**: `211` (`23` classic patterns emerged organically + `188` novel non-template relations)
- **Independent Lean 4.24.0 CLI verification**: `PASS` (`used_axioms = []`, `false_accepted = 0`, `697` declarations)
- **Elapsed**: `39.05s`

## Classification Breakdown (Strict §8 Taxonomy)

| Classification | Count |
|---|---|
| `equivalence` | 6 |
| `partial_order` | 2 |
| `non_symmetric_preorder` | 7 |
| `preorder_symm_undetermined` | 0 |
| `symmetric_non_transitive` | 6 |
| `reflexive` | 51 |
| `transitive` | 12 |
| `other` | 127 |

## Proved Property Theorems & Explicit `NotSymm` Refutations

- Reflexivity (`∀ x, R x x`): **70**
- Symmetry (`∀ x y, R x y → R y x`): **12**
- Transitivity (`∀ x y z, R x y → R y z → R x z`): **27**
- Antisymmetry (`∀ x y, R x y → R y x → x = y`): **2**
- Explicit Lean `F1` Non-Symmetry Refutations (`∃ a b, R a b ∧ ¬ R b a`): **177**

## Per-Schema Highlights

### Schema `[0, 1]` (`MG.Type.0001`) — 177 enumerated → 31 non-trivial survivors
- Classifications: `{'other': 21, 'symmetric_non_transitive': 3, 'transitive': 2, 'partial_order': 2, 'reflexive': 3}`
  - `[symmetric_non_transitive]` (novel_equational) `fun x y => c0 = (MG.Op.0011 x y)`
  - `[transitive]` (novel_equational) `fun x y => x = (MG.Op.0011 x y)`, `NotSymm`: `MG.Rel.NotSymm_0004` witness `['(c1 c0)', 'c0']`
  - `[transitive]` (novel_equational) `fun x y => y = (MG.Op.0011 x y)`, `NotSymm`: `MG.Rel.NotSymm_0008` witness `['c0', '(c1 c0)']`
  - `[partial_order]` (novel_dual_factor) `fun x y => Exists MG.Type.0001 (fun z => x = (MG.Op.0011 y z))`, `NotSymm`: `MG.Rel.NotSymm_0009` witness `['(c1 c0)', 'c0']`
  - `[partial_order]` (classic_right_factor_emerged) `fun x y => Exists MG.Type.0001 (fun z => y = (MG.Op.0011 x z))`, `NotSymm`: `MG.Rel.NotSymm_0010` witness `['c0', '(c1 c0)']`
  - `[symmetric_non_transitive]` (novel_existential) `fun x y => Exists MG.Type.0001 (fun z => (MG.Op.0011 x y) = (MG.Op.0011 z z))`
  - `[symmetric_non_transitive]` (novel_boolean_compound) `fun x y => Not (c0 = (MG.Op.0011 x y))`

### Schema `[0, 1, 1]` (`MG.Type.0002`) — 276 enumerated → 53 non-trivial survivors
- Classifications: `{'other': 18, 'equivalence': 1, 'transitive': 3, 'reflexive': 11, 'non_symmetric_preorder': 2, 'symmetric_non_transitive': 1}`
  - `[equivalence]` (classic_unary_kernel_emerged) `fun x y => (MG.Op.0020 x) = (MG.Op.0020 y)`
  - `[transitive]` (novel_equational) `fun x y => x = (MG.Op.0023 x y)`, `NotSymm`: `MG.Rel.NotSymm_0033` witness `['(c2 c0)', 'c0']`
  - `[transitive]` (novel_dual_factor) `fun x y => Exists MG.Type.0002 (fun z => x = (MG.Op.0023 y z))`, `NotSymm`: `MG.Rel.NotSymm_0040` witness `['(c2 c0)', 'c0']`
  - `[non_symmetric_preorder]` (novel_dual_factor) `fun x y => Exists MG.Type.0002 (fun z => x = (MG.Op.0023 z y))`, `NotSymm`: `MG.Rel.NotSymm_0041` witness `['(c2 c0)', 'c0']`
  - `[transitive]` (classic_right_factor_emerged) `fun x y => Exists MG.Type.0002 (fun z => y = (MG.Op.0023 x z))`, `NotSymm`: `MG.Rel.NotSymm_0044` witness `['c0', '(c2 c0)']`
  - `[non_symmetric_preorder]` (classic_left_factor_emerged) `fun x y => Exists MG.Type.0002 (fun z => y = (MG.Op.0023 z x))`, `NotSymm`: `MG.Rel.NotSymm_0045` witness `['c0', '(c2 c0)']`
  - `[symmetric_non_transitive]` (novel_equational) `fun x y => (MG.Op.0023 x y) = (MG.Op.0023 y x)`

### Schema `[0, 1, 1, 1]` (`MG.Type.0003`) — 276 enumerated → 44 non-trivial survivors
- Classifications: `{'other': 23, 'equivalence': 1, 'reflexive': 12}`
  - `[equivalence]` (classic_unary_kernel_emerged) `fun x y => (MG.Op.0030 x) = (MG.Op.0030 y)`

### Schema `[0, 2]` (`MG.Type.0004`) — 276 enumerated → 55 non-trivial survivors
- Classifications: `{'other': 15, 'equivalence': 1, 'transitive': 4, 'non_symmetric_preorder': 4, 'symmetric_non_transitive': 2, 'reflexive': 10}`
  - `[equivalence]` (classic_unary_kernel_emerged) `fun x y => (MG.Op.0040 x) = (MG.Op.0040 y)`
  - `[transitive]` (novel_equational) `fun x y => x = (MG.Op.0042 x y)`, `NotSymm`: `MG.Rel.NotSymm_0093` witness `['(c1 c0 c0)', 'c0']`
  - `[transitive]` (novel_equational) `fun x y => y = (MG.Op.0042 x y)`, `NotSymm`: `MG.Rel.NotSymm_0097` witness `['c0', '(c1 c0 c0)']`
  - `[transitive]` (novel_dual_factor) `fun x y => Exists MG.Type.0004 (fun z => x = (MG.Op.0042 y z))`, `NotSymm`: `MG.Rel.NotSymm_0099` witness `['(c1 c0 c0)', 'c0']`
  - `[non_symmetric_preorder]` (novel_dual_factor) `fun x y => Exists MG.Type.0004 (fun z => x = (MG.Op.0042 z y))`, `NotSymm`: `MG.Rel.NotSymm_0100` witness `['(c1 c0 c0)', 'c0']`
  - `[non_symmetric_preorder]` (novel_dual_factor) `fun x y => Exists MG.Type.0004 (fun z => x = (MG.Op.0043 y z))`, `NotSymm`: `MG.Rel.NotSymm_0101` witness `['(c1 c0 c0)', 'c0']`
  - `[transitive]` (classic_right_factor_emerged) `fun x y => Exists MG.Type.0004 (fun z => y = (MG.Op.0042 x z))`, `NotSymm`: `MG.Rel.NotSymm_0102` witness `['c0', '(c1 c0 c0)']`
  - `[non_symmetric_preorder]` (classic_left_factor_emerged) `fun x y => Exists MG.Type.0004 (fun z => y = (MG.Op.0042 z x))`, `NotSymm`: `MG.Rel.NotSymm_0103` witness `['c0', '(c1 c0 c0)']`
  - `[non_symmetric_preorder]` (classic_right_factor_emerged) `fun x y => Exists MG.Type.0004 (fun z => y = (MG.Op.0043 x z))`, `NotSymm`: `MG.Rel.NotSymm_0104` witness `['c0', '(c1 c0 c0)']`
  - `[symmetric_non_transitive]` (novel_equational) `fun x y => (MG.Op.0042 x y) = (MG.Op.0042 y x)`

### Schema `[0, 1, 2]` (`MG.Type.0005`) — 276 enumerated → 48 non-trivial survivors
- Classifications: `{'other': 21, 'equivalence': 1, 'reflexive': 14}`
  - `[equivalence]` (classic_unary_kernel_emerged) `fun x y => (MG.Op.0050 x) = (MG.Op.0050 y)`

### Schema `[0, 0, 1]` (`MG.Type.0006`) — 348 enumerated → 99 non-trivial survivors
- Classifications: `{'other': 29, 'equivalence': 2, 'transitive': 3, 'non_symmetric_preorder': 1, 'reflexive': 1}`
  - `[equivalence]` (classic_unary_kernel_emerged) `fun x y => (MG.Op.0060 x) = (MG.Op.0060 y)`
  - `[equivalence]` (classic_unary_kernel_emerged) `fun x y => (MG.Op.0061 x) = (MG.Op.0061 y)`
  - `[transitive]` (novel_equational) `fun x y => y = (MG.Op.0062 x y)`, `NotSymm`: `MG.Rel.NotSymm_0167` witness `['c0', '(c2 c0)']`
  - `[transitive]` (novel_dual_factor) `fun x y => Exists MG.Type.0006 (fun z => x = (MG.Op.0062 y z))`, `NotSymm`: `MG.Rel.NotSymm_0174` witness `['(c2 c0)', 'c0']`
  - `[non_symmetric_preorder]` (novel_dual_factor) `fun x y => Exists MG.Type.0006 (fun z => x = (MG.Op.0062 z y))`, `NotSymm`: `MG.Rel.NotSymm_0175` witness `['(c2 c0)', 'c0']`
  - `[transitive]` (classic_right_factor_emerged) `fun x y => Exists MG.Type.0006 (fun z => y = (MG.Op.0062 x z))`, `NotSymm`: `MG.Rel.NotSymm_0177` witness `['c0', '(c2 c0)']`
