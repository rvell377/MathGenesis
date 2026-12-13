# Phase 3 (v4.0-beta): General `Prop` Relations, Higher-Order `IsHom`, and `['b2','b2']` Distributivity

- **Foundation**: `F1` | **Elapsed**: `13.031s` | **Total Decls**: `435` | **Axioms**: `False` | **False Accepted**: `0` | **Independent Lean 4.24.0 CLI**: `PASS`

## Pillar 1: General Typed `Prop` Relation Grammar (`R : A -> A -> Prop`)
- **Total Relations Synthesized**: `26` (`R_ex`: 7, `R_exL`: 7, `R_cong`: 7, `R_ker`: 5)
- **Lean-Verified Strict Preorders (refl + trans, non-symm)**: `5`
- **Lean-Verified Equivalences (refl + symm + trans)**: `12`

| Relation | Kind | Schema | Op | Refl | Symm | Trans | Compat | Classification |
|---|---|---|---|---|---|---|---|---|
| `MG.PropRel.0001` | `R_ker` | `MG.Type.0001` | `MG.Op.0001` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0002` | `R_ex` | `MG.Type.0001` | `MG.Op.0002` | YES | - | YES | - | **preorder** |
| `MG.PropRel.0003` | `R_exL` | `MG.Type.0001` | `MG.Op.0002` | YES | - | YES | - | **preorder** |
| `MG.PropRel.0004` | `R_cong` | `MG.Type.0001` | `MG.Op.0002` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0005` | `R_ker` | `MG.Type.0002` | `MG.Op.0020` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0006` | `R_ker` | `MG.Type.0002` | `MG.Op.0021` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0007` | `R_ex` | `MG.Type.0002` | `MG.Op.0022` | - | - | - | - | **other** |
| `MG.PropRel.0008` | `R_exL` | `MG.Type.0002` | `MG.Op.0022` | YES | - | - | - | **reflexive** |
| `MG.PropRel.0009` | `R_cong` | `MG.Type.0002` | `MG.Op.0022` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0010` | `R_ex` | `MG.Type.0002` | `MG.Op.0023` | - | - | YES | - | **transitive** |
| `MG.PropRel.0011` | `R_exL` | `MG.Type.0002` | `MG.Op.0023` | YES | - | YES | - | **preorder** |
| `MG.PropRel.0012` | `R_cong` | `MG.Type.0002` | `MG.Op.0023` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0013` | `R_ex` | `MG.Type.0002` | `MG.Op.0024` | - | - | YES | - | **transitive** |
| `MG.PropRel.0014` | `R_exL` | `MG.Type.0002` | `MG.Op.0024` | YES | - | YES | - | **preorder** |
| `MG.PropRel.0015` | `R_cong` | `MG.Type.0002` | `MG.Op.0024` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0016` | `R_ker` | `MG.Type.0003` | `MG.Op.0040` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0017` | `R_ker` | `MG.Type.0003` | `MG.Op.0041` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0018` | `R_ex` | `MG.Type.0003` | `MG.Op.0042` | - | - | - | - | **other** |
| `MG.PropRel.0019` | `R_exL` | `MG.Type.0003` | `MG.Op.0042` | YES | - | - | - | **reflexive** |
| `MG.PropRel.0020` | `R_cong` | `MG.Type.0003` | `MG.Op.0042` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0021` | `R_ex` | `MG.Type.0003` | `MG.Op.0043` | - | - | - | - | **other** |
| `MG.PropRel.0022` | `R_exL` | `MG.Type.0003` | `MG.Op.0043` | YES | - | - | - | **reflexive** |
| `MG.PropRel.0023` | `R_cong` | `MG.Type.0003` | `MG.Op.0043` | YES | YES | YES | YES | **equivalence** |
| `MG.PropRel.0024` | `R_ex` | `MG.Type.0003` | `MG.Op.0044` | - | - | YES | - | **transitive** |
| `MG.PropRel.0025` | `R_exL` | `MG.Type.0003` | `MG.Op.0044` | YES | - | YES | - | **preorder** |
| `MG.PropRel.0026` | `R_cong` | `MG.Type.0003` | `MG.Op.0044` | YES | YES | YES | YES | **equivalence** |

## Pillar 2: Higher-Order Predicate `MG.Pred.IsHom` & Polymorphic `MG.Pred.IsHom_comp`
- **`MG.Pred.IsHom` & `MG.Pred.IsHom_comp`**: Proved ONCE in zero-axiom `F1` (`used_axioms == []`).
- **Canonically Deduplicated Homomorphisms (template-free)**: `17` (`T3->T2`: 14, `T2->T1`: 2, `T3->T1`: 1)
- **1-Step Polymorphic `IsHom_comp` Instantiations**: `9`

## Pillar 3: 2-Binary-Op (`['b2', 'b2']`) Composite Theories & Distributivity
- **Total `['b2', 'b2']` Interaction Laws Proved in F1**: `14` ({'general_2var': 11, 'left_distrib': 1, 'mixed_assoc': 1, 'right_distrib': 1})
- **Total `TheoryBundler` Bundles**: `16` | **`['b2', 'b2']` Bundles**: `6`

- `MG.Theory.0002` (`['b2', 'b2']`): `20` laws across `2` types (`['MG.Type.0002', 'MG.Type.0003']`), `3` instances.
- `MG.Theory.0006` (`['b2', 'b2']`): `20` laws across `2` types (`['MG.Type.0002', 'MG.Type.0003']`), `3` instances.
- `MG.Theory.0009` (`['b2', 'b2']`): `12` laws across `2` types (`['MG.Type.0002', 'MG.Type.0003']`), `2` instances.
- `MG.Theory.0012` (`['b2', 'b2']`): `12` laws across `2` types (`['MG.Type.0002', 'MG.Type.0003']`), `2` instances.
- `MG.Theory.0014` (`['b2', 'b2']`): `2` laws across `3` types (`['MG.Type.0001', 'MG.Type.0002', 'MG.Type.0003']`), `5` instances.
- `MG.Theory.0016` (`['b2', 'b2']`): `2` laws across `3` types (`['MG.Type.0001', 'MG.Type.0002', 'MG.Type.0003']`), `5` instances.