# MathGenesis Contrasting Realities Report (`Reality-A` vs `Reality-B` vs `Reality-D`)

- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain names) | **Elapsed**: `169.71s`

## 1. Ceiling Ladder & Emergence Profile (`C0` / `C1` / `C2`, 8-state worlds)

| Reality | Cond | Lv1 Reach% | Lv2 ActionEq% | Lv3 ∞-Unreach% | Mean ActLaws | ActRewrites | Mean Invs | InvReuses | Mean MDL AST | Lean ms | CLI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Reality-A` | `C0` | 100.0% | 100.0% | 0.0% | 6.00 | 0.00 | 0.00 | 0.00 | 1014 | 2.61 | PASS |
| `Reality-A` | `C1` | 100.0% | 100.0% | 100.0% | 6.00 | 0.00 | 8.00 | 0.00 | 5222 | 11.41 | PASS |
| `Reality-A` | `C2` | 100.0% | 94.4% | 100.0% | 5.67 | 0.60 | 2.00 | 6.00 | 2864 | 6.00 | PASS |
| `Reality-B` | `C0` | 100.0% | 100.0% | 0.0% | 5.20 | 0.00 | 0.00 | 0.00 | 950 | 2.51 | PASS |
| `Reality-B` | `C1` | 100.0% | 100.0% | 100.0% | 5.20 | 0.00 | 8.00 | 0.00 | 5398 | 11.26 | PASS |
| `Reality-B` | `C2` | 100.0% | 98.9% | 100.0% | 5.13 | 0.60 | 3.27 | 4.73 | 3386 | 7.23 | PASS |
| `Reality-D` | `C0` | 100.0% | 100.0% | 0.0% | 0.33 | 0.00 | 0.00 | 0.00 | 280 | 0.93 | PASS |
| `Reality-D` | `C1` | 100.0% | 100.0% | 100.0% | 0.33 | 0.00 | 0.47 | 0.00 | 484 | 1.38 | PASS |
| `Reality-D` | `C2` | 100.0% | 100.0% | 100.0% | 0.33 | 0.00 | 0.07 | 0.40 | 369 | 1.08 | PASS |

## 2. Lv4 Zero-Shot Out-of-Size Generalization (`C3` Exogenous Neural: 8-state train -> 16-state eval)

| Reality | Random 16st Hit% | C3 Neural 16st Hit% | Paired W-L-T | CLI Sample |
|---|---:|---:|---|---|
| `Reality-A` | 56.7% | **100.0%** | 14W-0L-1T | PASS |
| `Reality-B` | 41.1% | **80.0%** | 15W-0L-0T | PASS |
| `Reality-D` | 2.2% | **5.6%** | 2W-0L-13T | PASS |

## 3. Sample Discovery Genealogy Timelines (`C2`, first world per reality)

### `Reality-A`
- Step 5 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0005', 'lhs_seq': [1, 2, 0], 'rhs_seq': [1]}`
- Step 6 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0006', 'lhs_seq': [0, 0, 0], 'rhs_seq': [2]}`
- Step 7 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0007', 'lhs_seq': [2, 0, 1], 'rhs_seq': [1]}`
- Step 8 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0008', 'lhs_seq': [0, 1, 0], 'rhs_seq': [1]}`
- Step 9 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0009', 'lhs_seq': [1, 2], 'rhs_seq': [0, 1]}`
- Step 10 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0010', 'lhs_seq': [1, 1, 0], 'rhs_seq': [0]}`
- Step 13 (`Lv3_unreach`): **invariant_invented** — `{'concept': 'MG.Inv.0001', 'task_id': 'MG.World.0001:L3_005'}`
- Step 14 (`Lv3_unreach`): **invariant_invented** — `{'concept': 'MG.Inv.0002', 'task_id': 'MG.World.0001:L3_006'}`
- Step 15 (`Lv3_unreach`): **invariant_reused** — `{'task_id': 'MG.World.0001:L3_007'}`
- Step 16 (`Lv3_unreach`): **invariant_reused** — `{'task_id': 'MG.World.0001:L3_008'}`

### `Reality-B`
- Step 5 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0005', 'lhs_seq': [2, 2, 0], 'rhs_seq': [0]}`
- Step 6 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0006', 'lhs_seq': [1, 2, 0], 'rhs_seq': [1, 0]}`
- Step 7 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0007', 'lhs_seq': [0, 1, 0], 'rhs_seq': [1, 0]}`
- Step 8 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0008', 'lhs_seq': [0, 2, 0], 'rhs_seq': [0]}`
- Step 9 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0009', 'lhs_seq': [2, 2, 1], 'rhs_seq': [0, 2, 1]}`
- Step 10 (`Lv2_action_eq`): **action_law_proved** — `{'concept': 'MG.RSol.0010', 'lhs_seq': [0, 2, 2], 'rhs_seq': [0, 0, 2]}`
- Step 13 (`Lv3_unreach`): **invariant_invented** — `{'concept': 'MG.Inv.0001', 'task_id': 'MG.World.0001:L3_005'}`
- Step 14 (`Lv3_unreach`): **invariant_invented** — `{'concept': 'MG.Inv.0002', 'task_id': 'MG.World.0001:L3_006'}`
- Step 15 (`Lv3_unreach`): **invariant_reused** — `{'task_id': 'MG.World.0001:L3_007'}`
- Step 16 (`Lv3_unreach`): **invariant_reused** — `{'task_id': 'MG.World.0001:L3_008'}`

### `Reality-D`
