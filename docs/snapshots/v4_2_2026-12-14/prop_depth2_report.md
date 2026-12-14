# MathGenesis v4.2 — Depth-1 vs Depth-2 General `Prop` Grammar Ablation

- **Mode**: `full` (12 schemas: `[[0, 1], [0, 1, 1], [0, 1, 1, 1], [0, 0, 1], [0, 2], [0, 1, 2], [0, 0, 1, 1], [0, 0, 2], [0, 0, 0, 1], [0, 1, 1, 2], [0, 2, 2], [0, 0, 1, 2]]`)
- **Independent Lean 4.24.0 CLI Verification**: Depth-1 `PASS` | Depth-2 `PASS` (`used_axioms = []`, `false_accepted = 0`)
- **Total Wall-Clock**: `274.19s` (Depth-1 `141.58s`, Depth-2 `132.57s`)

## Depth-1 vs Depth-2 Comparison

| Metric | Depth-1 | Depth-2 | Delta |
|---|---:|---:|---:|
| Candidates enumerated | 3837 | 4259 | +422 |
| Observationally distinct survivors | 717 | 796 | +79 |
| Lean-defined relations | 427 | 432 | +5 |
| New depth-2-only survivors | 0 | 79 | +79 |
| New depth-2-only Lean-defined | 0 | 79 | +79 |
| Partial orders (`antisymm`) | 8 | 8 | +0 |
| Non-symmetric preorders (`NotSymm`) | 11 | 10 | -1 |
| Equivalences | 15 | 15 | +0 |
| Wall-clock (s) | 141.58 | 132.57 | -9.01 |

## Sample Depth-2-Only Discoveries

- `[0, 1]` `MG.PropRel.0028` (`exists_and`, **other**): `fun x y => Exists MG.Type.0001 (fun w => And (x = (MG.Op.0010 w)) (y = (MG.Op.0010 w)))`
- `[0, 1]` `MG.PropRel.0029` (`exists_and`, **other**): `fun x y => Exists MG.Type.0001 (fun w => And (x = (MG.Op.0010 w)) (w = (MG.Op.0011 w y)))`
- `[0, 1]` `MG.PropRel.0030` (`exists_and`, **other**): `fun x y => Exists MG.Type.0001 (fun w => And (x = (MG.Op.0011 x w)) (y = (MG.Op.0010 w)))`
- `[0, 1]` `MG.PropRel.0031` (`exists_and`, **other**): `fun x y => Exists MG.Type.0001 (fun w => And (x = (MG.Op.0010 (MG.Op.0010 w))) (y = (MG.Op.0010 (MG.Op.0010 w))))`
- `[0, 1]` `MG.PropRel.0032` (`exists_and`, **other**): `fun x y => Exists MG.Type.0001 (fun w => And (x = (MG.Op.0011 w w)) (y = (MG.Op.0011 w w)))`
- `[0, 1]` `MG.PropRel.0033` (`forall_imp`, **preorder_symm_undetermined**): `fun x y => forall w : MG.Type.0001, (x = (MG.Op.0010 w)) -> (y = (MG.Op.0010 w))`
- `[0, 1]` `MG.PropRel.0034` (`forall_imp`, **preorder_symm_undetermined**): `fun x y => forall w : MG.Type.0001, (w = (MG.Op.0010 x)) -> (w = (MG.Op.0010 y))`
- `[0, 1]` `MG.PropRel.0035` (`forall_imp`, **preorder_symm_undetermined**): `fun x y => forall w : MG.Type.0001, (x = (MG.Op.0010 (MG.Op.0010 w))) -> (y = (MG.Op.0010 (MG.Op.0010 w)))`
- `[0, 1]` `MG.PropRel.0036` (`forall_imp`, **preorder_symm_undetermined**): `fun x y => forall w : MG.Type.0001, (x = (MG.Op.0011 w w)) -> (y = (MG.Op.0011 w w))`
- `[0, 1, 1]` `MG.PropRel.0068` (`exists_and`, **other**): `fun x y => Exists MG.Type.0002 (fun w => And (x = (MG.Op.0020 w)) (y = (MG.Op.0021 w)))`
- `[0, 1, 1]` `MG.PropRel.0069` (`exists_and`, **other**): `fun x y => Exists MG.Type.0002 (fun w => And (x = (MG.Op.0021 w)) (y = (MG.Op.0020 w)))`
- `[0, 1, 1]` `MG.PropRel.0070` (`forall_imp`, **preorder_symm_undetermined**): `fun x y => forall w : MG.Type.0002, (x = (MG.Op.0020 w)) -> (y = (MG.Op.0020 w))`
