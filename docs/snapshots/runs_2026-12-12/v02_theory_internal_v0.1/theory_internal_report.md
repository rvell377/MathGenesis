# MathGenesis v0.2 Stage 2A+2B Report: Structure Bundling & Theory-Internal Reasoning

- **Foundation**: `F1` (ZERO pre-given data types, ZERO `Nat`, ZERO axioms)
- **Generated Inductive Types**: `5` | **Concrete Theorems**: `50`
- **Bundled Multi-Law Theories (`MG.Theory.*`)**: `4`
- **Abstract Internal Theorems (`MG.TThm.*`)**: `16`
- **1-Step Transferred Concrete Theorems (`MG.Xfer.*`)**: `73`
- **Independent Lean CLI Verification**: `PASS` (4.59s)

## Bundled Theories & Internal Reasoning Results

| Theory | Field Kinds | Bundled Laws | Distinct Types | Instances | Internal Thms | 1-Step Transfers |
|---|---|---|---:|---:|---:|---:|
| `MG.Theory.0001` | `['b2', 'c0']` | `assoc, rid` | 5 | 7 | 6 | 42 |
| `MG.Theory.0002` | `['rel2']` | `rel_refl, rel_trans` | 5 | 7 | 1 | 7 |
| `MG.Theory.0003` | `['b2', 'c0']` | `assoc, rid, comm, exists_inv` | 2 | 2 | 6 | 12 |
| `MG.Theory.0004` | `['b2']` | `assoc, comm` | 2 | 4 | 3 | 12 |

## Discovered Abstract Internal Theorems (`MG.TThm.*`)

| Theorem | Theory | Engine Tag | 1-Step Transfers | Axioms |
|---|---|---|---:|---|
| `MG.TThm.0001` | `MG.Theory.0001` | `eq_sat_d3_v1` | 7 | `[]` |
| `MG.TThm.0002` | `MG.Theory.0001` | `eq_sat_d3_v1` | 7 | `[]` |
| `MG.TThm.0003` | `MG.Theory.0001` | `eq_sat_d3_v2` | 7 | `[]` |
| `MG.TThm.0004` | `MG.Theory.0001` | `eq_sat_d3_v2` | 7 | `[]` |
| `MG.TThm.0005` | `MG.Theory.0001` | `eq_sat_d3_v2` | 7 | `[]` |
| `MG.TThm.0006` | `MG.Theory.0001` | `eq_sat_d3_v3` | 7 | `[]` |
| `MG.TThm.0007` | `MG.Theory.0002` | `preorder_equiv_refl` | 7 | `[]` |
| `MG.TThm.0008` | `MG.Theory.0003` | `group_product_inverse` | 2 | `[]` |
| `MG.TThm.0009` | `MG.Theory.0003` | `eq_sat_d3_v1` | 2 | `[]` |
| `MG.TThm.0010` | `MG.Theory.0003` | `eq_sat_d3_v1` | 2 | `[]` |
| `MG.TThm.0011` | `MG.Theory.0003` | `eq_sat_d3_v2` | 2 | `[]` |
| `MG.TThm.0012` | `MG.Theory.0003` | `eq_sat_d3_v2` | 2 | `[]` |
| `MG.TThm.0013` | `MG.Theory.0003` | `eq_sat_d3_v2` | 2 | `[]` |
| `MG.TThm.0014` | `MG.Theory.0004` | `eq_sat_d2_v2` | 4 | `[]` |
| `MG.TThm.0015` | `MG.Theory.0004` | `eq_sat_d3_v3` | 4 | `[]` |
| `MG.TThm.0016` | `MG.Theory.0004` | `eq_sat_d3_v4` | 4 | `[]` |