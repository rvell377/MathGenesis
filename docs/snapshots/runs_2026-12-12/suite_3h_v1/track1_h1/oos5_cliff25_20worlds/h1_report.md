# MathGenesis H1 Controlled Comparison Report (`B0` vs `B1` vs `B2`)

- **Foundation**: `F1` | **Worlds (independent seeds)**: `[1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119]` | **Max Exhaustive Cases**: `25`

## Aggregate Summary Across Worlds

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 83.9% | 84.2% | 72.8% | 99.0% | 0 | 0.384 | 1.510 | 1.894 | 19871 | PASS |
| `B1` | 91.9% | 96.5% | 72.8% | 99.0% | 0 | 2.478 | 2.695 | 5.173 | 34876 | PASS |
| `B2` | 92.0% | 96.5% | 73.6% | 99.0% | 0 | 3.981 | 4.486 | 8.467 | 42892 | PASS |

## Per-World Paired Differences (`B2 - B1`, `B2 - B0`)

| Seed | All (B2-B1) | OOS (B2-B1) | Util sec (B2-B1) | Total sec (B2-B1) | B2 Methods |
|---:|---:|---:|---:|---:|---|
| 1100 | +0.0pt | +0.0pt | +1.762s | +4.008s | `{'b2_axiom_rewrite': 12, 'b1_concrete_rewrite': 29, 'b0_exhaustive': 35}` |
| 1101 | +0.0pt | +0.0pt | +2.121s | +6.480s | `{'b2_axiom_rewrite': 6, 'b0_exhaustive': 35, 'b1_concrete_rewrite': 32}` |
| 1102 | +0.0pt | +0.0pt | +0.441s | +1.139s | `{'b2_axiom_rewrite': 6, 'b1_concrete_rewrite': 37, 'b0_exhaustive': 33}` |
| 1103 | +0.0pt | +0.0pt | +3.236s | +7.405s | `{'b1_concrete_rewrite': 36, 'b0_exhaustive': 47, 'b2_axiom_rewrite': 3}` |
| 1104 | +0.0pt | +0.0pt | -0.074s | -0.062s | `{'b1_concrete_rewrite': 40, 'b0_exhaustive': 41}` |
| 1105 | +0.0pt | +0.0pt | +1.423s | -0.341s | `{'b2_axiom_rewrite': 16, 'b0_exhaustive': 39, 'b1_concrete_rewrite': 31, 'b2_transfer_symm': 1}` |
| 1106 | +0.0pt | +0.0pt | +6.204s | +8.878s | `{'b1_concrete_rewrite': 29, 'b2_axiom_rewrite': 15, 'b0_exhaustive': 41}` |
| 1107 | +0.0pt | +0.0pt | +2.275s | +4.859s | `{'b1_concrete_rewrite': 42, 'b0_exhaustive': 35, 'b2_axiom_rewrite': 7}` |
| 1108 | +2.5pt | +0.0pt | +1.440s | +3.375s | `{'b2_axiom_rewrite': 14, 'b1_concrete_rewrite': 35, 'b0_exhaustive': 28}` |
| 1109 | +0.0pt | +0.0pt | +1.201s | +2.869s | `{'b2_axiom_rewrite': 13, 'b1_concrete_rewrite': 30, 'b0_exhaustive': 33}` |
| 1110 | +0.0pt | +0.0pt | +0.439s | +1.236s | `{'b1_concrete_rewrite': 34, 'b0_exhaustive': 52, 'b2_axiom_rewrite': 5, 'b2_transfer_symm': 1}` |
| 1111 | +0.0pt | +0.0pt | -0.131s | -0.033s | `{'b1_concrete_rewrite': 40, 'b0_exhaustive': 40}` |
| 1112 | +0.0pt | +0.0pt | -0.250s | -0.689s | `{'b1_concrete_rewrite': 38, 'b0_exhaustive': 40, 'b2_axiom_rewrite': 3}` |
| 1113 | +0.0pt | +0.0pt | +1.710s | +3.948s | `{'b2_axiom_rewrite': 15, 'b0_exhaustive': 35, 'b1_concrete_rewrite': 33}` |
| 1114 | +0.0pt | +0.0pt | +1.042s | +1.833s | `{'b1_concrete_rewrite': 36, 'b0_exhaustive': 45, 'b2_axiom_rewrite': 3}` |
| 1115 | +0.0pt | +0.0pt | +4.080s | +4.953s | `{'b1_concrete_rewrite': 41, 'b0_exhaustive': 39, 'b2_axiom_rewrite': 5}` |
| 1116 | +0.0pt | +0.0pt | +1.903s | +3.599s | `{'b1_concrete_rewrite': 37, 'b0_exhaustive': 37, 'b2_axiom_rewrite': 7}` |
| 1117 | +0.0pt | +0.0pt | +1.004s | +1.783s | `{'b1_concrete_rewrite': 27, 'b0_exhaustive': 47, 'b2_axiom_rewrite': 1}` |
| 1118 | +0.0pt | +0.0pt | +3.759s | +5.127s | `{'b2_axiom_rewrite': 10, 'b1_concrete_rewrite': 30, 'b0_exhaustive': 39}` |
| 1119 | +0.0pt | +0.0pt | +2.246s | +5.518s | `{'b2_axiom_rewrite': 15, 'b1_concrete_rewrite': 34, 'b0_exhaustive': 34}` |