# v3.3 Experiment S1: Equal-Budget Fixed-Target Transfer (H0-1 & H0-6)

- **Fixed unseen transfer targets**: `16` (across 3 unseen schemas `[(0, 3), (0, 1, 1, 2), (0, 2, 2, 1)]`)
- **Unified target sizes**: LHS `_term_size` 13-13 (mean 13.00), RHS `_term_size` 15-21 (mean 18.62), Prop AST nodes 35-41 (mean 38.62)
- **Independent Lean CLI Verification**: `cli_verified=True`, `total_decls=900`, `any_axioms=False`, `false_accepted=0`

## Conditions A-E on Identical Fixed Targets

| Condition | Solved | Solve Rate | Wall Time (s) | Lean Calls | Mean Proof AST Nodes |
|---|---:|---:|---:|---:|---:|
| `A_induction_only` | 1/16 | 6.2% | 0.024 | 1 | 217.0 |
| `B_induction_plus_lemmas` | 13/16 | 81.2% | 0.8383 | 13 | 155.62 |
| `C_local_concrete_rewrite` | 12/16 | 75.0% | 0.5617 | 12 | 150.5 |
| `D_abstract_transfer` | 16/16 | 100.0% | 0.0455 (+8.9531s form) | 20 | 3.0 |
| `E_concrete_bounded_rewrite` | 15/16 | 93.8% | 0.4804 | 15 | 318.47 |
| `E_unfiltered_diagnostic` | 12/16 | 75.0% | 0.427 | 12 | 321.0 |

## Break-Even Analysis (D vs E across K Unseen Types)

- `D` one-time formation time: `8.9531s` (150 Lean calls)
- `D` mean per unseen type: `0.0152s`
- `E` mean per unseen type: `0.1601s` (unfiltered: `0.1423s`)
- **Break-even $K^*$**: `61.76`

| K Unseen Types | D Cumulative (s) | E Cumulative (s) | Winner | D / E Ratio |
|---:|---:|---:|---|---:|
| 1 | 8.9683 | 0.1601 | **E** | 56.005 |
| 2 | 8.9835 | 0.3203 | **E** | 28.05 |
| 5 | 9.029 | 0.8007 | **E** | 11.277 |
| 10 | 9.1048 | 1.6013 | **E** | 5.686 |
| 20 | 9.2564 | 3.2027 | **E** | 2.89 |

## Verdicts
- **H0-1**: `D_OUTPERFORMS_E`
- **H0-6**: `D_AMORTIZES_AT_K_STAR=61.76`
