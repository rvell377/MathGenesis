# MathGenesis Stage 3 Report: Exogenous-Signal-Only Neural Self-Learning (`N0_random` vs `N1_neural`)

- **Foundation**: `F1` | **Pretrained Weights**: `None` | **Intrinsic Proxy Reward**: `None` (Binary Lean acceptance ONLY)
- **Training**: `32` exogenous 8-state worlds (`budget=6/world`, elapsed `43.615s`)

## Held-Out Evaluation (Frozen Policy)

| Eval Split | Mode | Worlds | Attempted | Proved | Hit Rate | Paired W-L-T (N1 vs N0) | CLI Verify |
|---|---|---:|---:|---:|---:|---|---|
| Unseen 8-state | `N0_random` | 20 | 120 | 27 | 22.5% | - | PASS |
| Unseen 8-state | `N1_neural` | 20 | 120 | 95 | 79.2% | 20W-0L-0T | PASS |
| Out-of-Size 12-state | `N0_random` | 20 | 120 | 30 | 25.0% | - | PASS |
| Out-of-Size 12-state | `N1_neural` | 20 | 120 | 80 | 66.7% | 18W-0L-2T | PASS |