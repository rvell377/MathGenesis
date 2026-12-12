# MathGenesis Stage 3 Report: Exogenous-Signal-Only Neural Self-Learning (`N0_random` vs `N1_neural`)

- **Foundation**: `F1` | **Pretrained Weights**: `None` | **Intrinsic Proxy Reward**: `None` (Binary Lean acceptance ONLY)
- **Training**: `16` exogenous 8-state worlds (`budget=6/world`, elapsed `37.626s`)

## Held-Out Evaluation (Frozen Policy)

| Eval Split | Mode | Worlds | Attempted | Proved | Hit Rate | Paired W-L-T (N1 vs N0) | CLI Verify |
|---|---|---:|---:|---:|---:|---|---|
| Unseen 8-state | `N0_random` | 10 | 60 | 15 | 25.0% | - | PASS |
| Unseen 8-state | `N1_neural` | 10 | 60 | 46 | 76.7% | 10W-0L-0T | PASS |
| Out-of-Size 12-state | `N0_random` | 10 | 60 | 18 | 30.0% | - | PASS |
| Out-of-Size 12-state | `N1_neural` | 10 | 60 | 38 | 63.3% | 7W-0L-3T | PASS |