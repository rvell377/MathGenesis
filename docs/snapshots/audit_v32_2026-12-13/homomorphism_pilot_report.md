# Audit v3.2 Pilot: General-Grammar Homomorphism Rediscovery (No Hardcoded Template)

- **Foundation**: `F1` | **Elapsed**: `7.326s` | **Axioms**: `False` | **Independent Lean CLI**: `PASS`
- **Generic Typed Grammar**: `10` `T2`-typed terms up to size `5` (`45` non-trivial candidate equations per `(h, f, g)` triple).

| Pair | Maps | Cand Eqns Tested | Obs Survivors | Proved General Cross-Eqns | Autonomously Rediscovered Homomorphisms |
|---|---:|---:|---:|---:|---:|
| `MG.Type.0001->MG.Type.0002` | 4 | 1620 | 378 | 112 | **28** |
| `MG.Type.0002->MG.Type.0003` | 4 | 540 | 57 | 26 | **4** |
| `MG.Type.0001->MG.Type.0003` | 4 | 540 | 61 | 28 | **2** |

- **Composed Homomorphisms (`(k ∘ h)(f x y) = p ((k ∘ h) x) ((k ∘ h) y)`)**: `1` verified.