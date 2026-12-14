# MathGenesis v4.3: Fair Q0–Q4 Quotient Discovery Ablation Report

- **Schemas**: 12 (6 standard + 6 fresh), **Candidate budget/op**: 1000
- **Identical syntax space** (`_candidate_phi_branch_options`), **Identical Clean zero-leakage held-out**, **Independent Lean 4 CLI verification**

| Cond | Description | Two-Sided | **Cert. Non-Deg** | Const/RProj | Families | Non-Deg Elev (Assoc) | Clean Held-Out (+Gain) | Exact MDL (GlobalOpt) | Search Time | CLI |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: | :---: |
| `Q0` | No quotient (baseline) | 0 | **0** | 0 | 0 | 0 (0) | 356/933 (+0) | 45,586 (`True`) | 0.0s | `PASS` |
| `Q1` | Trivial constant `c0` | 0 | **0** | 0 | 0 | 0 (0) | 356/933 (+0) | 45,586 (`True`) | 72.2s | `PASS` |
| `Q2` | Random normalizer | 60 | **46** | 14 | 5 | 37 (3) | 358/933 (+2) | 45,586 (`True`) | 51.8s | `PASS` |
| `Q3` | Direct idem+cong2 enum | 55 | **38** | 17 | 5 | 42 (1) | 360/933 (+4) | 45,586 (`True`) | 44.9s | `PASS` |
| `Q4` | MG behavioral partition | 43 | **35** | 8 | 4 | 40 (1) | 375/933 (+19) | 45,586 (`True`) | 50.2s | `PASS` |
