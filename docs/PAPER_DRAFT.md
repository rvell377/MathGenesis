# MathGenesis: Automated Discovery and Zero-Axiom Certification of Quotient Structures, and the Empirical Limits of Abstraction in Library-Free Lean 4

**Technical Research Paper / Preprint (v4.4 — Claim-to-Theorem Lean Certification, Factorial Ablation & All-Candidate Exact MDL Edition)**  
Date: 2026-12-14 | Suites: `v4.4` Claim-to-Theorem & Factorial Suite + `v4.3` Case Study + `v4.2` Transfer/Cross-Grammar Suites + `v3.2`–`v4.1`

---

## Abstract

To what extent can a formal exploration system synthesize inductive datatypes and recursive operations, discover quotient algebraic structures, and certify their non-degeneracy and algebraic properties **without access to human mathematical libraries (`Init`/`Std`/`Mathlib`) or pretrained language models**—and when does abstraction actually improve theorem proving or proof compression? We present **Project MathGenesis (v4.4)**, a library-free Lean 4.24.0 (`prelude`-only `Foundation-0`/`Foundation-1`, `used_axioms == []`) + Python exploration framework with strict one-way evaluation isolation and explicit disclosure of all human-supplied search grammars and verification probes.

Following two rounds of zero-base external methodological audits (v4.2 and v4.3), v4.4 enforces strict **Claim-to-Theorem Lean-only algebraic and degeneracy classification** (zero finite-sample variables in the classifier, backed by zero-axiom Lean refutation theorems `QuotRefute_*` on $\bar{f}$ and universal projection/constant theorems), removes candidate pre-pruning from our **exact connected-component 0-1 MDL optimizer** (retaining all `Baseline`, `Concept`, and `Quotient` proof candidates), repairs constant-map certification (`Q1` sanity check: `115/115` two-sided, `0/115` non-degenerate), proves a polymorphic **general lifting theorem (`MG.Lift.FactorL_OpIdem`)** in zero-axiom `F1`, and evaluates quotient discovery with a **2×2+1 factorial `Q0–Q4` comparison** (5 seeds, retry-on-proof-failure, unified candidate/time accounting) plus **schema-level 10,000-resample cluster bootstrap 95% CIs, op-level exact paired sign tests, and Leave-One-Grammar-Out (LOGO) sensitivity analysis**. Across our v4.4 flagship suites (`used_axioms == []`, `false_accepted == 0`, `100.0%` independent `lean` CLI pass across all `9,700` committed library + evaluation declarations in the 36-schema run and all `15/15` factorial runs), we establish four core results:

1. **Claim-to-Theorem Lean-Certified Quotient Algebras (`36` schemas, `355` binary ops, `305` concepts)**: Under strict 3-state (`Proved`/`Refuted`/`Unknown`) classification, **`98`** concepts form Lean-proved **two-sided quotient algebras**. Zero-axiom Lean 4 certification proves that **`82 / 98 (83.7%)`** are **`certified_non_degenerate`** and **`16 / 98 (16.3%)`** are **`proved_right_projection`** (each backed by a universal `MG.Concept.ImgR_*` Lean theorem; `0` constant or left-projection). Classifying strictly from Lean-proved/Lean-refuted theorems on $\bar{f}$ (with zero sample inputs) partitions the `82` certified non-degenerate quotients into **`23` Lean-certified monoids** (`15` `lean_certified_non_idempotent_monoid`, `7` `lean_certified_idempotent_monoid`, `1` `lean_certified_non_commutative_non_idempotent_monoid`), **`54` `lean_certified_non_associative_left_unital_magma`** (each backed by a Lean refutation of associativity), and **`5` `lean_certified_non_degenerate_unclassified`** (separately noting `22` observationally commutative candidates where `comm` remains `unknown` in Lean, and `4` sampled closed subalgebra table classes for $|\phi(S)| \le 6$). Certified non-degenerate two-sided quotients yield **`116` Law Elevations** (including `1` non-degenerate associativity elevation on binary-tree op `MG.Op.0403`, versus `13` from Lean-proved right-projection degeneracy), and the `fresh (30)` schemas alone reproduce `64` certified non-degenerate quotients and `11` Lean-certified monoids.
2. **Post-Hoc Zero-Axiom Isomorphism Case Study (`BinTree / ~_phi ≅ (Nat, +, 0)`) & General Lifting Theorem**: For the autonomously discovered non-degenerate binary-tree quotient (`MG.Op.0403`), case-study-specific maps and proofs formally certify in zero-axiom `F1` (`5` isomorphism/homomorphism theorems, independent `lean` CLI `PASS`) that the infinite quotient is isomorphic as a monoid to $(\mathbb{N}, +, 0)$. Separately, we prove in zero-axiom `F1` the polymorphic lifting theorem **`MG.Lift.FactorL_OpIdem`**: $\forall (\alpha)\, f\, \phi,\ (\forall x\, y, f(\phi\, x, y) = f(x, y)) \to (\forall x, \phi(f(x, x)) = \phi(x)) \to \forall x\, y, f(f(x, x), y) = f(x, y)$, explaining the exact equational pattern responsible for all `+3` non-degenerate held-out gains.
3. **Candidate-Budget-Controlled 2×2+1 Factorial `Q0–Q4` Comparison (`12` schemas, `115` ops, `15/15` CLI `PASS`)**: First, `Q1` (constant map $\phi(x)=c_0$) matches mathematical expectation with **`115/115` two-sided (`115/115` `proved_constant_phi`, `0/115` `certified_non_degenerate`, `+0` gain)**. Second, decoupling search strategy (`Random Q2` / `Enum Q3` / `Behavioral Partition Q4`) from the left-factoring requirement (`weak` vs. `factor`) with retry-on-proof-failure proves that **adding left-factoring alone does *not* reproduce `Q4`'s raw-equation proving utility**: `Q2_factor` (5 seeds: `+2.0 ± 0.0`, `+0.0` non-deg) and `Q3_factor` (`+2`, `+0` non-deg) lag far behind **`Q4` (`+19`, `+3` non-deg / `+16` right-proj)**, with schema-level cluster bootstrap 95% CIs strictly positive across all four pairwise comparisons (`Q4 vs Q3_factor`: `+17.0 [+2.0, +36.0]`) and `Q4` being the fastest quotient-search condition (`319.0s`). Conversely, `Q3_factor` (`61` cert. non-deg, `68` non-deg elevations, `4` `assoc`) and `Q2_factor` (`60.4 ± 0.9` cert. non-deg) significantly outperform `Q4` (`35` cert. non-deg, `40` elevations) on quotient count (sign test $p < 0.0001$), confirming an **empirically observed trade-off under the tested grammar** between quotient discovery breadth and raw-equation rewriting utility.
4. **All-Candidate Exact 0-1 MDL & Empirical Limits of Abstraction**: On normalized-overlap-filtered Clean held-out equations (`2,951` eqs across `36` schemas, with no exact normalized overlap with baseline lemmas), Concepts+Quotients add **`+19` equations (`1,040 → 1,059`, `+0.64 pp`, cluster bootstrap 95% CI `[0.03, 1.49]`; `+3` [`+0.10 pp`, CI `[0.00, 0.27]`] from certified non-degenerate quotients)**, concentrated entirely in `left_rec` (LOGO dropping `left_rec` leaves `32` certified non-degenerate quotients and `3` Lean monoids but `+0` Clean gain), while conditional quotient-lifted goals are reported separately (`89/89` vs. `31/89`). Retaining *all* `Baseline`, `Concept`, and `Quotient` proof candidates without pre-pruning, **exact connected-component 0-1 optimization (`is_exact_over_retained_candidates = True`, max `59,049` combinations/component)** proves that keeping **`0/305` concepts (`152,146` AST, vs. greedy `152,682`)** is the **exact optimum over retained proof candidates**—showing no compression under the tested candidate banks. Together with `D3/D4` tying concrete induction+lemmas (`B`: `89/210`, `+16.9%` time) and parity with a `QuickSpec`-inspired baseline (`702` vs. `701 / 1,160`), our results rigorously bound where abstraction pays off in library-free formal discovery.

---

## 1. Introduction & Research Questions

Automated theorem provers powered by large human libraries (`Mathlib`, `Isabelle/AFP`) and pretrained LLMs achieve strong benchmark scores, yet leave open two foundational scientific questions: **(1) in a strictly library-free formal kernel without pretrained weights, can an automated explorer synthesize inductive datatypes and operations, discover non-degenerate quotient algebraic structures, and formally certify both their non-degeneracy and algebraic classifications with zero axioms?** and **(2) under overlap-filtered evaluation, factorial ablation, and exact all-candidate optimization, what are the true empirical limits of abstraction on equational proving and proof compression?**

Answering these questions honestly requires avoiding two common methodological pitfalls:
1. **Overclaiming Autonomy**: Library-free does *not* mean assumption-free. MathGenesis uses human-designed recursion grammars, observational partition and congruence pipelines, and—for algebraic law verification—an explicit probe table of standard algebraic laws (`assoc`, `comm`, `idem_op`, left/right identity, left/right absorber) in the tradition of schema/template-based explorers (IsaScheme, RoughSpec). We explicitly disclose every human-supplied mechanism (§2.2).
2. **Evaluation Bias, Sample-Based Classification & Pre-Pruned Optimization**: Mixing conditional goals generated from discovered laws into held-out benchmarks, omitting lemma deduplication (`exclude_keys`), conflating finite-sample heuristics with Lean-certified algebraic classes, pre-pruning proof candidates before exact MDL optimization, or confounding search strategy with factoring requirements distorts scientific conclusions. Version 4.4 resolves all of these systematically.

We organize MathGenesis v4.4 around four falsifiable research questions:
- **RQ1 (Claim-to-Theorem Certified Quotient Discovery)**: Across synthesized inductive types and multi-grammar binary operations, how many discovered normalizers form **Lean-certified non-degenerate** two-sided quotient algebras, what **strictly Lean-certified algebraic classes** emerge without finite-sample heuristics, and how sensitive are these findings to grammar choice (LOGO) and standard vs. fresh schemas?
- **RQ2 (Factorial Disentanglement — `Q0–Q4`)**: In a candidate-budget-controlled 2×2+1 factorial comparison separating search strategy (`Random` / `Enum` / `Behavioral Partition`) from left-factoring (`weak` vs. `factor`) with `Q1` sanity checking and retry-on-proof-failure, what drives quotient discovery breadth vs. Clean held-out rewriting gains?
- **RQ3 (All-Candidate Exact MDL & Compression Limits)**: When retaining *all* `Baseline`, `Concept`, and `Quotient` proof candidates on normalized-overlap-filtered Clean held-out equations, does exact connected-component 0-1 optimization find any proof compression?
- **RQ4 (Limits of Abstract Transfer & Cross-Grammar Equational Proving)**: How do goal-directed abstract provers (`D1–D4`) compare against concrete induction+lemmas (`B`), and how does MathGenesis compare against a `QuickSpec`-inspired background-pruning baseline across `60` multi-grammar schemas?

---

## 2. Architecture, Isolation & Explicit Prior Disclosure

We explicitly reject claims of "zero priors" or "template-free law discovery." Our verifiable claim is **library-free, zero-axiom Lean 4 (`prelude`-only) formal exploration with zero pretrained weights, explicit disclosure of all search/probe grammars, and 100% independent `lean` CLI verification of both library and evaluation proofs**.

### 2.1 Three-Layer Knowledge Isolation

```mermaid
flowchart LR
    subgraph Engine["Exploration & Synthesis Layer (Python)"]
        SYN["Multi-Grammar Typed Term & Op Synthesizer"]
        PRO["Generic Ind / Quotient / Refutation Prover"]
        MDL["All-Candidate Exact 0-1 MDL Optimizer"]
        DB[("SQLite KnowledgeDB + JSONL")]
    end

    subgraph Kernel["Trusted Kernel Layer (Lean 4.24.0 Persistent Process)"]
        RPC["NDJSON stdio Bridge"]
        AST["Restricted Core Term AST"]
        ENV["Prelude-Only Env (F0 / F1)"]
        AUD["CollectAxioms & Constant Audit"]
    end

    subgraph Offline["Isolated Offline Audit (Zero Feedback)"]
        CLI["Separate lean CLI (Library + Eval Proofs)"]
        EVL["evaluator/ (4-State Bidirectional Entailment)"]
    end

    Engine <-->|"Core AST JSON"| RPC
    RPC --> AST --> ENV --> AUD
    Engine <--> DB
    DB -.->|"One-way Full Export"| CLI
    DB -.->|"Read-only SQLite"| EVL
```

1. **Environment Isolation**: `Foundation-0` (`F0`) is an empty `prelude` environment (pure CIC). `Foundation-1` (`F1`) adds only minimal constructive logical inductives (`MG.F1.Eq`, `True`, `False`, `And`, `Or`, `Not`, `Exists`) and kernel-checked equality helpers (`eq_symm`, `eq_trans`, `congr_arg`, `congr_arg2`), excluded from discovery counts. Zero `Init`/`Std`/`Mathlib`, zero `Nat`/`Quotient` axioms.
2. **Syntactic Restriction**: The kernel accepts only de Bruijn Core Term AST JSON; `axiom`, `sorry`, `import`, `partial`, `unsafe`, macros, and tactics do not exist in the protocol.
3. **Full-Population Post-Hoc Audit**: Every committed declaration—including **all committed Clean held-out and conditional evaluation proofs** (`1,343` eval proofs + `8,357` library decls = `9,700` decls in §4.1, plus all `15/15` runs in §4.3)—is checked for `used_axioms == []` and exported to standalone `prelude` `.lean` files verified by a separate `lean` CLI process.

### 2.2 Explicit Prior, Search-Grammar & Probe Disclosure

| Component | Human-Supplied Mechanism / Inductive Bias | Autonomously Discovered / Certified Output |
|---|---|---|
| Inductive types | Constructor arity tuples `(0,1)`, `(0,2)`, etc. (`Sort 1` inductives) | Concrete type declarations (`MG.T*`) |
| Recursive ops | `T.rec.{1}` grammars: `left_rec`, `shallow_case`, `nested_rec`, `G2_right_rec`, `G3_nested_accum` | Non-trivial recursive definitions (`MG.Op.*`) |
| Equational proofs & lemmas | Structural induction (`T.rec.{0}`), β/ι-reduction, congruence, impasse subgoal extraction + generalization | Concrete Lean proofs (`MG.VT.*`) & auxiliary lemmas (`MG.VLem.*`) |
| Quotient discovery | Behavioral partition detection (`detect_behavioral_partition`) or direct `Q2`/`Q3` search over bounded `T.rec.{1}` normalizer space (`_candidate_phi_branch_options`); 3-state verification + Lean refutation pipeline | Normalizers `phi` (`MG.Concept.Phi_*`), `98` two-sided quotients (`82` Lean-certified non-degenerate, `16` Lean-certified right-projection), `MG.Quot.Op_*`, Lean refutation & non-degeneracy certificates |
| Algebraic law probes | **Explicit verification probe table (`law_specs`)**: `assoc`, `comm`, `idem_op`, `left/right_id_c*`, `left/right_absorb_c*` (analogous to IsaScheme/RoughSpec templates) | Proved quotient laws (`MG.Quot.*`), zero-axiom raw-$f$ and $\bar{f}$ refutations (`RawRefute_*`, `QuotRefute_*`), strictly Lean-certified algebraic classes, Law Elevation events |
| `Prop` relations & HO predicates (Secondary) | Depth-1/2 `Prop` enumerator + schema-agnostic algebraic antisymmetry sufficient conditions (no `(0,1)` Nat hardcode); dependent-telescope Plotkin anti-unification over specialized morphism pools | `796` observationally distinct relations, `8` partial orders, `10` variable-arity predicates (`[3,4,5,7]`), `6` composition theorems |
| Abstract theories (`D1–D4`) | Structural `TheoryBundler`, `D1` lookup, `D2` abstract BFS rewrite, `D3`/`D4` hybrid provers | Abstract bundles (`MG.Theory.*`), multi-order break-even sensitivity analysis |

*Autonomy Boundary*: MathGenesis operates at the level of **automated structure discovery and formal certification within human-designed meta-algorithms** (synthesizing concrete normalizers, proving congruence/non-degeneracy/laws). It does *not* invent the abstract concept of "quotient algebra" itself or autonomously formulate new concept-formation rules.

---

## 3. Core v4.4 Methodology

### 3.1 Claim-to-Theorem Lean Certification: 3-State Classification, Degeneracy & Algebraic Classes
Implemented in [engine/quotient_algebra.py](../engine/quotient_algebra.py):
- **Quotient Realization Without `Quot` Axioms**: A normalizer $\phi : T \to T$ satisfying idempotence $\forall x, \phi(\phi(x)) = \phi(x)$ and two-sided congruence $\forall x\,y, \phi(f(\phi(x), \phi(y))) = \phi(f(x, y))$ defines a canonical representative system for the congruence $x \sim_\phi y \iff \phi(x) = \phi(y)$ with induced quotient operation $\bar{f}(x, y) := \phi(f(x, y))$, requiring zero quotient axioms. For constant normalizers $\phi(x) = c_0$, v4.4 proves `MG.Quot.ConstPhi_* : ∀ x, phi x = c0` by structural induction and derives `Idem`, `CongL`, `CongR`, and `Cong2` directly from it—eliminating the v4.3 `Q1` certification bug.
- **Logically Sound 3-State Classification (`Proved` / `Refuted` / `Unknown`)**: Never conflates failure to prove with falsity ($\neg\text{Proved}(P) \not\Rightarrow \text{Proved}(\neg P)$). For each structural property (`idem`, `cong_left`, `cong_right`, `cong2`) and each $\bar{f}$ algebraic law (`assoc`, `comm`, `idem_op`), failure to prove triggers finite counterexample search (depth $\le 4$); if found, it is certified via a zero-axiom Lean negation theorem (`MG.Quot.Refute_*`, `MG.Quot.QuotRefute_* : P -> MG.F1.False`); otherwise it is marked `unknown`.
- **Lean-Backed Degeneracy Certification**: Every quotient is tested against four degeneracy hypotheses—constant $\phi$, constant $\bar{f}$, left projection ($\bar{f}(x,y) = \phi(x)$), and right projection ($\bar{f}(x,y) = \phi(y)$). A quotient is labeled **`certified_non_degenerate`** *only* when all four negations are formally proved in Lean 4 (`CertNonConstPhi_*`, `CertNonConstOp_*`, `CertNonLeftProj_*`, `CertNonRightProj_*`); **`proved_constant_phi`** only when `∀ x, phi x = c0` is proved in Lean; and **`proved_right_projection`** (resp. `proved_left_projection`) only when the universal projection identity `MG.Concept.ImgR_*` (resp. `ImgL_*`) is proved in Lean. Unproved cases are labeled `unverified_*`.
- **Zero-Sample Algebraic Classification (`classify_quotient_algebra_from_lean_theorems`)**: Unlike v4.3, v4.4's algebraic classifier takes **zero finite-sample variables** as input. A quotient is classified as a monoid (`lean_certified_idempotent_monoid`, `lean_certified_non_idempotent_monoid`, `lean_certified_non_commutative_non_idempotent_monoid`, etc.) *only* when `assoc`, `left_id`, and `right_id` are all formally proved in Lean 4 on $\bar{f}$ (and non-commutativity or non-associativity *only* when a `QuotRefute_*` Lean theorem is proved). Sample-based observations (e.g., whether `comm` holds on finite samples when `comm = unknown` in Lean, or closed subalgebra Cayley table signatures on $|\phi(S)| \le 6$) are strictly quarantined into `observational_notes`.
- **Polymorphic General Lifting Theorem (`MG.Lift.FactorL_OpIdem`)**: Proved directly in zero-axiom `F1` (`prove_general_lifting_theorems`), establishing that left-factoring $f(\phi(x), y) = f(x, y)$ plus quotient idempotence $\phi(f(x, x)) = \phi(x)$ universally implies $f(f(x, x), y) = f(x, y)$ for any type $\alpha$, binary operation $f$, and unary map $\phi$.

### 3.2 Overlap-Filtered Evaluation & All-Candidate Exact Connected-Component 0-1 MDL
- **Normalized-Overlap-Filtered Held-Out Equations**: `collect_lemma_exclude_keys(baseline_lemmas)` extracts normalized equation keys (both orientations `lhs = rhs` and `rhs = lhs`) from all discovered `MG.VLem.*` and `MG.VT.*` theorems and passes them as `exclude_keys` to `generate_heldout_equations`, ensuring **no exact normalized overlap with baseline lemmas**. (A retrospective audit of v4.2 showed `657 / 3,015 = 21.79%` overlapped with `baseline_lemmas`.)
- **Strict Separation of Conditional Goals**: Goals generated from elevated quotient laws (`generate_quotient_lifted_goals`) are evaluated and reported in a strictly separate section and **never** added to Clean held-out counts or MDL.
- **All-Candidate Exact Connected-Component 0-1 MDL Optimizer**: Fixing a v4.3 limitation where the shorter of `Concept` and `Quotient` proofs was pre-selected by raw proof AST before optimization, v4.4 retains **all** available proof candidates (`Baseline`, `Concept`, `Quotient`) for every Clean shared goal without pre-pruning. The coupling graph over switchable goals is decomposed into connected components and solved by exact enumeration over all candidate combinations (`is_exact_over_retained_candidates = True`), guaranteeing the **exact optimum over retained proof candidates** (unit-tested in [tests/test_v44_audit_rigor.py](../tests/test_v44_audit_rigor.py) on the 3-option counterexample where raw-AST pre-pruning misses the optimum).

---

## 4. Experimental Results

All v4.4 experiments ran on Lean `4.24.0` + Python `3.12` (Windows Native, Ryzen 9 7940HS, 32 GB RAM) with `used_axioms == []`, `false_accepted == 0`, and `100.0%` independent `lean` CLI pass. All v4.4 snapshots are archived in [docs/snapshots/v4_4_2026-12-14/](snapshots/v4_4_2026-12-14/).

### 4.1 Claim-to-Theorem Quotient Certification, Stratified Statistics & All-Candidate Exact MDL (`36` Schemas)
Executed in [experiments/run_v44_quotient_and_mdl.py](../experiments/run_v44_quotient_and_mdl.py) (`36` schemas: `6` standard + `30` fresh; `355` binary ops: `211` `left_rec`, `72` `shallow_case`, `72` `nested_rec`; `924.46s`; **`9,700` committed declarations including all `1,343` evaluation proofs and `MG.Lift.FactorL_OpIdem`**, `lean_cli_verified = True`; [quotient_mdl_v44_report.md](snapshots/v4_4_2026-12-14/quotient_mdl_v44_report.md)):

#### 4.1.1 Strict 3-State Classification & Lean-Certified Algebraic Classes (Zero Sample Inputs)
| Lean-Certified Algebraic Class (Two-Sided Quotients = `98`) | Degeneracy Status (Lean-Backed) | Count |
|---|---|---:|
| **`lean_certified_non_idempotent_monoid`** (`assoc` + `left_id` + `right_id` proved; `idem_op` refuted) | `certified_non_degenerate` | **15** |
| **`lean_certified_idempotent_monoid`** (`assoc` + `left_id` + `right_id` + `idem_op` proved) | `certified_non_degenerate` | **7** |
| **`lean_certified_non_commutative_non_idempotent_monoid`** (`assoc` + `left_id` + `right_id` proved; `comm` & `idem_op` refuted) | `certified_non_degenerate` | **1** |
| **`lean_certified_non_associative_left_unital_magma`** (`assoc` Lean-refuted; `left_id` proved) | `certified_non_degenerate` | **54** |
| **`lean_certified_non_degenerate_unclassified`** (non-deg proved; `assoc` `unknown`) | `certified_non_degenerate` | **5** |
| **`lean_certified_right_projection`** (universal `ImgR` proved in Lean) | `proved_right_projection` | **16** |

- **Total Lean-certified monoids**: **`23`** (`15 + 7 + 1`), all with `assoc`, `left_id`, and `right_id` formally proved in zero-axiom Lean 4.
- **Quarantined observational notes (unproved in Lean)**: `22` of the `82` certified non-degenerate quotients are observationally commutative on finite samples (`comm = unknown` in Lean), and `4` sampled closed subalgebra table classes appear for $|\phi(S)| \le 6$. Neither observation is used to assign any certified algebraic class.
- **Structural 3-state breakdown (`305` concepts)**: `98` `two_sided_quotient_algebra`, `70` `one_sided_proved_other_unknown`, `2` `left_congruence_only`, `76` `refuted_non_idempotent`, `59` `unproved_unknown` (all refuted properties backed by zero-axiom Lean negation theorems). Certified non-degenerate two-sided quotients yield **`116` Law Elevations** (`1` non-degenerate `assoc` elevation on `MG.Op.0403`; `13` `assoc` elevations come from `proved_right_projection`).

**Generator Grammar Bias Analysis**: Across all `355` binary operations, **`352 / 355 (99.2%)`** possess a left-identity base constructor $f(c_i, y) = y$. This explains both why raw two-sided observational partitions collapse to equality ($f(c_0, a) = f(c_0, b) \iff a = b$, yielding `two_sided_resynthesis_count == 0`) and why right-absorber / right-identity elevations dominate.

#### 4.1.2 Stratified Analysis: By Grammar, Leave-One-Grammar-Out (LOGO) & Standard vs. Fresh
| Stratum | Ops | Two-Sided | Cert. Non-Deg | Lean Monoids | Non-Deg Elev (`Assoc`) | Clean Gain (`Non-Deg`) |
|---|---:|---:|---:|---:|---:|---:|
| Grammar: `left_rec` | 211 | 66 | **50** | **20** | 72 (1) | **+19 (+3)** |
| Grammar: `shallow_case` | 72 | 32 | **32** | **3** | 44 (0) | +0 (+0) |
| Grammar: `nested_rec` | 72 | 0 | 0 | 0 | 0 (0) | +0 (+0) |
| LOGO: Drop `left_rec` | 144 | 32 | 32 | 3 | 44 (0) | +0 (+0) |
| LOGO: Drop `nested_rec` | 283 | 98 | 82 | 23 | 116 (1) | +19 (+3) |
| LOGO: Drop `shallow_case` | 283 | 66 | 50 | 20 | 72 (1) | +19 (+3) |
| Split: `standard` (`6` schemas) | 55 | — | 18 | 12 | 18 | +10 (+2) |
| Split: `fresh` (`30` schemas) | 300 | — | **64** | **11** | **98** | **+9 (+1)** |

Stratification reveals two clear structural facts: (1) `fresh` schemas independently reproduce `64` certified non-degenerate quotients, `11` Lean-certified monoids, and `98` non-degenerate elevations; (2) `shallow_case` produces `32` certified non-degenerate quotients and `3` Lean monoids with `+0` Clean held-out gain, whereas **100% of Clean held-out gains (`+19`, non-deg `+3`) arise in `left_rec`**.

#### 4.1.3 Overlap-Filtered Clean Held-Out, Cluster Bootstrap CIs, Conditional Goals & All-Candidate Exact MDL
| Evaluation Bank | Metric | Baseline | Augmented (Concept+Quotient) | Net Gain / Statistical Summary |
|---|---|---:|---:|---|
| **Clean Held-Out** (`2,951` eqs; no exact normalized overlap with baseline lemmas) | Proved equations | 1,040 (35.24%) | **1,059 (35.89%)** | **`+19` (`+0.64 pp`, 10k schema cluster bootstrap 95% CI `[0.03, 1.49]`)**<br>Non-deg: **`+3` (`+0.10 pp`, CI `[0.00, 0.27]`)**; Right-proj: `+16`<br>Op-level exact paired sign test (`n=355`): All `5W-0L-350T` ($p=0.0625$); Non-deg `3W-0L-352T` ($p=0.2500$) |
| **Conditional Lifted Goals** (strictly separated, `89` eqs) | Proved equations | 31 / 89 (34.8%) | **89 / 89 (100.0%)** | `+58` (measures lifting utility on elevated laws, *not* unbiased recall) |
| **All-Candidate Exact 0-1 MDL** (`1,040` Clean shared goals) | Total AST (`unresolved=0`) | **152,146** | Greedy: `152,682` (`-536`)<br>**Exact Opt: `152,146`** | **`+0` AST (`0/305` concepts kept)**, **`is_exact_over_retained_candidates = True`** (max `59,049` combinations/component) |

- **All-Candidate Exact Optimality**: Even with *all* `Baseline`, `Concept`, and `Quotient` proof candidates retained without pre-pruning, exact connected-component 0-1 optimization proves that selecting **`0/305` concepts (`152,146` AST)** is the **exact optimum over retained proof candidates**, confirming **no compression under the tested candidate banks**. (In our v4.3 diagnostic, the only two concepts that shortened any shared Clean goal—`concept_0006` and `concept_0079`, shortening `2` goals each against `402–418` AST dependency overhead—were Lean-proved right-projection quotients; we do *not* generalize their `6–7`-goal break-even estimate to arbitrary non-degenerate quotients.)
- **Explaining the `+3` Non-Degenerate Gains**: All `3` certified non-degenerate Clean gains (`MG.Op.0604`, `MG.Op.0606`, `MG.Op.0906`) share the single syntactic pattern $f(f(x, x), y) = f(x, y)$, which is a direct instance of our zero-axiom polymorphic lifting theorem **`MG.Lift.FactorL_OpIdem`**.

---

### 4.2 Post-Hoc Formal Case Study: Infinite Quotient Monoid `BinTree / ~_phi ≅ (Nat, +, 0)` & General Lifting Theorem
Executed in [experiments/run_v43_case_study_iso.py](../experiments/run_v43_case_study_iso.py) (`3.78s`, `used_axioms == []`, independent `lean` CLI `PASS`; [bintree_quotient_iso_nat.lean](snapshots/v4_3_2026-12-14/bintree_quotient_iso_nat.lean)):

On the binary-tree type `MG.BinTree` (`c0 = Leaf`, `c1 = Node l r`), MathGenesis **autonomously** synthesizes the non-associative operation
$$f(\text{Leaf}, y) = y, \qquad f(\text{Node } l\ r, y) = \text{Node } (f(l, y))\ y$$
(formally refuted as non-associative in Lean via `MG.Quot.RawRefute_Assoc_0001`), synthesizes the left-spine normalizer
$$\phi(\text{Leaf}) = \text{Leaf}, \qquad \phi(\text{Node } l\ r) = \text{Node } (\phi\, l)\ \text{Leaf},$$
and certifies idempotence, two-sided congruence, all four non-degeneracy certificates (`CertNonConstPhi`, `CertNonConstOp`, `CertNonLeftProj`, `CertNonRightProj`), and quotient associativity (`MG.Quot.Assoc_0001`) + right identity (`Leaf`) on $\bar{f}(x,y) := \phi(f(x,y))$.

**Explicit Automation Boundary**: Whereas the normalizer $\phi$ and all quotient/non-degeneracy/associativity theorems above are produced by the general autonomous explorer, **selecting this specific operation, defining `Nat`/`add`, specifying the maps $\mathrm{toNat} : \mathrm{BinTree} \to \mathrm{Nat}$ and $\mathrm{fromNat} : \mathrm{Nat} \to \mathrm{BinTree}$, and constructing the five isomorphism proof scripts are case-study-specific post-hoc formalization code** (not autonomous isomorphism discovery). Using those explicit maps, we formally certify in zero-axiom `F1`:
1. `MG.Iso.toNat_fromNat`: $\forall n : \mathrm{Nat},\ \mathrm{toNat}(\mathrm{fromNat}(n)) = n$ (surjectivity / right inverse)
2. `MG.Iso.fromNat_toNat`: $\forall t : \mathrm{BinTree},\ \mathrm{fromNat}(\mathrm{toNat}(t)) = \phi(t)$ (bijection onto quotient normal forms $\mathrm{Im}(\phi)$)
3. `MG.Iso.toNat_phi`: $\forall t : \mathrm{BinTree},\ \mathrm{toNat}(\phi(t)) = \mathrm{toNat}(t)$ (well-definedness on $\mathrm{BinTree}/{\sim_\phi}$)
4. `MG.Iso.toNat_hom`: $\forall x\,y : \mathrm{BinTree},\ \mathrm{toNat}(\bar{f}(x, y)) = \mathrm{add}(\mathrm{toNat}(x), \mathrm{toNat}(y))$ (monoid homomorphism)
5. `MG.Iso.fromNat_hom`: $\forall m\,n : \mathrm{Nat},\ \mathrm{fromNat}(\mathrm{add}(m, n)) = \bar{f}(\mathrm{fromNat}(m), \mathrm{fromNat}(n))$ (inverse monoid homomorphism)

**General Polymorphic Lifting Theorem (`MG.Lift.FactorL_OpIdem`)**: Independently of any specific datatype, v4.4 proves in zero-axiom `F1` (`prove_general_lifting_theorems`, CLI `PASS` in §4.1):
$$\forall (\alpha : \text{Type})\ (f : \alpha \to \alpha \to \alpha)\ (\phi : \alpha \to \alpha),\ (\forall x\, y, f(\phi\, x, y) = f(x, y)) \to (\forall x, \phi(f(x, x)) = \phi(x)) \to \forall x\, y, f(f(x, x), y) = f(x, y).$$
This general theorem captures the exact algebraic mechanism behind all `3` certified non-degenerate Clean held-out gains in §4.1.3.

---

### 4.3 Candidate-Budget-Controlled 2×2+1 Factorial `Q0–Q4` Comparison (`12` Schemas, `115` Ops)
Executed in [experiments/run_v44_q0_q4_factorial.py](../experiments/run_v44_q0_q4_factorial.py) across `12` schemas (`6` standard + `6` fresh; `115` binary ops; `max_candidates = 1,000`, `max_lean_retries = 5` with retry-on-proof-failure enabled for `Q2_*`/`Q3_*`; `5` seeds `[4401..4405]` for `Q2_weak` and `Q2_factor`; unified candidate and wall-time accounting across all `7` conditions; **`15/15` runs independently Lean 4 CLI `PASS`**; [q0_q4_factorial_v44_report.md](snapshots/v4_4_2026-12-14/q0_q4_factorial_v44_report.md)):

| Cond | Strategy & Filter | Two-Sided | **Cert. Non-Deg** | RProj / Const | Non-Deg Elev (`Assoc`) | Clean Gain (`Non-Deg / RProj`) | Cands Tested | Wall Time | CLI |
|---|---|---:|---:|---:|---:|---|---:|---:|:---:|
| `Q0` | No quotient (baseline) | 0 | **0** | 0 / 0 | 0 (0) | +0 (+0 / +0) | 0 | 222.6s | `PASS` |
| `Q1` | Constant map `phi(x)=c0` | **115** | **0** | 0 / **115** | 0 (0) | +0 (+0 / +0) | 115 | 336.8s | `PASS` |
| `Q2_weak` | Random (`idem+cong2`, 5s) | 80.6 ± 2.2 | **60.0 ± 3.8** | 20.6 ± 2.4 / 0 | 48.6 ± 6.8 (3.4 ± 0.9) | +1.6 ± 1.7 (+0.0 / +1.6 ± 1.7) | 21,991.6 ± 294.8 | 412.4 ± 12.6s | `PASS` |
| `Q3_weak` | Enum (`idem+cong2`) | 82 | **44** | 38 / 0 | 41 (1) | +0 (+0 / +0) | 7,384 | 397.2s | `PASS` |
| `Q2_factor` | Random (`idem+cong2+factorL`, 5s) | 67.8 ± 2.2 | **60.4 ± 0.9** | 7.4 ± 1.5 / 0 | 42.0 ± 3.1 (3.8 ± 0.4) | +2.0 ± 0.0 (+0.0 / +2.0 ± 0.0) | 36,357.2 ± 518.4 | 408.9 ± 4.8s | `PASS` |
| **`Q3_factor`** | **Enum (`idem+cong2+factorL`)** | 71 | **61** | 10 / 0 | **68 (4)** | +2 (+0 / +2) | 12,921 | 380.9s | `PASS` |
| **`Q4`** | **MG behavioral partition** | 43 | **35** | 8 / 0 | 40 (1) | **+19 (+3 / +16)** | 14,537 | **319.0s** | `PASS` |

#### Pairwise Statistical Comparisons (`Q4` vs. `Q2_*`/`Q3_*`, Op-Level Exact Paired Sign Test & 10,000-Resample Schema Cluster Bootstrap 95% CI)
| Comparison | Cert. Non-Deg (Sign Test / Total Diff 95% CI) | Non-Deg Elev (Sign Test / Total Diff 95% CI) | Clean Gain All (Sign Test / Total Diff 95% CI) | Clean Gain Non-Deg (Sign Test / Total Diff 95% CI) |
|---|---|---|---|---|
| `Q4 vs Q2_weak` | 14W-36L ($p=0.0026$) / `-25.0 [-41.4, -10.6]` | 18W-24L ($p=0.4408$) / `-8.6 [-29.2, +12.6]` | 5W-0L ($p=0.0625$) / **`+17.4 [+2.0, +38.0]`** | 3W-0L ($p=0.2500$) / `+3.0 [+0.0, +8.0]` |
| `Q4 vs Q3_weak` | 11W-20L ($p=0.1496$) / `-9.0 [-23.0, +6.0]` | 11W-16L ($p=0.4421$) / `-1.0 [-16.0, +21.0]` | 5W-0L ($p=0.0625$) / **`+19.0 [+2.0, +41.0]`** | 3W-0L ($p=0.2500$) / `+3.0 [+0.0, +8.0]` |
| `Q4 vs Q2_factor` | 3W-33L ($p<0.0001$) / `-25.4 [-42.2, -12.0]` | 16W-17L ($p=1.0000$) / `-2.0 [-19.6, +17.2]` | 5W-0L ($p=0.0625$) / **`+17.0 [+2.0, +37.0]`** | 3W-0L ($p=0.2500$) / `+3.0 [+0.0, +8.0]` |
| `Q4 vs Q3_factor` | 0W-26L ($p<0.0001$) / `-26.0 [-42.0, -13.0]` | 0W-18L ($p<0.0001$) / `-28.0 [-44.0, -15.0]` | 5W-0L ($p=0.0625$) / **`+17.0 [+2.0, +36.0]`** | 3W-0L ($p=0.2500$) / `+3.0 [+0.0, +8.0]` |

**Key Scientific Findings from the 2×2+1 Disentanglement**:
1. **`Q1` Prover Sanity Confirmed (`115/115`)**: Constant maps certify as two-sided quotients on `115/115` ops (`115/115` `proved_constant_phi`, `0/115` `certified_non_degenerate`, `+0` Clean gain), verifying prover completeness on trivial quotients.
2. **Left-Factoring Alone Does *Not* Explain `Q4`'s Proving Advantage**: Even when `Q2_factor` and `Q3_factor` explicitly require left-factoring (`FactorL`) and retry on proof failure, their Clean held-out gains remain only `+2` (`+0` non-degenerate), whereas `Q4` achieves **`+19` (`+3` non-degenerate / `+16` right-projection)** with strictly positive schema cluster bootstrap 95% CIs against all four baselines (`+17.0 [+2.0, +36.0]` vs. `Q3_factor`) and the fastest wall time among all quotient-search conditions (`319.0s`).
3. **Empirically Observed Trade-Off Under the Tested Grammar**: Conversely, `Q3_factor` (`61` cert. non-deg, `68` non-deg elevations, `4` `assoc`) and `Q2_factor` (`60.4 ± 0.9` cert. non-deg) significantly surpass `Q4` (`35` cert. non-deg, `40` elevations) on structural quotient count ($p < 0.0001$). Thus, behavioral partition synthesis (`Q4`) targets normalizers optimized for raw-operation rewriting, whereas direct enumeration with factoring + retry (`Q3_factor`) maximizes structural quotient breadth.

---

### 4.4 Empirical Limits of Abstract Transfer (`D1–D4`) & Cross-Grammar Equational Proving (`QuickSpec`-Inspired Baseline)

#### 4.4.1 Goal-Directed Abstract Proving (`D1`–`D4`) & Order-Sensitivity Break-Even (`v4.2`)
From [experiments/run_v42_d1_d4_transfer.py](../experiments/run_v42_d1_d4_transfer.py) (`210` independent unseen targets, `12` unseen schemas, `1.5s` matched budget, CLI `PASS`):
- `A` (Induction only): `40/210 (19.0%)`, `0.97s` | **`B` (Induction + concrete lemmas)**: **`89/210 (42.4%)`**, `13.79s`, `121.4` AST
- `C` (Local concrete rewrite): `72/210 (34.3%)` | `E` (Concrete bounded rewrite): `66/210 (31.4%)`, `2.78s`
- `D1` (Fixed abstract catalog): `0/210 (0.0%)` | `D2` (Goal-directed abstract BFS): `17/210 (8.1%)` (`D2 vs D1` McNemar $p = 1.53 \times 10^{-5}$)
- `D3` / `D4` (Hybrid/unified): **`89/210 (42.4%)`**, `14.74s` / `16.12s` (`125.9` AST) — identical solved set to `B` (`(0,0)` discordant, $p=1.0$), with **`+16.9%` wall-time overhead and `+3.7%` AST overhead**.
- **Conclusion**: Against concrete induction+lemmas (`B`), **abstract theory transfer does not establish a general proving advantage**. Across `20` random orderings (order-sensitivity permutations of the same `100` unseen schemas; note that shared-base end-to-end and marginal break-even are algebraically identical under shared base costs), `D` vs. `E` marginal transfer cost crosses at `median K* = 47.0` (IQR `[44.0, 51.25]`), while true non-oracle skipping of concrete auto-lemma discovery matches `0` complete bundles.

#### 4.4.2 Level-3 Cross-Grammar Benchmark vs. `QuickSpec`-Inspired Baseline (`60` Schemas, `v4.2`)
From [experiments/run_v42_level3_quickspec.py](../experiments/run_v42_level3_quickspec.py) (`60` schemas across `G1_left_rec`, `G2_right_rec`, `G3_nested_accum`; `1,160` held-out eqs; `20.0s` matched total budget; `180/180` CLI `PASS`):
- Our in-house **`QuickSpec`-inspired baseline** (bottom-up size-ordered enumeration with background-theory equational pruning, `5,165` laws pruned) solves **`702 / 1,160 (60.52%)`** (`6.08s` mean), compared to `MG_v3_Gen` **`701 / 1,160 (60.43%)`** (`6.46s`) and `MG_v4_Concept` **`701 / 1,160 (60.43%)`** (`6.62s`; `0W–1L–59T`, sign-test $p=1.0$ — noting that $p=1.0$ indicates no detected difference rather than formal equivalence, and `17/58` non-empty schemas hit `0/20` floors while `9/12` concept schemas sat at `20/20` or `0/20` ceilings).
- **Conclusion**: MathGenesis does *not* outperform `QuickSpec`-style equational exploration on generic equational solving; its differentiation lies exclusively in **zero-axiom quotient algebra discovery and certification** (§4.1–§4.3).

#### 4.4.3 Secondary Modules Retained with Explicit Caveats
- **Generic `Prop` Depth-2 & Antisymmetry (`12` schemas, `v4.2`)**: Removing `(0,1)` Nat-add hardcodes yields a schema-agnostic algebraic antisymmetry prover verified across `(0,1)`, `(0,1,1)`, `(0,1,1,1)`, and `(0,2)` (`8` partial orders; note that the algebraic sufficient conditions—associativity, right identity, left cancellation, zero-sum-free—remain human-supplied). Depth-2 adds `+79` observationally distinct Lean-defined relations (`717 → 796`) but `+0` new partial orders (`8 → 8`).
- **Dynamic-Signature Telescope Anti-Unification (`8` schemas, `v4.2`)**: Abstracts `10` variable-arity predicates (`arities [3,4,5,7]`) and `6` generic composition theorems from `140` heterogeneous concrete theorems. *Caveat*: the `140`-theorem input pool was generated by dedicated morphism/monotone-map discoverers rather than an undifferentiated general theorem pool, so this demonstrates typed telescope inference rather than autonomous discovery of the concept of homomorphism from noise.
- **Track 1 Ablation (`v3.2`) & Track 5 Bidirectional Entailment (`v3.3`/`v4.0`)**: Boyer-Moore generalization drives equational exploration yield (`R1: 25.2% → R2b: 71.6%`), while grammar class strongly constrains recovered varieties (`100%` var-set preservation in `Reality-C`).

---

## 5. Discussion: Falsification Summary & Limitations

### 5.1 Revised Null-Hypothesis Verdicts (v4.4)

| Null Hypothesis | Rigorous Verdict in v4.4 |
|---|---|
| **H0-1** (Abstraction adds nothing over concrete lemmas) | **Not rejected for general equational proving or short-bank MDL**: `D3/D4` ties `B` (`89/210`, `+16.9%` time), all-candidate exact 0-1 MDL selects `0/305` concepts (`+0` AST), and Clean held-out gain from certified non-degenerate quotients is `+3/2,951 (+0.10 pp, CI [0.00, 0.27])`. **Refuted specifically for quotient structure recovery and conditional lifting**: `82` Lean-certified non-degenerate two-sided quotients (`23` Lean-certified monoids, `54` Lean-refuted non-associative magmas, `116` Law Elevations), `MG.Lift.FactorL_OpIdem`, and conditional quotient lifting (`89/89` vs. `31/89`). |
| **H0-2** (Variety & law spectrum is a grammar artifact) | **Strongly supported**: `99.2% (352/355)` of synthesized binary ops have a left identity, and LOGO sensitivity shows `100%` of Clean held-out gains occur in `left_rec` (while `shallow_case` yields `32` certified non-degenerate quotients and `3` Lean monoids with `+0` Clean gain). |
| **H0-3** (Neural networks are unnecessary for finite-world task ordering) | **Not rejected** under 2-level hierarchical bootstrap + Holm–Bonferroni across `1,100` worlds (Appendix B: `MLP vs Linear` Holm $p=0.107$, `MPNN vs Random` Holm $p=0.369$ — inconclusive). |
| **H0-4** (Non-reducible Stage 1 theories are known algebra) | **Reframed** via 4-state bidirectional entailment (`30/53` unique Stage 1 incomparable with 7 reference varieties). |
| **H0-5** (Concept discovery is only hardcoded templates) | **Partially refuted**: MathGenesis autonomously synthesizes concrete normalizers and certifies `82` non-degenerate quotients (`23` Lean-certified monoids) without library/Nat hardcodes; **not refuted** at the meta-rule level (algebraic law probes `law_specs` and quotient/anti-unification pipelines remain human-designed). |
| **H0-6** (Abstraction worsens total cost) | **Nuanced / not generally refuted**: Order-sensitivity `D` vs. `E` crosses at `median K* = 47.0` under shared base costs, but `D4` is `+16.9%` slower than `B` on `210` targets, all-candidate exact 0-1 MDL keeps `0` concepts on tested banks, and naive non-oracle skipping of base lemmas matches `0` bundles. |

### 5.2 Key Limitations
1. **Human-Designed Meta-Algorithms & Law Probes**: The quotient discovery pipeline, algebraic law probe table (`law_specs`), and antisymmetry sufficient conditions are human-designed. Inventing new concept-formation rules autonomously remains open.
2. **Rarity of Structural Law Elevation & Unproved Commutativity**: Only `1 / 355` ops achieved a certified non-degenerate `assoc` elevation (while `13` came from Lean-proved right-projection degeneracy), and `22` observationally commutative quotients remain `comm = unknown` in Lean under the current inductive prover.
3. **No Compression Observed Under Tested Candidate Banks**: Exact 0-1 optimization over all retained proof candidates (`Baseline`/`Concept`/`Quotient`) yields `0/305` concepts (`152,146` AST) on short Clean held-out banks; whether deeper/multi-step equational banks exhibit net MDL compression remains future work.
4. **In-House Baseline, Dedicated HO Inputs & Post-Hoc Case Study Maps**: Our `QuickSpec`-inspired baseline is a reimplementation inside Lean rather than external Haskell QuickSpec 2; dynamic HO anti-unification (§4.4.3) used morphism-enriched theorem pools; and the `BinTree ≅ (Nat, +, 0)` isomorphism maps/proofs (§4.2) are case-study-specific post-hoc formalization code.

---

## 6. Related Work

- **Automated Concept Formation — AM (Lenat, 1977) & HR (Colton et al., 1999; 2002)**: Pioneered automated concept formation and conjecture making (HR generated 20 OEIS integer sequences and rediscovered abelian groups, centers, and normal subgroups using finite data tables, OTTER, and MACE, while noting quotient groups and cosets as difficult extensions). MathGenesis differs by operating over **infinite inductive types** in a **library-free Lean 4 `prelude` kernel** to synthesize recursive normalizers $\phi$ and formally certify congruence, non-degeneracy, and algebraic classifications with zero axioms.
- **Inductive Theory Exploration — IsaCoSy (Johansson et al., 2010), IsaScheme (Montano-Rivas et al., 2012), QuickSpec / HipSpec / Hipster (Claessen et al., 2013; Johansson et al., 2014; Smallbone et al., 2017), TheSy (Singher & Itzhaky, 2021), RoughSpec, & Lemmanaid (2024)**: Established observational conjecture generation, e-graph/SyGuE exploration, and schema/template-guided law discovery over inductive types. MathGenesis's `law_specs` verification probes follow the IsaScheme/RoughSpec template lineage; its specific architectural contribution is **synthesizing recursive quotient normalizers $\phi$ and formally certifying congruence, non-degeneracy, and law elevation in a library-free proof kernel**.
- **Quotient Infrastructure in Proof Assistants**: Isabelle's `quotient_package` / `lift_definition`, Lean's `Quot` axioms, and Coq Setoids / QITs assist humans in lifting definitions over user-specified equivalences; MathGenesis automates the *discovery* of normalizers and avoids quotient axioms via idempotent canonical representatives.
- **Library Learning & Proof Compression — DreamCoder (Ellis et al., 2021), Stitch (Bowers et al., 2023), Babble (Cao et al., 2023), & 2025–2026 Lean 4 Compression Studies (`LeanLean`, `DreamProver`, `VeriBase`)**: Prior work has documented corpus overfitting, negative abstractions, and "compression debt" in LLM/Mathlib proof corpora. MathGenesis complements this literature with a **zero-LLM, library-free, all-candidate exact 0-1 MDL audit** finding no compression on tested short equational banks.

---

## 7. Reproducibility & Artifact Checklist

- **Environment**: Lean `v4.24.0` ([lean-toolchain](../lean_backend/lean-toolchain)), Python `3.12` via `uv` ([pyproject.toml](../pyproject.toml)), CI in [.github/workflows/ci.yml](../.github/workflows/ci.yml).
- **v4.4 Snapshots & Standalone Verified Lean Artifacts**: [docs/snapshots/v4_4_2026-12-14/](snapshots/v4_4_2026-12-14/) (`quotient_mdl_v44_report.md`, `quotient_mdl_v44_summary.json`, `q0_q4_factorial_v44_report.md`, `q0_q4_factorial_v44_summary.json`). Prior snapshots preserved in `v4_3_2026-12-14/` (incl. `bintree_quotient_iso_nat.lean`), `v4_2_2026-12-14/`, `v4_1_2026-12-14/`, `v4_0_2026-12-14/`.
- **Automated Tests**: `uv run pytest tests/ -q` (includes v4.4 all-candidate 3-option MDL counterexample test, `Q1` 100% constant-map certification test, Claim-to-Theorem zero-sample classifier test, and `MG.Lift.FactorL_OpIdem` zero-axiom Lean CLI test in [tests/test_v44_audit_rigor.py](../tests/test_v44_audit_rigor.py)).

---

## 8. Conclusion

Project MathGenesis v4.4 demonstrates what can—and cannot—be rigorously established in a library-free, zero-axiom Lean 4 exploration environment under strict Claim-to-Theorem certification, overlap-filtered evaluation, factorial ablation, and all-candidate exact MDL optimization. On the positive side, MathGenesis autonomously discovers and formally certifies **`82` non-degenerate two-sided quotient algebras**—strictly classified from Lean theorems alone into **`23` Lean-certified monoids**, **`54` Lean-refuted non-associative left-unital magmas**, and `5` unclassified non-degenerate quotients (plus `16` Lean-certified right-projection quotients)—proves the polymorphic lifting theorem **`MG.Lift.FactorL_OpIdem`**, and recovers an infinite quotient monoid certified post-hoc as **`BinTree / ~_phi ≅ (Nat, +, 0)`**. Our 2×2+1 factorial `Q0–Q4` comparison confirms `Q1` prover sanity (`115/115`), proves that left-factoring alone (`Q2_factor`/`Q3_factor`: `+2`, `+0` non-deg) does not reproduce `Q4`'s Clean held-out proving gain (`+19`, `+3` non-deg; all cluster bootstrap 95% CIs $> 0$), and exposes an empirically observed trade-off under the tested grammar where `Q3_factor` maximizes quotient breadth (`61` vs. `35`, $p < 0.0001$) while `Q4` maximizes raw-equation rewriting utility. On the negative side, exact 0-1 optimization over all retained proof candidates selects **`0/305` concepts (`152,146` AST)**, non-degenerate quotients add only `+3/2,951 (+0.10 pp, CI [0.00, 0.27])` on raw held-out proving, `D3/D4` do not outperform concrete induction+lemmas (`B`), and a `QuickSpec`-inspired baseline matches MathGenesis on generic equational solving—clarifying that the genuine scientific value of automated quotient discovery lies in **algebraic structure recovery and zero-axiom formal certification**, not short-horizon equational proof compression.

---

## Appendix A: Secondary Track 2 — Finite-World Budgeted CEGAR & Exact BFS Baseline
In `Reality-B` finite transition worlds (`35` unique worlds, `260/260` CLI `PASS`), invariant reuse (`C2` vs. `C1`) yields `58W–0L–72T` with gains up to `+23.75 pt`. Exact BFS solves `100.0%` of worlds, while cross-task invariant caching (`BFS_Cached`, `210/210` CLI `PASS`) cuts end-to-end Lean proof-generation time by `49%–54%` and proof MDL by `41%–52%`.

## Appendix B: Secondary Track 3 — Two-Level Hierarchical Bootstrap Re-Analysis (`1,100` Unique Worlds)
Across `10` seeds $\times$ `110` unique unseen `Reality-B` worlds (`1,100` worlds, `250/250` CLI `PASS`, 10,000-iteration 2-level hierarchical bootstrap + Holm–Bonferroni $\alpha = 0.05$): `MLP/Linear > Random/Static` are significant (Holm $p = 0.0020$), whereas `MLP vs Linear` (`+0.44 pt`, Holm $p = 0.1070$) and `MPNN vs Random` (`+1.09 pt`, Holm $p = 0.3690$) are **inconclusive**.

---

## References
- Bowers, M., et al. (2023). Top-Down Synthesis for Library Learning (*Stitch*). *POPL 2023*.
- Cao, D., et al. (2023). *Babble*: Learning Better Abstractions with E-Graphs and Anti-Unification. *POPL 2023*.
- Claessen, K., Johansson, M., Rosén, D., & Smallbone, N. (2013). Automating Inductive Proofs Using Theory Exploration (*HipSpec*). *CADE-24*.
- Colton, S. (2002). *Automated Theory Formation in Pure Mathematics* (*HR*). Springer.
- Ellis, K., et al. (2021). *DreamCoder*: Bootstrapping Inductive Program Synthesis with Wake-Sleep Library Learning. *PLDI 2021*.
- Johansson, M., Dixon, L., & Bundy, A. (2010). Conjecture Synthesis for Inductive Theories (*IsaCoSy*). *JAR* 47(3).
- Johansson, M., Rosén, D., Smallbone, N., & Claessen, K. (2014). *Hipster*: Integrating Theory Exploration in a Proof Assistant. *CICM 2014*.
- Lenat, D. B. (1977). Automated Theory Formation in Mathematics (*AM*). *IJCAI 1977*.
- Montano-Rivas, O., McCasland, R., Dixon, L., & Bundy, A. (2012). Scheme-Based Theorem Discovery and Concept Invention (*IsaScheme*). *Expert Systems with Applications* 39(2).
- Singher, E., & Itzhaky, S. (2021). Theory Exploration Powered by Deductive Synthesis (*TheSy*). *CAV 2021*.
- Smallbone, N., Johansson, M., Claessen, K., & Algehed, M. (2017). *QuickSpec* 2: Quick Specifications for Functional Programs. *JFP* 27.
