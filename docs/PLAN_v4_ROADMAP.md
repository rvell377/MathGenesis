# Project MathGenesis v4 Roadmap — Research Agenda & Falsification Targets

Date: 2026-12-13  
Context: Following the v3.2 external audit revision ([PAPER_DRAFT.md](PAPER_DRAFT.md)), the core technical infrastructure, 3-state reference-variety auditor, and 6-null-hypothesis falsification baselines are in place. To move from an arXiv/workshop-grade experimental platform to a top-tier automated mathematical discovery contribution (ITP / CICM / NeurIPS), **v4 prioritizes expressive concept-formation power and total-cost abstraction wins over raw theorem count scaling.**

---

## Pillar 1 — Total-Cost Amortization of Abstraction on Infinite Types (Breaking H0-1 & H0-6)

- **Problem identified in v3.2**:
  - On small finite tables (Track 4), `B2` (`8.06s`) is `3.91×` slower than exhaustive case splitting `B0` (`2.06s`) when formation cost is included.
  - On infinite inductive types (Track 1), `24/24` unseen transfers were higher-order derived equations absent from bounded concrete search, but `MG.UInst.*` still paid concrete axiom verification cost, and we have not yet compared **abstraction + instantiation vs. concrete induction directly on the exact same hard target propositions**.
- **v4 Experiment Design**:
  1. Construct a held-out benchmark of medium-to-hard universally quantified propositions on unseen infinite inductive types (depth/size where concrete structural induction + auto-lemmas hits budget/timeout or requires multi-step auxiliary lemmas).
  2. Compare under identical wall-clock and kernel-call budgets:
     - `ConcreteOnly` (induction + lemma reuse + generalization directly on the unseen type)
     - `AbstractTransfer` (formation cost amortized over $K$ unseen types + axiom instantiation + 1-step transfer)
  3. Report the **break-even $K^*$** (number of unseen structures at which total cumulative time of `AbstractTransfer` beats `ConcreteOnly`).
- **Falsification Criterion**: If `AbstractTransfer` never amortizes formation + instantiation cost for reasonable $K$ (e.g., $K \le 20$) or fails to solve any proposition that `ConcreteOnly` cannot solve under equal time budget, report this honestly as a boundary of equational bundling.

---

## Pillar 2 — Expanding the Expressive Frontier of Autonomous Concept Formation

Current exploration is confined to first-order operations (`A → A`, `A → A → A`) and equational laws. v4 expands the typed grammar without hardcoding domain-specific mathematical concepts:

1. **General-Grammar Relations & Higher-Order Predicates (Priority S)**
   - Extend the `F1` typed term grammar to synthesize binary relations `R : A → A → Prop` (e.g., inductive/recursive orderings, equivalence relations) and higher-order predicates `P : (A → A) → Prop` or `Q : (A → A → A) → Prop`.
   - Test whether reflexivity, symmetry, transitivity, antisymmetry, injectivity, or surjectivity emerge from general typed `Prop`-valued grammars without named templates.
2. **Integrate Template-Free Homomorphism Discovery & Impasse-Driven Structure Operations (Priority S)**
   - Replace the hardcoded template in `engine/infinite_inductive.py` (`discover_cross_type_homomorphisms`) with the general typed cross-type grammar validated in `experiments/run_audit_homomorphism_pilot.py`.
   - Explore whether **morphism composition**, **product structures** (`A × B`), **substructures**, and **quotient structures** can be triggered from proof/discovery impasses rather than dedicated procedures.
3. **Two-Binary-Op Composite Theories (`['b2', 'b2']`) & E-Graph Justification (Priority A)**
   - Extend `discover_multi_op_theorems` and `TheoryBundler` to discover interaction laws between two binary operations (e.g., distributivity / absorption / semiring-like bundles).
   - Once multi-binary-op abstract rewriting becomes CPU-bound, replace `BoundedRewriteEngine` (bounded BFS) with an e-graph (`egg`-style equality saturation) with explicit Lean Core AST proof extraction, benchmarking speedup directly.

---

## Pillar 3 — Track 5 Rigor: Equational Theories Project Integration & Grammar-Class Comparison

- **Problem identified in v3.2**:
  - Comparing `Reality-C` (`0/6`, 95% CI `[0.0%, 45.9%]`) against random finite tables (`46/160`, `28.75%`) confounds carrier finiteness with operator generation (structural recursion vs. uniform random tables) and tests only `7` reference varieties.
- **v4 Experiment Design**:
  1. **Equational Theories Project (ETP) Benchmark**: Map discovered 1-op binary equations against the `4,694`-law implication lattice of Tao et al. (2024) in Lean 4 to position every discovered theory precisely in the known equational landscape.
  2. **Cross-Grammar Comparison (Breaking H0-2)**: Keep the carrier fixed and vary the operator-generation grammar class (e.g., structural recursion vs. combinator/unrestricted lambda-term grammar vs. finite-table sampling) to separate *structural recursion bias* from *carrier finiteness*.
  3. **Scale `Reality-C` Sample Size**: Increase independent infinite-type schemas and 1-op/2-op theories to narrow the Clopper–Pearson confidence interval well below `10%`.

---

## Pillar 4 — Strong External Baselines & Structural Representation Learning

1. **Track 1 External System Comparison**: Benchmark `Reality-C` discovery/proving against established inductive theory explorers (e.g., **QuickSpec / HipSpec / Hipster** on equivalent inductive datatypes) under matched time budgets to quantify what the library-free Lean 4 kernel + cross-type bundling adds.
2. **Track 2 Algorithmic Baseline**: Compare budgeted CEGAR (`C1`/`C2`) against standard $O(n+m)$ BFS + reachability caching + strongly connected component (SCC) decomposition **including full Lean proof-term generation and CLI verification wall time**, clarifying whether invariant reuse yields real end-to-end proof-verification savings even when BFS is allowed.
3. **Track 3 Beyond Hand-Crafted Features (Addressing H0-3)**:
   - v3.2 showed that `LinearOrderGuide` beats `MLP_TaskOrderGuide` on 16-state transfer (`80.97%` vs `79.44%`) over 14-dim hand-crafted features.
   - In v4, test end-to-end structural encoders (e.g., lightweight GNN over the transition graph or Tree-MLP over Core Term ASTs) trained strictly on exogenous Lean outcomes, directly against `LinearOrderGuide` and `StaticHeuristicOrder`.
4. **Developer-Isolated Evaluation Benchmarks**: Evaluate against held-out mathematical tasks/schemas authored independently of the explorer developer to further reduce indirect prior leakage.

---

## Summary Priority Matrix for v4

| Priority | Task | Target Null Hypothesis / Gap |
|---|---|---|
| **P0 (S)** | Total-cost break-even benchmark for unseen infinite transfer | H0-1, H0-6 |
| **P0 (S)** | General-grammar relations (`A → A → Prop`) & template-free homomorphism integration | H0-5, Expressive Ceiling |
| **P1 (A)** | Equational Theories Project (4,694-law) alignment + cross-grammar sensitivity | H0-2, H0-4 |
| **P1 (A)** | 2-binary-op theories (`['b2','b2']`, distributivity) + e-graph proof extraction | Expressive Ceiling |
| **P2 (B)** | Direct comparison vs. QuickSpec/Hipster (Track 1) & BFS+proof-gen (Track 2) | External Baseline Rigor |
| **P2 (B)** | Structural GNN / AST encoder vs. `LinearOrderGuide` under exogenous Lean signal | H0-3 |
