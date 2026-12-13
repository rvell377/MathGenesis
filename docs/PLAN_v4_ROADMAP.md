# Project MathGenesis v3.3 → v4.0 Roadmap & Technical Design

Date: 2026-12-13  
Context: Following the v3.2 external re-review (43 → 64/100 Weak Reject), the infrastructure, 3-state auditor, Ubuntu CI, and 6-null-hypothesis baselines are solid. To move from an arXiv/workshop platform to a top-tier automated mathematical discovery contribution (ITP / CICM / NeurIPS), **v3.3 closes all remaining evaluation gaps, and v4.0 shifts from "law bundling" to genuine autonomous concept invention (observational congruence, invariant maps, relations, and higher-order predicates) on the zero-axiom `Foundation-1` Lean 4.24.0 kernel.**

---

## Positioning Against Related Work (Verified Bibliography)

- **Classical Concept Formation & Inductive Exploration**: HR (Colton, Bundy, & Walsh, IJCAI 1999), IsaCoSy (Johansson et al., JAR 2010), IsaScheme (Montano-Rivas et al., 2012), QuickSpec / HipSpec / Hipster (Claessen, Smallbone, Johansson et al., 2013–2017).
- **Intrinsic-Motivation Self-Play in Dependent Type Theory**: Minimo (*Learning Formal Mathematics From Intrinsic Motivation*, Poesia, Broman, Haber, & Goodman, **NeurIPS 2024 Oral**). Operates on predefined domain axioms (logic, arithmetic, group theory) without inventing new types/operations/abstract structures.
- **Evolutionary Interestingness Learning**: FERMAT / EvoAbstract (*Learning Interestingness in Automated Mathematical Theory Formation*, Tsoukalas, Saha, Thakur, Reguyal, & Chaudhuri, **NeurIPS 2025**, `arXiv:2511.14778`). Uses LLMs to evolve interestingness metrics aligned with human domains (number theory, finite fields).
- **Large-Scale Equational Implication Graph**: The Equational Theories Project (Tao et al., 2024–2025, `arXiv:2512.07087`), resolving all `22,028,942` implication edges among `4,694` magma equations in Lean 4.
- **MathGenesis Niche**: Zero `Mathlib`, zero pretrained LLMs, zero predefined domain axioms, zero intrinsic interestingness proxies—testing what concepts and abstract structures emerge strictly under exogenous proof-budget and compression pressure inside a `prelude`-only Lean 4 kernel.

---

## Phase 1 — v3.2.1 Paper Cleanup & v3.3 Evaluation-Gap Closure

### 1.1 v3.2.1 Immediate Paper & Bibliography Corrections
- [x] **Homomorphism deduplication**: Corrected `34` binary homomorphisms to **`34` proof declarations (`17` distinct `(map, op_src, op_dst)` pairs)** in `docs/PAPER_DRAFT.md`, `README.md`, and `docs/snapshots/audit_v32_2026-12-13/homomorphism_pilot_report.md`.
- [x] **Exact §9 wording & accounting fixes** applied in `docs/PAPER_DRAFT.md`.
- [x] **Verified References**: Updated Tsoukalas et al. (NeurIPS 2025, `arXiv:2511.14778`), Tao et al. (2025, `arXiv:2512.07087`), and Poesia et al. (NeurIPS 2024 Oral).

### Execution Status (Completed 2026-12-14 — All Snapshots in `docs/snapshots/v4_0_2026-12-14/`)
- [x] **Phase 1a (v3.2.1)**: Paper & bibliography corrections complete.
- [x] **Phase 1b (v3.3 S1)**: `experiments/run_v33_equal_budget_transfer.py` complete (`900/900` CLI `PASS`, `E: 15/16` vs `D: 16/16`, `106×` proof compression, break-even $K^* = 61.76$).
- [x] **Phase 1c (v3.3 S2)**: `evaluator/novelty_pareto.py` + `experiments/run_v33_track5_bidirectional.py` complete (4-state bidirectional, `100%` var-set preservation in `Reality-C`, cluster bootstrap, ETP alignment).
- [x] **Phase 2 (v4.0-alpha)**: `engine/concept_invention.py` + `experiments/run_v40_concept_invention.py` + `tests/test_concept_invention.py` complete (`27` concepts, $N_2$ autonomously invented, `61.0%` vs `54.6%` on `443` held-out eqs, `100%` CLI `PASS`).
- [x] **Phase 3 (v4.0-beta)**: `engine/prop_relations.py` + `engine/higher_order_predicates.py` + `experiments/run_v40_prop_and_ishom.py` + `tests/test_v40_prop_and_ishom.py` complete (`5` strict preorders, `12` equivalences, `17` dedup homs, `9` 1-step `IsHom_comp`, `14` `['b2','b2']` laws, `435/435` CLI `PASS`).
- [x] **Phase 4 (v4.0-final)**: `experiments/run_v40_cross_grammar.py`, `experiments/run_v40_track2_bfs_baseline.py`, `experiments/run_v40_track3_multiseed_gnn.py`, `tests/test_v40_baselines.py` complete (`100%` CLI `PASS`).

### 1.2 v3.3 Experiment S1 — Equal-Budget Fixed-Target Comparison for H0-1 (Conditions A–E)
- **Goal**: Resolve the size-cap asymmetry between concrete search (size `<= 5`) and abstract rewriting (size `7–19`) on the `24` unseen transfer theorems from `overnight_v3` R2.
- **Script**: `experiments/run_v33_equal_budget_transfer.py` (new standalone runner, `100%` independent Lean CLI verified).
- **Conditions** (all given the **exact same `24` target propositions** under identical wall-clock and rewrite-node budgets, with unified AST size measurement):
  - `A`: Structural induction only (`T.rec.{0}`)
  - `B`: Structural induction + concrete proved lemmas
  - `C`: Concrete proved lemmas + local rewriting
  - `D`: Abstract theory bundling + concrete axiom instantiation + 1-step transfer
  - `E`: **Concrete proved lemmas + the exact same `BoundedRewriteEngine` used inside `AbstractTheoryProver`**
- **Break-Even Analysis**: Measure cumulative total wall time (formation + instantiation + transfer) across $K \in \{1, 2, 5, 10, 20\}$ unseen types to find break-even $K^*$ (or honestly confirm if `E` beats `D`).

### 1.3 v3.3 Experiment S2 — Track 5 Bidirectional Entailment, Variable-Preservation Bias & ETP Alignment
- **Goal**: Address the re-review §7 critique that $S \models T$ does not imply $T \equiv S$, and that `Semilattice` entails *any* first-order equation preserving the set of variables on both sides.
- **Enhancements to `evaluator/novelty_pareto.py`**:
  1. **4-State Bidirectional Classification** between each reference variety $S$ and discovered theory $T$:
     - `equivalent` ($S \models T$ and $T \models S$)
     - `entailed_by_ref_only` ($S \models T$ and $T \not\models S$)
     - `stronger_than_ref_only` ($T \models S$ and $S \not\models T$)
     - `incomparable` ($S \not\models T$ and $T \not\models S$)
  2. **Variable-Preservation Bias Diagnostics**: Measure the fraction of discovered equations preserving (a) variable set, (b) variable multiset, and (c) variable order, isolating whether `Semilattice` entailment is driven by variable-preserving syntax.
  3. **Binary-Language `Group` Clarification**: In a single binary-operation signature without inverse/identity symbols, group equational identities coincide with semigroup identities; keep `Group` finite models ($C_2, C_3, C_4, V_4$) as counterexample witnesses inside `Semigroup` rather than a separate equational variety, or explicitly label it as a finite-model subclass.
  4. **Cluster / Deduplicated Uncertainty**: Report world-level clustered bootstrap intervals and semantic-duplicate-free counts alongside Clopper–Pearson reference intervals.
  5. **Equational Theories Project (ETP) Integration**: Map discovered 1-op binary equations against the `4,694`-law ETP catalog (`teorth/equational_theories`) to locate exact equivalence classes offline.

---

## Phase 2 — v4.0-alpha: Autonomous Concept Invention via Observational Congruence & Invariant Maps

**Core Thesis**: True mathematical concept formation is not bundling equational laws, but **inventing a new intermediate map, equivalence relation, or quotient structure that compresses many individual equations into 1–2 structural principles and unlocks previously unprovable goals.**

All constructs below are **100% expressible in `Foundation-1` (`used_axioms == []`, zero `Quotient` axiom required)**.

### 2.1 Algorithm (`engine/concept_invention.py`)
Given an inductive type `T` and a grammar-synthesized binary operation `f : T → T → T` (e.g., the case-study op $f(x, y) = c_1^{N_2(x)}(y)$ on `(0, 1, 1)`):
1. **Behavioral Partition Detection**: Evaluate $\mathrm{beh}_f(x) := (f(x, y))_{y \in S}$ over small closed samples $S \subset T$ (and symmetrically for the second argument).
2. **Degeneracy / Compression Trigger**: Trigger concept invention when $|\{\mathrm{beh}_f(x) \mid x \in S\}| \ll |S|$ (non-trivial behavioral collapse).
3. **Invariant Map Synthesis ($\phi$)**: Synthesize the minimal recursive map $\phi : T \to T'$ (or idempotent normalizer $\phi : T \to T$) via `T.rec.{1}` whose kernel matches the behavioral partition:
   $$\mathrm{beh}_f(x_1) = \mathrm{beh}_f(x_2) \iff \phi(x_1) = \phi(x_2).$$
   - Target check on case study `(0, 1, 1)`: autonomously invents $\phi(c_0)=c_0,\; \phi(c_1(x))=\phi(x),\; \phi(c_2(x))=c_1(\phi(x))$ (counting $c_2$ constructors, i.e. $N_2$).
4. **Formalization & Proof in `F1`**:
   - Define observational equivalence `def MG.Rel.Ker_phi (x1 x2 : T) : Prop := MG.F1.Eq (phi x1) (phi x2)`.
   - Prove **Congruence / Factorization**: `∀ x1 x2 y, phi x1 = phi x2 → f x1 y = f x2 y` (or `∀ x y, f (phi x) y = f x y`).
   - Prove **Image Reduction Law**: e.g., `∀ x y, phi (f x y) = phi y` (or homomorphism law `phi (f x y) = g (phi x) (phi y)`).
5. **Exogenous Utility & Compression Metric**:
   - Measure how many previously proved (and previously *unproved*) concrete equations over `f` collapse to short, induction-free derivations from `phi` + its 2 factorization theorems.
   - Report **total library MDL compression** (including the definition + proof cost of `phi`) and **new target solve rate** on held-out complex equations.

---

## Phase 3 — v4.0-beta: General `Prop` Grammars, Higher-Order Predicates & 2-Binary-Op Theories

1. **General Typed `Prop` Relation Grammar (`R : A → A → Prop`)**:
   - Enumerate small `Prop`-valued terms from discovered operations and `F1` connectives (`Eq`, `Exists`, `forall`, `And`, `Or`, `Not`), e.g.:
     - $R_1(x, y) :\equiv \exists z,\; f(x, z) = y$ (autonomously yields $\le$ for addition, $\mid$ for multiplication, reachability for transitions)
     - $R_2(x, y) :\equiv \forall z,\; f(x, z) = f(y, z)$ (behavioral congruence)
   - Automatically test and prove reflexivity, symmetry, transitivity, and antisymmetry via `T.rec.{0}` + `Exists.intro`/`Exists.rec`.
2. **Higher-Order Predicate Abstraction (`IsHom`) & General Morphism Composition**:
   - Replace `discover_cross_type_homomorphisms` in `engine/infinite_inductive.py` with the template-free general grammar (with `(x,y) ↔ (y,x)` canonical deduplication).
   - Abstract the discovered equation shape into a polymorphic predicate:
     `def MG.Pred.IsHom (A B : Sort 1) (f : A→A→A) (g : B→B→B) (h : A→B) : Prop := ∀ x y, h (f x y) = g (h x) (h y)`
   - Prove once in `F1` the general abstract theorem:
     `∀ A B C f g p h k, IsHom A B f g h → IsHom B C g p k → IsHom A C f p (fun x => k (h x))`
     and instantiate it on concrete discovered pairs.
3. **Two-Binary-Op Composite Theories (`['b2', 'b2']`) & E-Graph Proof Extraction**:
   - Discover distributivity / absorption / semiring-like interactions between two binary operations.
   - Introduce e-graph equality saturation (`egg`-style) with explicit Lean Core AST proof extraction once `['b2', 'b2']` rewriting becomes CPU-bound.

---

## Phase 4 — v4.0-final: Grammar-Class Diversity & Strong External Baselines

1. **Cross-Grammar Sensitivity (Beyond Enumeration Order, H0-2)**:
   - Compare structural recursion against alternative operator-generation grammars (e.g., combinator / unrestricted small-program grammars and finite-state transducers) on the same carriers to decouple *structural recursion bias* from *carrier finiteness*.
2. **External System & Algorithmic Baselines**:
   - **Track 1**: Compare against QuickSpec / Hipster-style inductive theory exploration under matched wall-clock budgets.
   - **Track 2**: Compare budgeted CEGAR (`C1`/`C2`) against standard $O(n+m)$ BFS + reachability caching + SCC decomposition **including full Lean proof-term generation and CLI verification wall time**.
   - **Track 3**: Replace 14-dim hand-crafted features with end-to-end structural encoders (GNN on transition graph / Tree-Encoder on Core Term AST) benchmarked against `LinearOrderGuide` across `5–10` training seeds with full train/val learning curves.
3. **Developer-Isolated Held-Out Schemas**: Test against independently authored schemas/benchmarks to minimize indirect prior leakage.

---

## Execution Priority Matrix (for `/goal` Execution)

| Phase | Priority | Deliverable | Key Falsification Target |
|---|---|---|---|
| **Phase 1a (v3.2.1)** | **P0** | Homomorphism `17`-pair fix, §9 wording/accounting fixes, verified bibliography | Audit accuracy & transparency |
| **Phase 1b (v3.3)** | **P0 (S)** | Equal-budget fixed-target Conditions A–E + break-even $K^*$ | **H0-1, H0-6** |
| **Phase 1c (v3.3)** | **P0 (S)** | Track 5 bidirectional entailment (4-state) + variable-preservation bias + ETP mapping | **H0-4**, Semilattice bias |
| **Phase 2 (v4.0-alpha)** | **P0 (S)** | `engine/concept_invention.py`: observational congruence → invariant map $\phi$ → MDL compression | **Core v4 Novelty** (Concept Invention) |
| **Phase 3 (v4.0-beta)** | **P1 (A)** | `R : A→A→Prop` grammar, `IsHom` predicate + general composition theorem, `['b2','b2']` + e-graph | **H0-5**, Expressive Ceiling |
| **Phase 4 (v4.0-final)** | **P2 (B)** | Cross-grammar class study, BFS+proof-gen baseline, Hipster comparison, GNN vs Linear (5–10 seeds) | **H0-2, H0-3**, External Rigor |
