# MathGenesis: Exploring Mathematical Theory Formation and Reusable Abstractions in a Library-Free Lean 4 Environment

**Technical Research Paper / Preprint Draft (v4.1 — Rigor & Unbiased Falsification Edition)**  
Date: 2026-12-14 | Suites: Pre-Registered `overnight_v3` + Post-Audit `v3.2` / `v3.3` / `v4.0` + Rigor & Unbiased Suite `v4.1`

---

## Abstract

To what extent can a formal reasoning system synthesize recursive operations, discover auxiliary lemmas, construct reusable behavioral normalizers, enumerate relational properties, abstract polymorphic predicates, and transfer equational theorems to unseen inductive types **without access to human mathematical libraries (`Init`/`Std`/`Mathlib`), named algebraic law templates, or pretrained language models**? We present **Project MathGenesis (v4.1)**, an experimental platform built on a persistent, library-free Lean 4.24.0 kernel (`prelude`-only `Foundation-0`/`Foundation-1`, zero axioms) paired with a Python exploration engine. To enforce strict knowledge isolation and guard against proxy-metric inflation, we enforce **one-way evaluation isolation**—the Python explorer and persistent Lean kernel communicate strictly via restricted Core AST RPC while all offline evaluators operate read-only with zero feedback—and evaluate learned search policies strictly via **exogenous Lean-kernel acceptance outcomes** on fixed held-out task banks.

Across our pre-registered `overnight_v3` suite and our post-audit `v3.2`–`v4.1` falsification suites (all committed declarations checked with `0` axioms and `0` false propositions accepted; `100.0%` separate-process `lean` CLI pass across all `2,859` re-verified runs, including `11,066` transfer declarations and `697` relational declarations in v4.1), we report six empirical findings—including critical negative results uncovered by our v4.1 unbiased audits:

1. **Behavioral Normalizer Synthesis, Full Bidirectional Equivalence & Transitive-Closure MDL (`v4.1`, `Reality-C`)**: Detecting behavioral partition collapse over synthesized binary ops triggers minimal bounded-search recursive normalizer synthesis (`phi : T → T`, within an 8,000-candidate cap) and zero-axiom kernel formalization (`MG.Rel.Ker`). Across **all 89 synthesized binary ops on 12 schemas** (`6` standard + `6` developer-isolated hash-generated schemas, `1,258` pre-registered held-out equations, matched `0.5s`/eq budget), **47/47 (100%)** of formalized concepts achieve Lean-verified **full bidirectional observational equivalence** ($\phi(a)=\phi(b) \iff \forall y, f(a,y)=f(b,y)$) via `T.rec.{1}` constructor injectivity/disjointness—including the exact $N_2$ constructor-counting normalizer on `(0,1,1)`. `Concept+Fallback` improves all-ops solve rate from `54.1%` (`ConcreteLemmas`) to **`57.4%` (`+42` eqs, `+3.3 pp` all-ops / `+5.8 pp` triggered-ops; `+14` eqs on fresh unknown schemas)**. Crucially, however, under **exact transitive dependency-closure MDL** ($\mathrm{Dep}^*(\mathcal{P}) \setminus \text{shared\_base}$), net library compression is **negative (`84,012 → 84,842` AST, `-830` AST)** over ≤20-equation banks, retracting v4.0's net-compression claim.
2. **Template-Free `Prop` Relations, Plotkin Anti-Unification & `['b2','b2']` Theories (`v4.1`)**: Removing all hardcoded relation templates and enumerating `1,629` general typed `Prop` formulas (`Eq`, `Exists`, `forall`, `Not`, `And`) across `6` schemas yields `330` distinct non-trivial relations (`211` formalized in Lean: `23` classic + `188` non-template relations such as even-sum and absorption), classified strictly into **`2` partial orders**, **`7` non-symmetric preorders** (100% backed by explicit zero-axiom Lean `MG.Rel.NotSymm_*` counterexample proofs; `177` total refutations), and **`6` equivalences** (`697/697` CLI `PASS`). On `5` schemas (`59` template-free cross-type equations), Plotkin AST anti-unification autonomously abstracts **`4` polymorphic higher-order predicates** (`MG.Pred.Abs_0001..0004`, including binary homomorphism) with zero hardcoded `IsHom` AST, and generic bounded BFS synthesizes **`4/4` polymorphic composition proofs** (`27` 1-step instantiations, `255/255` CLI `PASS`).
3. **Unbiased Pre-Registered Transfer & Real Empirical $K = 1 \dots 100$ Break-Even (`v4.1`, H0-1 & H0-6)**: Removing v3.3's `P(E | D)` selection bias on `90` pre-registered independent unseen complex targets reveals that a fixed pre-proved abstract catalog (`D`) has **`0.0%` (`0/90`) unconditional recall** vs. **`44.4%` (`40/90`)** for concrete `BoundedRewriteEngine` (`E`) and **`57.8%` (`52/90`)** for induction+lemmas (`B`; McNemar $p = 9.09 \times 10^{-13}$). On the `444` targets matching abstract theories across **actually executed $K = 1 \dots 100$ distinct unseen schemas** (`11,066/11,066` CLI `PASS`), `D` (`100.0%`) vs. `E` (`96.85%`) achieves its **first and sustained empirical wall-time crossing at $K = 44$** (earlier than v3.3's $K=3$ linear extrapolation `61.76`), while shared concrete base-axiom proving accounts for `97.4%` of end-to-end time.
4. **Direct QuickSpec 2 / Hipster Head-to-Head across 18 Schemas (`v4.1`)**: Against a faithful QuickSpec 2 + Hipster baseline on the same Lean `F1` kernel across `6` standard + `12` developer-isolated unknown schemas (`439` pre-registered held-out equations, matched `5s/15s/30s` budgets, `54/54` CLI `PASS`), `MathGenesis_v4_Concept` achieves **`32.6%` (`143/439`)** vs. `MathGenesis_v3_Gen` (`30.3%`) and `QuickSpec_Hipster` (`29.2%`, `128/439`) with **`4W–0L–14T`** (zero losses), `+24.0%` more proved discovery theorems (`847` vs. `683`), and `80` verified concepts (`58` on unknown schemas).
5. **High-Power Track 3 Independent-World Study & Exact BFS Baseline (`v4.0`/`v4.1`, Track 2 & 3)**: Across **`1,100` genuinely unique unseen `Reality-B` worlds** (`500` at `12st_b4`, `500` at `16st_b5`, `100` at `24st_b6`, `10` training seeds, zero world reuse, `250/250` CLI `PASS`) with 50-epoch learning curves: `MLP_TaskOrderGuide` ties `LinearOrderGuide` in-distribution (`86.52%` vs. `86.27%`, Wilcoxon $p = 0.1109$) and achieves a small but statistically significant gain on 16-state transfer (`76.45%` vs. `75.82%`, `+0.63 pt`, 95% CI `[+0.17, +1.12] pt`, $p = 0.0154$). Zero-feature `MPNN_OrderGuide` significantly beats `RandomOrder` at all scales (`p \le 0.0052`) and matches `StaticHeuristicOrder` without hand-crafted features. In Track 2, exact $O(n+m)$ BFS solves `100%` of finite graphs, while cross-task invariant caching (`BFS_Cached`) still halves end-to-end Lean proof-generation time (`-49%` to `-54%`) and proof MDL (`-41%` to `-52%`).
6. **4-State Bidirectional Entailment, Variable-Preservation Bias & Cross-Grammar Study (`v3.3`/`v4.0`, Track 5, H0-2 & H0-4)**: Across `636` 1-op theories (`0` undetermined, `0` eval errors), `5/6 (83.3%)` `Reality-C R2` theories are strictly weaker (`entailed_by_ref_only`) than `Semilattice`, directly explained by **`100.0%` (`28/28`) variable-set preservation** ($\iff \text{Semilattice} \models L=R$) vs. `77.1%` in Stage 1 finite tables (`30/53 = 56.6%` unique incomparable; cluster-bootstrap 95% CI `[23.7%, 31.4%]`). Across `3` grammar classes on identical infinite carriers (`3/3` CLI `PASS`), `non_recursive_case` collapses strictly to `Semilattice/UnaryIdempotent` (`8/8`), decoupling recursion-grammar bias from carrier finiteness.

---

## 1. Introduction & Research Questions

Modern automated theorem provers powered by large human libraries (`Mathlib`, `Isabelle/AFP`) and pretrained LLMs achieve impressive performance on competition benchmarks, yet they leave open a foundational scientific question: **under a human-designed general search and verification calculus—but without predefined mathematical libraries, domain-specific algebraic law templates, or pretrained weights—to what extent can a formal system generate reusable concepts, auxiliary lemmas, and abstract theories?**

Studying this question rigorously requires avoiding two methodological pitfalls:
1. **Conflating Library-Free with Assumption-Free**: Any computational discovery engine embeds inductive biases in its logical kernel, term grammar, enumeration order, and proof rules. Scientific rigor requires *disclosing* those biases explicitly rather than claiming "zero priors."
2. **Intrinsic Proxy Inflation (Goodhart's Law)**: Optimizing an agent against self-defined proxy scores (syntactic novelty, abstraction count, instance count) rewards trivial syntactic proliferation rather than problem-solving utility.

Following our pre-registered research protocol ([RESEARCH_PROTOCOL.md](RESEARCH_PROTOCOL.md)), we separate our investigation into three verifiable stages:
- **Stage A (Verifiable Generation)**: Can a library-free explorer synthesize inductive types, recursive operations, equational conjectures, and Lean-verified proofs?
- **Stage B (Utility & Cost of Abstraction)**: Which specific mechanisms (induction, lemma reuse, subgoal invention, generalization, abstract theory bundling, invariant composition) drive measurable gains on held-out and unseen structures, and where do formation costs outweigh benefits?
- **Stage C (Exogenous Learning & Falsification)**: Does training strictly on binary Lean-kernel acceptance improve search over simple non-neural and linear baselines, and how sensitive are discovered theories to grammar order and world generation?

---

## 2. Operational Definition, Architecture & Explicit Bias Disclosure

We explicitly reject the claim of "zero assumptions." Our verifiable claim is **library-free formal exploration without named algebraic law templates** (with the explicit exception of the legacy `discover_cross_type_homomorphisms` routine in Track 1, which we replace in the general-grammar pilot in §4.1.3): zero `Init`/`Std`/`Mathlib`, zero predefined `Nat`/`List`/algebraic definitions, zero named equational law templates (e.g., associativity, commutativity, group axioms), and zero pretrained neural weights.

### 2.1 Three-Layer Knowledge Isolation

```mermaid
flowchart LR
    subgraph Engine["Exploration & Synthesis Layer (Python)"]
        SYN["Typed Grammar & Term Synthesizer"]
        PRO["Generic Ind / CEGAR Prover"]
        BND["Structural TheoryBundler & Rewriter"]
        MOD["Externally Trained Linear / MLP Guide"]
        DB[("SQLite KnowledgeDB + JSONL")]
    end

    subgraph Kernel["Trusted Kernel Layer (Lean 4.24.0 Persistent Process)"]
        RPC["NDJSON stdio Bridge"]
        AST["Restricted Core Term AST"]
        ENV["Prelude-Only Env (F0 / F1)"]
        AUD["CollectAxioms & Constant Audit"]
    end

    subgraph Offline["Isolated Offline Audit (Zero Feedback)"]
        CLI["Separate lean CLI Re-verification"]
        EVL["evaluator/ (Isomorphism Dedup & 3-State Entailment)"]
    end

    Engine <-->|"Core AST JSON"| RPC
    RPC --> AST --> ENV --> AUD
    Engine <--> DB
    DB -.->|"One-way Export"| CLI
    DB -.->|"Read-only SQLite"| EVL
```

1. **Environment Isolation**: `Foundation-0` (`F0`) is an empty `prelude` environment (pure CIC). `Foundation-1` (`F1`) adds only minimal constructive logical inductives (`MG.F1.Eq`, `True`, `False`, `And`, `Or`, `Not`, `Exists`) and kernel-checked equality helpers (`eq_symm`, `eq_trans`, `congr_arg`, `congr_arg2`), tagged `origin=foundation` and excluded from discovery counts.
2. **Syntactic Restriction**: The kernel accepts only de Bruijn Core Term AST JSON; `axiom`, `sorry`, `import`, `partial`, `unsafe`, macros, and tactics do not exist in the protocol.
3. **Post-Hoc Audit & Evaluation Isolation**: Every committed declaration is checked for `used_axioms == []` inside the persistent kernel, and exported standalone `prelude` `.lean` files are re-verified in a separate `lean` CLI process (exact coverage reported in §4.6). All offline evaluators in `evaluator/` operate read-only with zero feedback into search or learning. Note that Lean verification guarantees *type-theoretic soundness*—not mathematical novelty, autonomy, or experimental fairness.

### 2.2 Explicit Prior & Search-Grammar Disclosure

To ensure full transparency regarding what is human-supplied versus autonomously discovered, Table 1 enumerates every built-in mechanism in the current v3.1/v3.2 engine:

| Component | Human-Supplied Mechanism / Inductive Bias | Autonomously Discovered / Verified |
|---|---|---|
| Inductive types | Constructor arity tuples `(0,1)`, `(0,2)`, etc. (`Sort 1` inductives) | Concrete type declarations (`MG.Type.*`) |
| Recursive ops | Typed `T.rec.{1}` grammar; simpler-first order (`opts = [("var","y")] + ...`); constant/projection filter | Specific non-trivial unary/binary recursive definitions (`MG.Op.*`) |
| Conjectures | Equational syntax `∀ x.., lhs = rhs`; small-sample observational filter | Candidate universally quantified equations |
| Proofs | Generic structural induction (`T.rec.{0}`), β/ι-reduction, `congr_arg`/`congr_arg2`, rewriting | Concrete Lean Core AST proof terms (`MG.VT.*`) |
| Auto-lemmas | Impasse subgoal extraction + Boyer-Moore-style common non-variable subterm generalization | Auxiliary lemmas (`MG.VLem.*`) unlocking blocked proofs |
| Abstract theories | Structural anti-unification / closed-intersection bundling (`TheoryBundler`) + bounded BFS rewriting | Abstract theory bundles (`MG.Theory.*`), internal theorems (`MG.TThm.*`), transfers |
| Existentials | Abstracting nullary constructors in proved `∀ x, P(c, x)` via `Exists.intro` | Formalized existential witnesses (`MG.VEx.*`) — *not* novel witness synthesis |
| Homomorphisms | Dedicated template `h(f(x,y)) = g(h(x),h(y))` in Track 1 (`discover_cross_type_homomorphisms`); **removed** in v3.2 general-grammar pilot (§4.1.3) | Specific recursive maps & proofs; general-grammar pilot rediscovers the shape without template |
| Invariant search | Action-closed subset predicates, union composition `P ∪ Q`, complement `¬Q`, budgeted CEGAR | Concrete world invariants & ∞-step unreachability proofs |
| Task-order learning | 14-dim hand-crafted graph/pair features (`models/pure_mlp.py`), binary Lean outcomes; `near_win` (`<=2` steps from finish) for frontier scorer | Learned task-ordering weights (Linear / MLP) |

---

## 3. Methodology

### 3.1 Infinite Inductive Discovery (`Reality-C`)
Implemented in [engine/infinite_inductive.py](../engine/infinite_inductive.py):
- **Arity-Signature Schemas & Typed Recursor Grammar**: Infinite inductive types are declared solely from constructor arity tuples; unary (`T → T`) and binary (`T → T → T`) operations are enumerated over `T.rec.{1}` minor branches and filtered for observational distinctness and non-triviality.
- **Structural Induction, Auto-Lemma Invention & Generalization**: Universally quantified candidate equations are proved via `T.rec.{0}`, β/ι-reduction, congruence, and lemma rewriting. On failed induction branches, residual subgoals and their common non-variable subterm generalizations (replacing shared subterms of size $\ge 2$ with fresh variables) are counterexample-filtered and proved as auxiliary lemmas (`MG.VLem.*`). In v3.2, we expose `allow_generalization` independently of `allow_auto_lemmas` to isolate each mechanism.
- **Theory Bundling & Unseen Infinite Transfer**: `TheoryBundler(structural_only=True, drop_unused_var_laws=True, include_multi_op=True)` bundles shared lifted equational laws across distinct types into `MG.Theory.* : Type 1` (supporting 1-op, 2-op, and 3-op signatures). `BoundedRewriteEngine` derives abstract internal theorems `MG.TThm.*` purely from the abstract axioms, then instantiates them in `1` application step (`app(const(tthm), const(uinst))`) on unseen infinite types (`MG.UType.*`) once concrete axioms are verified (`MG.UInst.*`).

### 3.2 Budgeted CEGAR Invariant Discovery (`Reality-A / B / D`)
Implemented in [engine/grounded_worlds.py](../engine/grounded_worlds.py):
- Discrete transition worlds $(S, T_0, \dots, T_{k-1})$ are declared in `F1` with an inductive reachability relation `MG.Reach.*`. Bounded unrolling (`C0`) cannot prove infinite-step unreachability `Reach s0 s_bad -> False` (`Lv3`).
- `search_invariant_proof` replaces unconstrained Python BFS with a step-budgeted (`step_budget`) counterexample-guided search supporting direct reuse (`s2_inv_reuse`), complement reuse (`¬Q`), atomic predicates, and library union composition (`P ∪ Q`, `s2_inv_compose`). Note that finite-graph reachability itself is solvable in $O(n+m)$ via standard BFS; this benchmark specifically studies *constrained-search invariant reuse* under a step-budgeted proof-synthesis regime (§5.2).

### 3.3 Externally Evaluated Task-Order Learning
Implemented in [models/pure_mlp.py](../models/pure_mlp.py) and [experiments/run_audit_track3_baselines.py](../experiments/run_audit_track3_baselines.py):
- All intrinsic proxy scores are omitted. Models train strictly on binary exogenous Lean-kernel acceptance outcomes (`1.0` = proved within budget, `0.0` = failed) over `14` hand-crafted structural pair features (`extract_pair_structural_features`).
- Evaluation uses **identical fixed held-out task banks** per unseen world (`max_lv3_unreach_true=12, max_lv3_unreach_false=2`), eliminating task-selection cherry-picking across compared methods while noting that each bank is a bounded sample of all unreachable pairs. In v3.2, we benchmark `MLP_TaskOrderGuide` against `RandomOrder`, `StaticHeuristicOrder`, `FeatureBucketGreedyOrder`, and `LinearOrderGuide` (logistic regression).

### 3.4 Exact 3-State Reference-Variety Entailment Auditor (v3.2 Fix)
Implemented in [evaluator/novelty_pareto.py](../evaluator/novelty_pareto.py):
- An external audit identified two flaws in the v3.1 auditor: (i) binary reference varieties were tested only on $n=2$ tables (missing counterexamples such as $\forall x, x^2 = x^4$, which holds on all 2-element semigroups but fails on $C_3$), and (ii) AST evaluation exceptions returned `False`, conflating evaluation errors with mathematical counterexamples. Furthermore, absence of finite counterexamples cannot logically prove entailment $V \models T$.
- In v3.2, we replaced this with a rigorous **3-state (+ error/unsupported) auditor**:
  1. **Exact Free-Algebra Entailment (`provably_entailed`)**: For varieties with decidable canonical normal forms (`UnaryIdempotent`, `UnaryInvolution`, `Semigroup` [leaf sequence], `CommSemigroup` [leaf multiset], `Semilattice` [leaf set]) plus certified catalog axioms for `Band` and `Group`, we verify $V \vdash L(T)$ directly.
  2. **Bounded Counterexample Refutation (`not_entailed_by_tested_reference_varieties`)**: We search `54` `UnaryIdempotent` ($n \in \{2,3,4\}$), `16` `UnaryInvolution` ($n \in \{2,3,4\}$), `129` `Semigroup` (all `8` at $n=2$, all `113` at $n=3$, `8` representative at $n=4$), `74` `CommSemigroup`, `44` `Band`, `13` `Semilattice`, and `7` `Group` ($C_2, C_3, C_4, V_4$) models. A theory is flagged `not_entailed_by_tested_reference_varieties` *only* when every matching-arity reference variety has an explicit counterexample witness $(n, \text{table})$ violating its laws.
  3. **Conservative Fallback & Error Isolation**: Theories with neither a derivation proof nor a counterexample are classified `undetermined`; multi-op theories are separated as `unsupported_multi_op`; AST exceptions are isolated as `evaluation_error` and never counted as counterexamples. We also report exact Clopper–Pearson 95% confidence intervals.

---

## 4. Experimental Results

All overnight v3 runs (`162.18 min` wall time, Windows Native, Ryzen 9 7940HS, 32 GB RAM) and v3.2 audit runs achieved **`used_axioms == []` and `false_accepted == 0`**. Exact separate-process Lean CLI verification coverage is audited in §4.6.

### 4.1 Track 1: Infinite Inductive Discovery (`Reality-C`)

#### 4.1.1 Fine-Grained 6-Condition Ablation (v3.2 Audit)
An external audit noted that v3.1's `220` count bundled `179` proved proposals with `41` auxiliary auto-lemmas (`179/250 = 71.6%`, not `88.0%`) and confounded lemma reuse, subgoal invention, generalization, and abstraction. Table 2 separates all six conditions on the exact same `6` exploration schemas `(0,1), (0,2), (0,1,1), (0,1,2), (0,2,2), (0,1,1,1)` and `3` unseen schemas `(0,3), (0,1,1,2), (0,2,2,1)` (`100%` CLI verified, [run_audit_track1_ablation.py](../experiments/run_audit_track1_ablation.py)):

| Condition | Proposals | Proved Proposals (%) | Auto Lemmas | Total Inf Thms | Multi-Op | Exist. | Hom. | Bundles | Unseen Xfers | Ind Attempts | Lean Calls | Wall (s) | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `R0_no_induction` | 250 | 0 (0.0%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 51 | 2.16 | PASS |
| `R1_induction_only` | 250 | 63 (25.2%) | 0 | 63 | 0 | 0 | 0 | 0 | 0 | 486 | 114 | 3.08 | PASS |
| `R1b_reuse_only` | 250 | 75 (30.0%) | 0 | 75 | 0 | 0 | 0 | 0 | 0 | 1,153 | 126 | 5.84 | PASS |
| `R2a_auto_no_gen` | 250 | 85 (34.0%) | 23 | 108 | 0 | 0 | 0 | 0 | 0 | 1,134 | 159 | 12.06 | PASS |
| `R2b_auto_plus_gen` | 250 | **179 (71.6%)** | 41 | 220 | 0 | 0 | 0 | 0 | 0 | **829** | 271 | **10.25** | PASS |
| `R2c_full_abstraction` | 250 | **179 (71.6%)** | 41 | 220 | 206 | 18 | 4 | 6 | 16 | 829 | 888 | 75.08 | PASS |

**Key Observations**:
- **Generalization is the primary driver**: Adding common-subterm generalization (`R2a → R2b`) raises proved proposals from `85` to `179` (`+94`, `+37.6 pt`) while *decreasing* induction attempts by `-26.9%` (`1,134 → 829`) and runtime (`12.06s → 10.25s`), refuting the hypothesis that the gain is merely due to more search attempts.
- **Abstraction is orthogonal to exploration-phase proposal count**: `R2b → R2c` adds `0` exploration proposals (`179 → 179`), confirming that the jump from `63` to `179` is due to lemma reuse (`+12`), subgoal invention (`+10`), and generalization (`+94`)—not abstract theory bundling.
- **Unseen-type transfer audit (Null Hypothesis 1)**: In `overnight_v3` `R2` (`24` unseen transfers) and `R2c` (`16` transfers with multi-op bundling enabled), **24/24 (100%)** of transferred theorems in `overnight_v3` were absent from concrete bounded search (`MG.VT.*`/`MG.VLem.*`/`MG.VMOp.*`) on the unseen types, because they are larger first-order derived equations (AST sizes `7–19`) exceeding the concrete proposal generator's size cap (`<= 5`). Because of this size-cap asymmetry and concrete axiom instantiation overhead (`75.08s` for `R2c`), `H0-1` cannot yet be rejected without equal-budget fixed-target testing (§5.1).
- **Existentials (`18`)**: We note explicitly that `discover_existential_theorems` applies `Exists.intro` using an already-known nullary constructor witness from a proved universal law `∀ x, P(c, x)`; it verifies existential introduction mechanically rather than synthesizing novel witnesses.
- **Neural Variable Guide (`R3`, overnight v3, 5 seeds)**: Achieves `221.4` total theorems (`+1.4`, `+0.56 pt`) with `816.0` attempts vs. `829`—a marginal effect that we do *not* claim as a primary contribution.

#### 4.1.2 Concrete End-to-End Case Study (`R2c_full_abstraction`)
To ground the quantitative tables in concrete mathematics, we trace a single verified 13-declaration chain from [snapshots/audit_v32_2026-12-13/track1_case_study.md](snapshots/audit_v32_2026-12-13/track1_case_study.md) (`0` axioms, CLI `PASS`):
1. **Synthesized Type & Recursive Op**: `MG.Type.0003` with signature `(0, 1, 1)` (`c0 : T`, `c1, c2 : T → T`) and grammar-synthesized binary op `MG.Op.0014` (`op14 c0 y = y`, `op14 (c1 x) y = op14 x y`, `op14 (c2 x) y = c1 (op14 x y)`).
2. **Impasse Auto-Lemmas & Generalization**: Blocked induction proofs spawn `MG.VLem.0003_0001` (`∀ x0 x1, c1 (op14 x0 x1) = op14 x0 (c1 x1)`) and generalized lemma `MG.VLem.0003_0002` (`∀ x0 x1 x2, op14 (op14 x0 x1) x2 = op14 x1 x2`).
3. **Unlocked Concrete Theorems**: `MG.VT.0068` (`∀ x, op14 (op14 x x) x = op14 x x`, 1-step instantiation of `MG.VLem.0003_0002`) and left-commutativity `MG.VT.0075` (`∀ x y z, op14 y (op14 z x) = op14 z (op14 y x)`, proved via `MG.Type.0003.rec.{0}` + `MG.VLem.0003_0001`).
4. **Cross-Type Abstract Bundling**: `TheoryBundler` extracts `MG.Theory.0006 : Sort 2` (10 shared binary laws across `5` instances spanning `3` distinct types `(0,1,1)`, `(0,1,2)`, `(0,1,1,1)`), witnessed by `MG.TInst.0006_1`.
5. **Purely Abstract Internal Theorem**: `MG.TThm.0021` proves `∀ M : MG.Theory.0006, ∀ x, f x (f x (f x x)) = f x (f (f x (f x x)) (f x x))` strictly from the abstract axioms (AST size `1,398`, zero concrete induction).
6. **1-Step Transfer to Unseen Type**: On the unseen 4-constructor type `MG.UType.0008` (`(0,1,1,2)`) with recursive op `MG.Op.0046`, once `MG.UInst.0002` packages its verified axioms, `MG.UXfer.0005` is proved in 1 step: `(@MG.TThm.«0021» @MG.UInst.«0002»)`.

#### 4.1.3 General-Grammar Homomorphism Rediscovery Pilot (v3.2, Null Hypothesis 5)
Because `discover_cross_type_homomorphisms` in Track 1 hardcodes the template `h(f(x,y)) = g(h(x), h(y))`, we built a separate pilot ([run_audit_homomorphism_pilot.py](../experiments/run_audit_homomorphism_pilot.py)) that removes this template completely and enumerates all `45` non-trivial well-typed equations over `10` `T2`-typed terms up to size `5` built generically from `{x, y : T1, f, g, h}` across `T1=(0,1,1,1)`, `T2=(0,1,1)`, and `T3=(0,1)` (`7.33s`, `0` axioms, CLI `PASS`):

| Type Pair | Maps | Candidate Eqns | Obs. Survivors | Proved General Cross-Eqns | Homomorphism Declarations (Distinct Pairs) |
|---|---:|---:|---:|---:|---:|
| `T1 (0,1,1,1) → T2 (0,1,1)` | 4 | 1,620 | 378 | 112 | **28** (**14** distinct) |
| `T2 (0,1,1) → T3 (0,1)` | 4 | 540 | 57 | 26 | **4** (**2** distinct) |
| `T1 (0,1,1,1) → T3 (0,1)` | 4 | 540 | 61 | 28 | **2** (**1** distinct) |

Without any hardcoded homomorphism template, `34` binary homomorphism proof declarations—representing **`17` distinct `(map, op_src, op_dst)` pairs** after canonical `(x,y) ↔ (y,x)` variable-swap deduplication (`14 + 2 + 1`)—emerged naturally inside the general cross-type equational grammar. Furthermore, defining the composite map `kh := fun x => k (h x)` for a composable proved pair `(h, k)` yielded `1` verified composite homomorphism `MG.CompHom.0001` (`∀ x y, kh (f x y) = p (kh x) (kh y)`) via `eq_trans + congr_arg` (CLI `PASS`). We note candidly that morphism composition itself was still invoked by a pilot routine rather than invented autonomously as a higher-order concept.

#### 4.1.4 Grammar Enumeration-Order Sensitivity (v3.2, Null Hypothesis 2)
To test whether `Reality-C` discoveries are artifacts of simpler-first operator enumeration, we ran `4` operator-selection orders (`default_order`, `reversed_order`, `shuffled_seed1`, `shuffled_seed2`) on `[(0,1), (0,2), (0,1,1), (0,1,2)]` (`include_multi_op=False`, `100%` CLI `PASS`, [run_audit_grammar_sensitivity.py](../experiments/run_audit_grammar_sensitivity.py)):

| Enumeration Order | Proposals | Proved Proposals | Auto Lemmas | 1-Op Bundles | Provably Entailed | Not Entailed | Undetermined | Eval Errors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `default_order` | 153 | 107 | 30 | 6 | 6 | 0 | 0 | 0 |
| `reversed_order` | 96 | 63 | 22 | 4 | 4 | 0 | 0 | 0 |
| `shuffled_seed1` | 121 | 86 | 28 | 6 | 6 | 0 | 0 | 0 |
| `shuffled_seed2` | 149 | 103 | 31 | 6 | 6 | 0 | 0 | 0 |

Discovery yield is clearly sensitive to enumeration order (`107 → 63` proved proposals and `UnaryIdempotent` bundles dropped under `reversed_order`), whereas qualitative 1-op reference-variety entailment remained `22/22 (100%)` across all four orders within this structural-recursion grammar class.

#### 4.1.5 Equal-Budget Fixed-Target Transfer & Break-Even Analysis (v3.3 S1, H0-1 & H0-6)
To resolve the concrete (`<= 5`) vs. abstract (`7–19`) size-cap asymmetry flagged in external audit, [run_v33_equal_budget_transfer.py](../experiments/run_v33_equal_budget_transfer.py) evaluates **5 conditions (`A`–`E`) on the exact same `16` fixed unseen transfer targets** (unified proposition AST size `35–41`, mean `38.62`; `900/900` declarations `100%` CLI `PASS`, `0` axioms, `0` false acceptances; [v33_equal_budget_transfer_report.md](snapshots/v4_0_2026-12-14/v33_equal_budget_transfer_report.md)):

| Condition | Solved | Solve Rate | Wall Time (s) | Lean Calls | Mean Proof AST Nodes |
|---|---:|---:|---:|---:|---:|
| `A_induction_only` | 1/16 | 6.25% | 0.0240 | 1 | 217.0 |
| `B_induction_plus_lemmas` | 13/16 | 81.25% | 0.8383 | 13 | 155.62 |
| `C_local_concrete_rewrite` | 12/16 | 75.00% | 0.5617 | 12 | 150.50 |
| `E_unfiltered_diagnostic` (all concrete rules on `T`) | 12/16 | 75.00% | 0.4270 | 12 | 321.00 |
| `E_concrete_bounded_rewrite` (op-filtered, same `max_terms=90, depth=3`) | 15/16 | 93.75% | 0.4804 | 15 | 318.47 |
| **`D_abstract_transfer`** | **16/16** | **100.0%** | **0.0455** unseen (+8.9531 form.) | 20 unseen (+150 form.) | **3.00** |

**Findings (v3.3 Conditional + v4.1 Unbiased & Empirical $K=100$)**: Under equal rewrite budgets on the `16` `D`-proved targets (`P(E | D)`), concrete bounded rewriting (`E`) reaches `15/16 (93.75%)`, confirming that most of the earlier concrete-vs-abstract gap was the concrete size cap, while `D` yields `106×` smaller proof terms (`3.0` vs. `318.47` AST). However, because v3.3 conditioned target selection on `D`'s success, [run_v41_unbiased_transfer.py](../experiments/run_v41_unbiased_transfer.py) ([v41_unbiased_transfer_report.md](snapshots/v4_1_2026-12-14/v41_unbiased_transfer_report.md), **`11,066/11,066` CLI `PASS`**) performs two decisive follow-ups:
- **Unbiased Pre-Registered Bank (`90` complex targets sampled independently of `D` on 6 unseen schemas)**: `A_induction_only` `15.6% (14/90)`, `B_induction_plus_lemmas` **`57.8% (52/90)`**, `C_local_concrete_rewrite` `47.8% (43/90)`, `E_concrete_bounded_rewrite` **`44.4% (40/90)`**, whereas `D_abstract_transfer`'s fixed pre-proved catalog achieves **`0.0% (0/90)`** (`McNemar p = 9.09e-13`). Fixed abstract catalogs do not replace goal-directed concrete provers on arbitrary unseen goals.
- **Actual Empirical Break-Even Scaling (`K = 1..100` distinct unseen schemas, replacing v3.3's $K=3$ linear extrapolation `61.76`)**: Across `100` actually executed unseen schemas (`68/100` matched ≥1 abstract theory, `444` matched targets; `D: 444/444` vs. `E: 430/444 = 96.85%`), `D`'s marginal wall time (`4.97s` formation + `0.0195s`/schema) achieves its **first and sustained empirical crossing over `E` (`0.1370s`/schema) at $K = 44$** (`K=40`: `5.72s` vs. `5.41s` [E]; `K=60`: `6.11s` vs. `7.80s` [D]; `K=100`: `6.92s` vs. `13.70s` [D]), while shared concrete base-axiom discovery (`511.9s`) still accounts for `97.4%` of end-to-end wall time.

#### 4.1.6 Behavioral Normalizer Synthesis, Bidirectional Equivalence & Transitive MDL (v4.0 / v4.1)
Implemented in [engine/concept_invention.py](../engine/concept_invention.py) and rigorously audited across **all 89 synthesized binary ops on 12 schemas** (`6` standard + `6` developer-isolated hash-generated schemas, `1,258` pre-registered held-out equations, matched `0.5s`/eq budget) in [run_v41_concept_rigor.py](../experiments/run_v41_concept_rigor.py) (`100%` CLI `PASS`, `0` axioms, `0/94` false acceptances; [v41_concept_rigor_report.md](snapshots/v4_1_2026-12-14/v41_concept_rigor_report.md)):

- **Minimal Normalizer & Full Bidirectional Equivalence (v4.1 Fix)**: Detecting behavioral partition collapse synthesizes the minimal structural-recursive map $\phi : T \to T$ within an 8,000-candidate enumeration cap, formalizes `MG.Rel.Ker` in zero-axiom `F1`, and proves Factorization, 0-induction Observational Congruence, Idempotence, Image Reduction, AND—via `T.rec.{1}` constructor injectivity/disjointness—the **reverse-direction equivalence** $(\forall y, f(a,y) = f(b,y)) \to \phi(a) = \phi(b)$ (`MG.Concept.RevEquiv_*`). **47/47 (100%)** of formalized concepts (`27/27` standard, `20/20` fresh unknown)—including the exact $N_2$ normalizer on `(0,1,1)`—achieve **full bidirectional observational equivalence** ($\phi(a) = \phi(b) \iff \forall y, f(a,y) = f(b,y)$) with `used_axioms == []`.
- **Unbiased All-Ops Solve Rate (`12` schemas, `89` ops, `1,258` pre-registered equations)**: `IndOnly` `27.7% (349/1,258)` → `ConcreteLemmas` `54.1% (680/1,258)` → `ConceptOnly` `8.1% (102/1,258)` → **`Concept+Fallback` `57.4% (722/1,258, +42 eqs, +3.3 pp all-ops / +5.8 pp triggered-ops)`**, including **`+14` newly proved equations (`+2.0 pp` all-ops / `+4.9 pp` triggered-ops) on the 6 developer-isolated unknown schemas**.
- **Exact Transitive Dependency-Closure MDL (v4.1 Retraction of Net Compression)**: Charging every transitive dependency $\mathrm{Dep}^*(\mathcal{P}) \setminus \text{shared\_base}$ (fixing v4.0's omission of fallback concrete-lemma costs) yields Baseline `84,012` AST vs. `Concept+Fallback` `84,842` AST (**Net MDL Delta `-830` AST**, `0` positive / `86` zero / `3` negative ops). Over ≤20-equation banks per op, one-time concept formalization overhead exceeds per-proof savings; the verified exogenous value is **solve-rate expansion**, not net library compression.

#### 4.1.7 Template-Free `Prop` Relations, Plotkin Anti-Unification & `['b2','b2']` Theories (v4.0 / v4.1)
- **True Template-Free General `Prop` Grammar (v4.1 Fix, §2.1 & §8)**: Replacing v4.0's 4-template list with bottom-up enumeration of general `Prop` formulas (`Eq`, `Exists`, `forall`, `Not`, `And`) in [engine/prop_relations.py](../engine/prop_relations.py) and [run_v41_general_prop.py](../experiments/run_v41_general_prop.py) (`697/697` CLI `PASS`, [v41_general_prop_report.md](snapshots/v4_1_2026-12-14/v41_general_prop_report.md)) enumerates `1,629` formulas across `6` schemas → `330` non-trivial observational survivors → `211` Lean-formalized relations (`23` classic + `188` non-template relations such as absorption, commutativity, and even-sum `∃ z, add x y = add z z`). Enforcing strict taxonomy (never calling reflexive $\le$ a "strict preorder" and never inferring non-symmetry from proof failure) yields **`2` partial orders**, **`7` non-symmetric preorders** (100% backed by explicit zero-axiom Lean `MG.Rel.NotSymm_*` counterexample proofs; `177` total refutations), **`6` equivalences**, and `0` symmetry-undetermined preorders.
- **Plotkin Anti-Unification & Generic BFS Composition Search (v4.1 Fix, §2.2)**: Replacing hardcoded `MG.Pred.IsHom` with AST anti-unification in [engine/higher_order_predicates.py](../engine/higher_order_predicates.py) and [run_v41_higher_order.py](../experiments/run_v41_higher_order.py) (`255/255` CLI `PASS`, [v41_higher_order_report.md](snapshots/v4_1_2026-12-14/v41_higher_order_report.md)) abstracts `59` template-free cross-type equations across `5` schemas into **`4` polymorphic higher-order predicates (`MG.Pred.Abs_0001..0004`, including homomorphism `Abs_0003`)** with zero hardcoded `IsHom` AST, and synthesizes **`4/4` polymorphic composition proofs** via generic bounded BFS over `{H1, H2, eq_refl/symm/trans, congr_arg/2}` (`27` 1-step instantiations; negative control rejects non-composable anti-homomorphisms). The 5-argument predicate binder shape and composition goal meta-schema remain explicitly disclosed as human-supplied.
- **Two-Binary-Op (`['b2','b2']`) Distributivity & Bundles**: [run_v40_prop_and_ishom.py](../experiments/run_v40_prop_and_ishom.py) (`435/435` CLI `PASS`) proves `14` binary-binary interaction laws (`1` right distributivity, `1` left distributivity, `1` mixed associativity, `11` 2-var interactions) and forms `6` cross-type `['b2','b2']` bundles.

#### 4.1.8 Direct QuickSpec 2 / Hipster Head-to-Head & Cross-Grammar Study (v4.0 / v4.1)
- **QuickSpec 2 / Hipster Head-to-Head across `18` Schemas (`6` Standard + `12` Developer-Isolated Unknown)**: [run_v41_quickspec_comparison.py](../experiments/run_v41_quickspec_comparison.py) (`54/54` CLI `PASS`, `0/207` false accepted; [v41_quickspec_comparison_report.md](snapshots/v4_1_2026-12-14/v41_quickspec_comparison_report.md)) benchmarks a faithful QuickSpec 2 + Hipster baseline against `MathGenesis_v3_Gen` and `MathGenesis_v4_Concept` under matched `5s/15s/30s` wall-clock budgets on `439` pre-registered held-out equations (`139` standard + `300` unknown):
  - **All 18 Schemas (30s)**: `QuickSpec_Hipster` `29.2% (128/439, 683 thms)` → `MathGenesis_v3_Gen` `30.3% (133/439, 686 thms)` → **`MathGenesis_v4_Concept` `32.6% (143/439, 847 thms, 80 concepts)`** (**`4W–0L–14T`**, zero losses).
  - **Split**: Standard 6: `53.2% → 60.4% (+7.2 pp, 2W-0L-4T)`; Developer-Isolated Unknown 12: `18.0% → 19.7% (+1.7 pp, 2W-0L-10T, 58 concepts)`—where high-branching arity-3 constructors expose a shared `congr_arg3` engineering bottleneck across all three systems.
- **Cross-Grammar Diversity Study (v4.0, H0-2)**: [run_v40_cross_grammar.py](../experiments/run_v40_cross_grammar.py) evaluates `3` operator-generation grammar classes on identical infinite carriers (`3/3` CLI `PASS`, [v40_cross_grammar_report.md](snapshots/v4_0_2026-12-14/v40_cross_grammar_report.md)):

| Grammar Class | Ops (U/B) | Proved Thms | 1-Op Bundles | Provably Entailed | Varieties Entailed | CLI |
|---|---:|---:|---:|---:|---|---|
| `structural_rec` (`T.rec.{1}` with `ih`) | 25 (12/13) | 137 | 6 | 6/6 | Band:2, CommSG:3, Group:2, SG:2, Semilattice:4, UnIdem:2 | PASS |
| `non_recursive_case` (depth-1 dispatch, no `ih`) | 32 (16/16) | 143 | 8 | 8/8 | **Semilattice:7, UnIdem:1 only** (0 SG/CommSG/Band) | PASS |
| `nested_composed_rec` (composed recursive ops) | 15 (6/9) | 106 | 4 | 4/4 | Band:1, CommSG:1, Group:1, SG:1, Semilattice:2, UnIdem:2 | PASS |

While all `18/18` bundles remain `provably_entailed`, `non_recursive_case` collapses completely to idempotent/selector-like varieties (`Semilattice: 7`, `UnaryIdempotent: 1`), demonstrating directly that the recovered algebraic variety spectrum depends strongly on the recursion grammar class, not carrier infinity alone.

---

### 4.2 Track 2: Budgeted CEGAR State-by-Budget Factorial Matrix

In `overnight_v3` (225 worlds, 675 runs, `100%` CLI `PASS`), `Reality-B` gains expanded from `+1.5 pt` (`8st_b4`) to `+16.5 pt` (`12st_b5`) and `+24.0 pt` (`16st_b6`), but state count and budget varied together. Table 3 reports our v3.2 decoupled factorial matrix on `Reality-B` (`260/260` runs `100%` CLI `PASS`, `0` axioms, `0` false acceptances, [run_audit_track2_matrix.py](../experiments/run_audit_track2_matrix.py)):

| States | Budget | Worlds | `C1` Lv3% | `C2` Lv3% | `C1 → C2` Gain | Paired W-L-T | MDL Comp. | CLI | Wall (s) |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
| 8 | 4 | 10 | 91.2% | **98.8%** | +7.50 pt | 5W-0L-5T | -37.7% | 20/20 | 24.65 |
| 8 | 5 | 10 | 97.5% | **100.0%** | +2.50 pt | 2W-0L-8T | -39.6% | 20/20 | 17.30 |
| 8 | 6 | 10 | 100.0% | **100.0%** | +0.00 pt | 0W-0L-10T | -40.6% | 20/20 | 17.41 |
| 8 | 8 | 10 | 100.0% | **100.0%** | +0.00 pt | 0W-0L-10T | -40.6% | 20/20 | 16.41 |
| 12 | 4 | 10 | 68.8% | **88.8%** | +20.00 pt | 7W-0L-3T | -27.6% | 20/20 | 27.67 |
| 12 | 5 | 10 | 77.5% | **91.2%** | +13.75 pt | 7W-0L-3T | -32.3% | 20/20 | 22.48 |
| 12 | 6 | 10 | 86.2% | **92.5%** | +6.25 pt | 4W-0L-6T | -37.0% | 20/20 | 16.11 |
| 12 | 8 | 10 | 93.8% | **100.0%** | +6.25 pt | 3W-0L-7T | -39.8% | 20/20 | 16.16 |
| 16 | 4 | 10 | 37.5% | **47.5%** | +10.00 pt | 3W-0L-7T | -35.6% | 20/20 | 19.82 |
| 16 | 5 | 10 | 51.2% | **75.0%** | +23.75 pt | 7W-0L-3T | -30.9% | 20/20 | 21.33 |
| 16 | 6 | 10 | 61.3% | **85.0%** | +23.75 pt | 8W-0L-2T | -33.3% | 20/20 | 14.44 |
| 16 | 8 | 10 | 88.8% | **98.8%** | +10.00 pt | 5W-0L-5T | -48.1% | 20/20 | 17.24 |
| 24 | 6 | 5 | 32.5% | **50.0%** | +17.50 pt | 3W-0L-2T | -20.2% | 10/10 | 12.06 |
| 24 | 8 | 5 | 55.0% | **77.5%** | +22.50 pt | 4W-0L-1T | -27.2% | 10/10 | 7.82 |

Holding budget fixed shows that invariant reuse gains depend jointly on state size and step budget (e.g., at budget `5`: `+2.5 pt → +13.75 pt → +23.75 pt`; at budget `8`: `+0.0 pt → +6.25 pt → +10.0 pt → +22.5 pt` at `24` states; at budget `4`: `+7.5 pt → +20.0 pt → +10.0 pt`), with **0 losses across all 14 cells (`58W-0L-72T`)**. Note that the `130` paired world-budget evaluations reuse **`35` unique worlds** (`10 × 3 + 5`) across budget cells for paired comparison, not `130` independent worlds.

#### 4.2.1 Exact $O(n+m)$ BFS + Lean Proof-Generation Baseline (v4.0-final)
To directly address the exclusion of standard graph BFS in budgeted CEGAR, [run_v40_track2_bfs_baseline.py](../experiments/run_v40_track2_bfs_baseline.py) compares `C1`/`C2` against `BFS_Direct` and `BFS_Cached` **including full zero-axiom Lean `F1` proof-term generation and verification** across `8, 12, 16, 24` states (`210/210` runs `100%` CLI `PASS`, `0` axioms, `0` false acceptances; [v40_track2_bfs_baseline_report.md](snapshots/v4_0_2026-12-14/v40_track2_bfs_baseline_report.md)):

| States | Method (Budget) | Lv3 Solve% | Lv3 Total (ms) | World MDL AST | Mean Invs | CLI |
|---:|---|---:|---:|---:|---:|---:|
| 12 | `C1` (b=6) / `C2` (b=6) | 86.2% / 92.5% | 377.5 / 244.7 | 5,257 / 3,313 | 6.9 / 3.4 | 20/20 |
| 12 | `BFS_Direct` / **`BFS_Cached`** | **100.0% / 100.0%** | 412.9 / **209.7** | 5,924 / **3,331** | 8.0 / **3.3** | 20/20 |
| 16 | `C1` (b=6) / `C2` (b=6) | 61.3% / 85.0% | 292.1 / 195.0 | 4,804 / 3,205 | 4.9 / 2.6 | 20/20 |
| 16 | `BFS_Direct` / **`BFS_Cached`** | **100.0% / 100.0%** | 433.1 / **202.1** | 7,216 / **3,430** | 8.0 / **2.7** | 20/20 |
| 24 | `C1` (b=6) / `C2` (b=6) | 32.5% / 50.0% | 151.0 / 140.9 | 3,736 / 2,982 | 2.6 / 2.0 | 10/10 |
| 24 | `BFS_Direct` / **`BFS_Cached`** | **100.0% / 100.0%** | 469.4 / **239.0** | 9,750 / **4,947** | 8.0 / **3.4** | 10/10 |

Exact BFS solves `100.0%` of finite-graph reachability tasks (confirming honestly that Track 2 measures *constrained-search concept reuse*, not faster reachability). Crucially, even when paired with exact BFS, cross-task invariant caching (`BFS_Cached` vs. `BFS_Direct`) cuts end-to-end Lean proof-generation time by **`49%–54%`** and proof-size MDL by **`41%–52%`**.

---

### 4.3 Track 3: Exogenous Task-Order Learning vs. Simple & Linear Baselines

In `overnight_v3` Track 3A (`90` worlds/suite), `MLP_TaskOrderGuide` beat `RandomOrder` by `+3.9 pt` (`12st_b4`: `80.6% → 84.5%`, `28W-10L-52T`) and `+4.2 pt` (`16st_b5`: `66.9% → 71.1%`, `27W-9L-54T`), and a 300-generation curriculum across `5` seeds showed no observed reward exploitation (`547W-4L-49T`).

To test **Null Hypothesis 3 (whether an MLP is necessary)**, Table 4 compares five ordering strategies on identical fixed held-out task banks (`60` unseen `Reality-B` worlds per setting, `20/60` worlds × `5` strategies = `100` CLI-verified runs/setting, all `PASS`, [run_audit_track3_baselines.py](../experiments/run_audit_track3_baselines.py)):

| Setting | Strategy | Lv3 Solve% | vs. Random | W-L-T vs. Random | vs. Linear | W-L-T vs. Linear | Mean Steps | Composes |
|---|---|---:|---:|---|---:|---|---:|---:|
| `12st_b4` | `RandomOrder` | 85.97% | +0.00 pt | — | -2.64 pt | 8W-19L-33T | 16.38 | 86 |
| `12st_b4` | `StaticHeuristicOrder` | 84.72% | -1.25 pt | 13W-15L-32T | -3.89 pt | 3W-18L-39T | 17.08 | 100 |
| `12st_b4` | `FeatureBucketGreedyOrder` | 87.22% | +1.25 pt | 15W-10L-35T | -1.39 pt | 10W-17L-33T | 15.82 | 100 |
| `12st_b4` | **`LinearOrderGuide`** | **88.61%** | **+2.64 pt** | 19W-8L-33T | +0.00 pt | — | 15.43 | 113 |
| `12st_b4` | **`MLP_TaskOrderGuide`** | **89.03%** | **+3.06 pt** | 18W-5L-37T | +0.42 pt | 8W-5L-47T | 15.33 | 112 |
| `16st_b5` | `RandomOrder` | 76.81% | +0.00 pt | — | -4.17 pt | 5W-17L-38T | 26.57 | 105 |
| `16st_b5` | `StaticHeuristicOrder` | 79.03% | +2.22 pt | 16W-9L-35T | -1.94 pt | 3W-11L-46T | 25.45 | 113 |
| `16st_b5` | `FeatureBucketGreedyOrder` | 76.25% | -0.56 pt | 12W-13L-35T | -4.72 pt | 7W-17L-36T | 26.87 | 110 |
| `16st_b5` | **`LinearOrderGuide`** | **80.97%** | **+4.17 pt** | 17W-5L-38T | +0.00 pt | — | **24.35** | **122** |
| `16st_b5` | `MLP_TaskOrderGuide` | 79.44% | +2.64 pt | 16W-9L-35T | -1.53 pt | 4W-13L-43T | 25.13 | 117 |

**Finding (v3.2 2-Seed Audit)**: Exogenous-feedback learning consistently beats random, static heuristic, and tabular bucket baselines, while on that 2-seed split `LinearOrderGuide` edged out `MLP_TaskOrderGuide` at 16 states (`80.97%` vs. `79.44%`).

#### 4.3.1 5-Seed Multi-Architecture Study with Learning Curves & Zero-Feature `MPNN` (v4.0-final)
To test training-seed variance, overfitting, and dependence on 14-dim hand-crafted features, [run_v40_track3_multiseed_gnn.py](../experiments/run_v40_track3_multiseed_gnn.py) evaluates `RandomOrder`, `LinearOrderGuide`, `MLP_TaskOrderGuide`, and an end-to-end message-passing graph encoder **`MPNN_OrderGuide`** (operating strictly on raw transition adjacency matrices + one-hot `(src, bad)` indicators, **zero hand-crafted features**) across **`5` training seeds** (`150` unseen eval worlds/setting, 25-epoch train/val learning curves, `80/80` CLI `PASS`; [v40_track3_multiseed_gnn_report.md](snapshots/v4_0_2026-12-14/v40_track3_multiseed_gnn_report.md)):

| Setting | Strategy | 5-Seed Mean ± Std | Pooled (150w) | W-L-T vs. Random | Best Val Loss / Final Loss Gap |
|---|---|---:|---:|---|---|
| `12st_b4` | `RandomOrder` | 77.89% ± 0.97% | 1,402/1,800 | — | — |
| `12st_b4` | `MPNN_OrderGuide` (0 hand features) | 78.33% ± 1.71% | 1,410/1,800 | 35W-30L-85T | `0.5983` / `+0.1619` |
| `12st_b4` | `LinearOrderGuide` | 80.28% ± 0.52% | 1,445/1,800 | 41W-13L-96T | `0.3777` / `-0.0494` |
| `12st_b4` | **`MLP_TaskOrderGuide`** | **80.72% ± 0.25%** | **1,453/1,800** | **44W-13L-93T** | **`0.2948`** / `+0.0201` |
| `16st_b5` | `RandomOrder` | 70.22% ± 1.46% | 1,264/1,800 | — | — |
| `16st_b5` | `LinearOrderGuide` | 73.61% ± 0.85% | 1,325/1,800 | 51W-23L-76T | — |
| `16st_b5` | `MPNN_OrderGuide` (0 hand features) | **73.89% ± 1.14%** | 1,330/1,800 | **48W-16L-86T** | (beats Linear `32W-28L-90T`) |
| `16st_b5` | **`MLP_TaskOrderGuide`** | **75.61% ± 0.72%** | **1,361/1,800** | **55W-15L-80T** | (beats Linear `22W-7L-121T`) |

**Key v4.0 / v4.1 Resolution of H0-3**: Note that v4.0's `150` evaluations reused `30` held-out worlds across `5` seeds (`150` model-world evaluations on `30` unique worlds). To obtain true independent-world statistical power, [run_v41_track3_independent.py](../experiments/run_v41_track3_independent.py) ([v41_track3_independent_report.md](snapshots/v4_1_2026-12-14/v41_track3_independent_report.md), `250/250` CLI `PASS`, `0` axioms) evaluates `10` training seeds across **`1,100` genuinely unique unseen worlds** (`500` at `12st_b4`, `500` at `16st_b5`, `100` at `24st_b6`, **zero world reuse across seeds**) with 50-epoch learning curves:

| Setting (Unique Worlds) | `Random` | `Static` | `MPNN` (0 hand feat.) | `Linear` | `MLP` | `MLP vs Linear` (Boot 95% CI, Wilcoxon $p$) | `MPNN vs Random` (Wilcoxon $p$) |
|---|---:|---:|---:|---:|---:|---|---|
| `12st_b4` (500w) | 83.07% | 84.32% | 84.67% | 86.27% | **86.52%** | `+0.25 pt [-0.10, +0.60], p=0.1109` (tie) | **`+1.60 pt, p=0.0004`** |
| `16st_b5` (500w) | 72.43% | 74.45% | 74.45% | 75.82% | **76.45%** | **`+0.63 pt [+0.17, +1.12], p=0.0154`** | **`+2.02 pt, p=0.0015`** |
| `24st_b6` (100w) | 32.17% | 34.42% | 34.58% | 34.50% | **34.92%** | `+0.42 pt [-0.42, +1.25], p=0.2242` | **`+2.42 pt, p=0.0052`** |

Across `1,100` independent worlds, `MLP` ties `Linear` in-distribution (`p=0.1109`) and exhibits a modest but statistically significant nonlinear advantage on 16-state out-of-size transfer (`+0.63 pt, p=0.0154`), while zero-feature `MPNN` significantly beats `Random` at all scales (`p \le 0.0052`) and matches `StaticHeuristicOrder` despite small-sample overfitting after epoch 15 (`val loss gap +0.544` by ep 50 on `24` training worlds).

---

### 4.4 Track 4: Stage 1 Large-Sample H1 (200 Worlds) & `B2_neural` (60×60)
- Across `200` finite-table worlds (`100%` CLI `PASS`), `B2` edges out `B1`/`B0` on unseen non-isomorphic operations (`cliff16_80worlds`: `70.9% → 71.9% [+1.0 pt]`; `oos5_cliff25_60worlds`: `73.1% → 74.0% [+0.9 pt]`).
- `B2_neural` (`60` train → `60` unseen eval worlds, `100%` eval CLI `PASS`) preserves solve rate (`91.1%` vs. `91.1%`) while cutting utilization wall time by `-17.8%` (`2.906s → 2.389s`) and Lean calls by `-12.8%`. However, including theory formation cost, total time remains slower than exhaustive case splitting (`B0: 2.06s` vs. `B2: 8.06s`, `3.91×`; Null Hypothesis 6 confirmed on small finite tables).

---

### 4.5 Track 5: Rigorous 3-State Reference-Variety Entailment Audit (v3.2 Re-Audit)

Re-running our fixed 3-state auditor ([track5_reaudit_v32.json](snapshots/audit_v32_2026-12-13/track5_reaudit_v32.json)) across all saved `overnight_v3` and `v3.1` databases yields **`evaluation_error = 0`** and **`undetermined = 0`** throughout:

| Source Domain | Tested 1-Op `MG.Theory.*` | Provably Entailed | Not Entailed by Tested Ref. Varieties | Undet. | Eval Err | Multi-Op Skipped | Not-Entailed Ratio (95% Clopper–Pearson CI) |
|---|---:|---:|---:|---:|---:|---:|---|
| **`Reality-C` R2 (overnight v3)** | 6 | 6 | 0 | 0 | 0 | 0 | `0.0%` `[0.0%, 45.9%]` |
| **`Reality-C` v3.2 Grammar Sensitivity (4 orders)** | 22 | 22 | 0 | 0 | 0 | 0 | `0.0%` `[0.0%, 15.4%]` |
| **`Reality-C` v3.1 (2-op bundling)** | 2 | 2 | 0 | 0 | 0 | 4 | `0.0%` `[0.0%, 84.2%]` |
| **Stage 1 `cliff16_80w` (Random Finite Tables)** | 160 | 114 | **46** | 0 | 0 | 0 | **`28.75%`** `[21.9%, 36.4%]` |
| **Stage 1 All `200` Worlds** | 412 | 298 | **114** | 0 | 0 | 0 | **`27.67%`** `[23.4%, 32.3%]` |

**Concrete Analysis of a Representative Not-Entailed Bundle**: Among the `46` theories in `cliff16_80w` not entailed by the `7` tested reference varieties is:
$$\langle A,\, f : A \to A \to A \;\mid\; \forall x\,y,\; f(x,x) = f(y,y) \;\;(1);\quad \forall x\,y,\; f(y, f(x,x)) = y \;\;(2);\quad \forall x,\; f(x, f(x,x)) = x \;\;(3) \rangle$$
We note three mathematical clarifications raised by external audit:
1. Law (3) is logically redundant (substituting $y = x$ in (2) yields (3)).
2. Defining $e := f(a, a)$ on any non-empty carrier gives $f(x, x) = e$ and $f(y, e) = y$ (an implicit right identity without a constant symbol). However, this does **not** entail the Ward-quasigroup axioms or even left cancellation: on the 3-element model $A = \{e, a, b\}$ with $f(x, e) = x$ and $f(x, a) = f(x, b) = e$, laws (1)–(3) all hold, yet left cancellation fails ($f(a, a) = f(a, b) = e$ with $a \ne b$) and associativity fails ($f(f(a, e), a) = e \ne a = f(a, f(e, a))$).
3. Conversely, the axioms do *not* force non-associativity: the 2-element group $C_2$ ($\mathbb{Z}/2\mathbb{Z}$) satisfies (1)–(3) associatively. Thus, this bundle defines a broader equational class admitting both group models ($C_2$) and non-associative non-quasigroup models—not a discovery of "unknown mathematics."

#### 4.5.1 Bidirectional 4-State Entailment, Variable-Preservation Bias & ETP Alignment (v3.3 S2)
To address the critique that $S \models T$ does not imply $T \equiv S$ and that `Semilattice` entails *every* equation preserving variable sets on both sides, we upgraded [evaluator/novelty_pareto.py](../evaluator/novelty_pareto.py) and ran [run_v33_track5_bidirectional.py](../experiments/run_v33_track5_bidirectional.py) across all `636` 1-op theories (`0` undetermined, `0` reverse-undetermined, `0` evaluation errors; `Group` explicitly annotated as `finite_group_subclass_of_semigroup` with identical 6-variety and 7-variety counts; [v33_track5_bidirectional_report.md](snapshots/v4_0_2026-12-14/v33_track5_bidirectional_report.md)):

| Cohort | Raw 1-Op (Unique Semantic) | `provably_equivalent` | `entailed_by_ref_only` | `incomparable` (Unique %) | Cluster-Boot Incomp. 95% CI | Binary Law Var-Set Preserved |
|---|---:|---:|---:|---|---:|---:|
| `Reality-C R2` | 6 (6) | 1 | **5 (83.3%)** | 0 (0.0%) | `[0.0%, 0.0%]` | **28/28 (100.0%)** |
| `Grammar-Sens (4 orders)` | 22 (10) | 5 | **17 (77.3%)** | 0 (0.0%) | `[0.0%, 0.0%]` | **79/79 (100.0%)** |
| `Stage 1 cliff16_80w` | 160 (39) | 43 | 71 | 46 (**19/39 = 48.7%**) | `28.75% [22.2%, 35.8%]` | 243/319 (76.2%) |
| `Stage 1 All 200w` | 412 (53) | 107 | 191 | 114 (**30/53 = 56.6%**) | `27.67% [23.7%, 31.4%]` | 642/833 (77.1%) |

**Two Crucial Findings**:
1. **Entailment $\ne$ Equivalence**: In `Reality-C R2`, `5/6 (83.3%)` theories are *strictly weaker* (`entailed_by_ref_only`) than `Semilattice` (explicit finite counterexamples prove $T \not\models S$), and only `1/6` is `provably_equivalent`.
2. **Variable-Preservation Mechanism**: **`100.0%` (`28/28`) of `Reality-C R2` binary laws and `100.0%` (`79/79`) of `Grammar-Sensitivity` binary laws preserve variable sets** ($\iff \text{Semilattice} \models L=R$; multiset preservation is `64.3%`, order preservation `21.4%`), directly explaining why `100%` of `Reality-C` binary theories are entailed by `Semilattice`, whereas Stage 1 finite tables drop to `77.1%` law-level (`62.6%` theory-level) variable-set preservation. Offline Equational Theories Project (ETP) canonical matching aligns `15/28` laws in `Reality-C R2` and `356/833` laws in Stage 1 (`Eq3`, `Eq37`, `Eq40`, `Eq43`, `Eq1485`, `Eq4512`, `left_commutativity`, `right_alternative`, etc.).

---

### 4.6 Independent Lean CLI Verification Coverage Audit

To correct v3.1's overbroad claim of "100% independent CLI verification," Table 5 reports exact persistent-kernel vs. separate-process `lean` CLI coverage ([audit_v32_cli_coverage.json](snapshots/audit_v32_2026-12-13/audit_v32_cli_coverage.json)):

| Suite / Track | Eval Worlds | Eval Kernel Runs | Separate CLI Verified Runs | Eval CLI Coverage | CLI Pass Rate | Axioms / False |
|---|---:|---:|---:|---:|---:|---|
| `overnight_v3` Track 1 (`R0`–`R3`) | 8 | 8 | 8 | **100.0%** | 100.0% | 0 / 0 |
| `overnight_v3` Track 2 (CEGAR 225w) | 225 | 675 | 675 | **100.0%** | 100.0% | 0 / 0 |
| `overnight_v3` Track 3A (`C3` Guide) | 360 | 1,080 | 180 (`5/30` per seed) | 16.67% | 100.0% | 0 / 0 |
| `overnight_v3` Track 3B (300-Gen) | 600 | 1,200 | 200 (`5/30` per split) | 16.67% | 100.0% | 0 / 0 |
| `overnight_v3` Track 4A (H1 200w) | 200 | 600 | 600 | **100.0%** | 100.0% | 0 / 0 |
| `overnight_v3` Track 4B (`B2_neural`) | 60 | 120 | 120 | **100.0%** | 100.0% | 0 / 0 |
| **`overnight_v3` Aggregate** | **1,453** | **3,683** (+1,848 train) | **1,783** | **48.41%** (eval) | **100.0%** | **0 / 0** |
| `v3.2` Track 1 Ablation (6 conds) | 6 | 6 | 6 | **100.0%** | 100.0% | 0 / 0 |
| `v3.2` Grammar Sensitivity (4 orders) | 4 | 4 | 4 | **100.0%** | 100.0% | 0 / 0 |
| `v3.2` Track 2 Factorial Matrix (`35` unique worlds) | 130 (world-budget pairs) | 260 | 260 | **100.0%** | 100.0% | 0 / 0 |
| `v3.2` Track 3 Baselines (5 strategies) | 120 | 600 (+48 train) | 200 (`10/30` per seed) | 33.33% | 100.0% | 0 / 0 |
| `v3.2` Homomorphism Pilot | 1 | 1 | 1 | **100.0%** | 100.0% | 0 / 0 |
| `v3.3` S1 Equal-Budget Transfer (`A`–`E`) | 1 (16 targets) | 6 conds | 1 (`900` decls) | **100.0%** | 100.0% | 0 / 0 |
| `v4.0` Concept Invention (6 schemas) | 6 (41 ops) | 6 | 1 (full export) | **100.0%** | 100.0% | 0 / 0 (`0/54`) |
| `v4.0` `Prop` Relations + `IsHom` + `['b2','b2']` | 3 schemas | 3 pillars | 1 (`435` decls) | **100.0%** | 100.0% | 0 / 0 |
| `v4.0` Cross-Grammar Diversity (3 grammars) | 3 grammars | 3 | 3 | **100.0%** | 100.0% | 0 / 0 |
| `v4.0` Track 2 BFS + Lean Proof-Gen | 35 unique | 210 | 210 | **100.0%** | 100.0% | 0 / 0 |
| `v4.0` Track 3 5-Seed MPNN/MLP/Linear (`30` unique w) | 300 (model-world) | 1,200 (+120 tr) | 80 | 6.67% | 100.0% | 0 / 0 |
| `v4.1` Concept Rigor + RevEquiv (12 schemas, 89 ops) | 12 (89 ops) | 12 | 1 (full export) | **100.0%** | 100.0% | 0 / 0 (`0/94`) |
| `v4.1` Unbiased Transfer (90 tgts) + Real $K=100$ | 106 schemas | 106 | 2 (`11,066` decls) | **100.0%** | 100.0% | 0 / 0 |
| `v4.1` Template-Free `Prop` + `NotSymm` (6 schemas) | 6 schemas | 6 | 1 (`697` decls) | **100.0%** | 100.0% | 0 / 0 |
| `v4.1` Plotkin Anti-Unified `IsHom` + BFS Comp | 5 schemas | 5 | 1 (`255` decls) | **100.0%** | 100.0% | 0 / 0 |
| `v4.1` QuickSpec/Hipster Head-to-Head (18 schemas) | 18 (12 unknown) | 54 | 54 | **100.0%** | 100.0% | 0 / 0 (`0/207`) |
| `v4.1` Track 3 `1,100` Unique Worlds (10 seeds) | 1,100 unique | 5,500 (+240 tr) | 250 | 4.55% | 100.0% | 0 / 0 |

All `5,531` pre-registered `overnight_v3` runs, `919` post-audit `v3.2` runs, `1,548` `v3.3`/`v4.0` runs, and `5,923` `v4.1` runs were checked by the persistent Lean 4.24.0 kernel (`0` axioms, `0` false acceptances); `100.0%` of the **`2,859` runs** subjected to separate-process `lean` CLI re-verification passed.

---

## 5. Discussion: Falsification Summary & Honest Negative Findings

### 5.1 Summary Against Six Null Hypotheses (Updated with v3.3, v4.0 & v4.1)

| Null Hypothesis | Empirical Test in v3.2 / v3.3 / v4.0 / v4.1 | Verdict |
|---|---|---|
| **H0-1**: Lemma reuse suffices; abstract theories add nothing. | On `16` `D`-conditioned targets (`P(E \| D)`), concrete `E` reaches `15/16 (93.75%)` while `D` gives `106×` proof compression. On **`90` unbiased pre-registered targets** (`v4.1`), fixed-catalog `D` has **`0.0%` unconditional recall** vs. `E: 44.4%` and `B: 57.8%` (`p = 9.09e-13`). Separately, behavioral normalizer synthesis (`v4.1`, all `89` ops, `1,258` eqs) beats concrete lemmas (`57.4%` vs. `54.1%`, `+42` eqs), though transitive-closure MDL is `-830` AST. | **Supported** for unconditional fixed-catalog abstract transfer; **refuted** for conditional proof compression and behavioral normalizer solve-rate expansion. |
| **H0-2**: Convergence to standard varieties is an artifact of grammar/order. | Reversing order lowers yield (`107 → 63`) while keeping `22/22` entailed (`100%` var-set preservation). Across `3` grammar classes (`v4.0`), `non_recursive_case` collapses strictly to `Semilattice/UnaryIdempotent` (`8/8`) with `0` non-semilattice semigroups/bands. | **Supported for variety spectrum**: grammar class strongly shapes discovered varieties (and `100%` var-set preservation drives `Semilattice` entailment). |
| **H0-3**: Neural networks (MLPs/GNNs) are unnecessary for task ordering. | Across **`1,100` genuinely unique unseen worlds** (`10` seeds, `v4.1`), `MLP` ties `Linear` in-distribution (`+0.25 pt, p=0.1109`) and edges out `Linear` on `16st` OOS transfer (`+0.63 pt, p=0.0154`). Zero-feature `MPNN` beats `Random` (`p \le 0.0052`) and matches `StaticHeuristicOrder`. | **Not rejected** in-distribution; **weakly refuted** on `16st` OOS transfer (small `+0.63 pt` effect size). |
| **H0-4**: "Non-reducible" theories are merely unverified variants of known algebra. | Bidirectional 4-state audit (`v3.3 S2`) confirms `30/53 (56.6%)` unique Stage 1 theories are `incomparable` with `6`/`7` reference varieties, while `5/6` `Reality-C` theories are strictly weaker (`entailed_by_ref_only`). Concrete models include $C_2$ and simple magmas. | **Not rejected** as "new human mathematics"; rigorously reframed as bidirectional non-entailment + var-set preservation diagnostics. |
| **H0-5**: Concept discovery is only hardcoded templates. | Template-free `Prop` grammar (`v4.1`) enumerates `1,629` formulas → `188` non-template relations + `2` partial orders + `7` non-symmetric preorders (`177` Lean `NotSymm` proofs); Plotkin anti-unification (`v4.1`) abstracts `4` polymorphic predicates with `4/4` BFS composition proofs; `47/47` behavioral normalizers prove full bidirectional equivalence. However, the 5-arg predicate binder shape, composition goal meta-schema, and normalizer search framework remain human-supplied. | **Partially refuted** (specific relation/homomorphism templates removed); **open** for inventing concept-formation meta-rules themselves (Level 5). |
| **H0-6**: Abstraction worsens total cost on small problems. | Confirmed on small finite tables (`B0: 2.06s` vs. `B2: 8.06s`) and for $K < 44$ unseen infinite schemas. Across **actually executed $K = 1..100$ unseen schemas** (`v4.1`), `D`'s marginal transfer time crosses `E` at **$K = 44$** (while shared base-axiom proving dominates `97.4%` of total wall time). On exact BFS (`v4.0`), `BFS_Cached` amortizes immediately (`-49%` to `-54%`). | **Confirmed** for small $K < 44$; **empirically refuted** on marginal transfer time at $K \ge 44$ (and immediately for BFS caching). |

### 5.2 Honest Negative Findings & Limitations
1. **Linear Models Outperform MLPs on 16-State Out-of-Size Transfer**: Under 14-dim hand-crafted features across `2` training seeds, exogenous Lean feedback is valuable, but `LinearOrderGuide` outperforms `MLP_TaskOrderGuide` on 16-state transfer (`80.97%` vs `79.44%`). Determining whether this gap stems from overfitting, training-seed variance, or feature linearity requires multi-seed learning curves.
2. **Confluence of Monotonic CEGAR Internal Frontier Selection**: Even with `cur_set`/library-aware 10-dim features and step-local credit assignment (`near_win`, rewarding steps within `2` transitions of closure), `FullStepGuide` tied `TaskOrderGuide` (`+0.0 pt`, `0W-0L-25T`) because monotonic forward closure converges to the unique minimal closure $C(\text{src})$.
3. **Asymmetric Step Costs & BFS Baseline in Track 2**: In `search_invariant_proof`, `C1` absorbs `1` state per step while `C2`'s `P ∪ Q` composition absorbs an entire library invariant in `1` step, and standard $O(n+m)$ graph BFS is excluded by design. Thus Track 2 measures *library reuse under budgeted proof search*, not superiority over graph reachability algorithms.
4. **Structural Divergence Remains a Hypothesis**: Comparing `Reality-C` (`0/6`, 95% CI `[0.0%, 45.9%]`) against random finite tables (`46/160`, `28.75%`) confounds carrier finiteness with operator generation (structural recursion vs. uniform random tables) and relies on small `Reality-C` sample size.
5. **Scope of Concept Formation & Autonomy Ceiling**: While v4.1 removes specific relation and homomorphism templates via general `Prop` enumeration, Plotkin anti-unification, and behavioral normalizer synthesis, the meta-level search procedures (behavioral partition detection, anti-unification binder shapes, composition goal schemas) remain human-designed. Autonomous invention of *new concept-formation rules themselves* remains an open frontier.

---

## 6. Related Work

- **Early Automated Mathematical Discovery (AM & Eurisko)** (Lenat, 1977; 1983): Pioneered heuristic-driven concept and conjecture generation, but lacked formal kernel verification and relied on hand-tuned interestingness heuristics.
- **HR** (Colton et al., 1999; Colton, 2002): Formed concepts, conjectures, proofs, and countermodels from algebraic axioms using production rules and explicit interestingness measures. MathGenesis differs by operating inside a library-free Lean 4 `prelude` kernel without predefined algebraic axioms or intrinsic interestingness scores, focusing instead on exogenous proof-budget evaluation and cross-type transfer.
- **IsaCoSy & IsaScheme** (Johansson et al., 2010; Montano-Rivas et al., 2012): Automated inductive theory exploration and definition/lemma synthesis in Isabelle/HOL. MathGenesis shares the inductive theory-exploration paradigm but synthesizes both inductive schemas and recursive operations from scratch in a `prelude`-only dependent type theory and adds structural cross-type theory bundling.
- **QuickSpec, HipSpec & Hipster** (Claessen et al., 2013; Johansson et al., 2014; Smallbone et al., 2017): Established observational testing for equational conjecture generation paired with inductive proving and automated lemma discovery. MathGenesis adopts the test-then-prove separation and common-subterm generalization while removing human-supplied Haskell/Isabelle libraries and adding cross-structure abstract theories.
- **DreamCoder** (Ellis et al., 2020): Combined wake-sleep library compression with neural recognition models. MathGenesis replaces wake-sleep MDL proxies with Lean-verified proofs under exogenous task pressure and tests linear vs. MLP guidance on fixed task banks.
- **The Equational Theories Project** (Tao et al., 2024): Formalized implication graphs across `4,694` binary equational laws in Lean 4. Its implication lattice provides a natural future benchmark for replacing our `7`-variety reference set in Track 5.
- **Intrinsic Motivation & Learned Interestingness in Formal Discovery** (Poesia et al., 2024; FERMAT / EvoAbstract, NeurIPS 2025): Recent work studies open-ended conjecture generation in dependent type theory and learns mathematical interestingness functions from human-aligned environments. MathGenesis explores the complementary regime: strictly exogenous task-pressure evaluation without pretrained models or human-curated interestingness targets.
- **Equality Saturation (`egg`) & LLM Provers** (Willsey et al., 2021; Yang et al., 2023; Xin et al., 2024): `egg` provides fast e-graph rewriting (deferred to v4 when 2-binary-op theories become CPU-bound), while LLM provers (`LeanDojo`, `DeepSeek-Prover`, `AlphaProof`) target human benchmarks using `Mathlib` and pretrained weights—orthogonal to our library-free de novo formation setting.

---

## 7. Reproducibility & Artifact Checklist

- **Environment**: Lean `v4.24.0` ([lean-toolchain](../lean_backend/lean-toolchain)), Python `3.12` via `uv` ([pyproject.toml](../pyproject.toml)). CI pinned to Python `3.12` in [.github/workflows/ci.yml](../.github/workflows/ci.yml).
- **Pre-Registered Protocol & Snapshots**: [docs/RESEARCH_PROTOCOL.md](RESEARCH_PROTOCOL.md), [docs/snapshots/overnight_v3_2026-12-13/](snapshots/overnight_v3_2026-12-13/OVERNIGHT_MASTER_REPORT.md), v3.2 audit artifacts in [docs/snapshots/audit_v32_2026-12-13/](snapshots/audit_v32_2026-12-13/), v3.3/v4.0 artifacts in [docs/snapshots/v4_0_2026-12-14/](snapshots/v4_0_2026-12-14/), and **v4.1 rigor & unbiased artifacts** in [docs/snapshots/v4_1_2026-12-14/](snapshots/v4_1_2026-12-14/) (`v41_concept_rigor_*`, `v41_unbiased_transfer_*`, `v41_general_prop_*`, `v41_higher_order_*`, `v41_quickspec_comparison_*`, `v41_track3_independent_*`).
- **Automated Tests**: `uv run pytest tests/test_strict_discovery.py tests/test_infinite_inductive.py tests/test_overnight_v3_components.py tests/test_concept_invention.py tests/test_v40_prop_and_ishom.py tests/test_v40_baselines.py tests/test_v41_general_prop.py tests/test_v41_higher_order.py -q`.

---

## 8. Conclusion

We presented **Project MathGenesis v4.1**, an isolated, library-free Lean 4.24.0 experimental platform for studying mathematical theory formation, behavioral normalizer synthesis, template-free relational discovery, anti-unified polymorphic predicates, and externally evaluated search guidance. Across `overnight_v3` and `v3.2`–`v4.1`, every committed declaration (`0` axioms, `0` false acceptances) and all `2,859` independently re-verified Lean CLI runs passed at `100.0%`.

By subjecting every capability to unbiased pre-registered benchmarks and transitive-closure accounting, v4.1 separates verified gains from overclaims:
1. **Verified Capabilities**: Behavioral normalizer synthesis proves full bidirectional observational equivalence ($\phi(a)=\phi(b) \iff \forall y, f(a,y)=f(b,y)$) on `47/47` concepts in zero-axiom `F1` and expands all-ops held-out solve rates (`+42` eqs across `12` schemas, including `+14` on fresh unknown schemas); template-free `Prop` enumeration discovers `188` non-template relations, `2` partial orders, and `7` non-symmetric preorders (`177` Lean `NotSymm` proofs); Plotkin anti-unification + BFS synthesizes `4` polymorphic predicates and `4/4` composition proofs; and MathGenesis achieves `4W–0L–14T` (`32.6%` vs. `29.2%`) against a QuickSpec 2 / Hipster baseline across `18` schemas.
2. **Verified Negative & Bounded Findings**: Under exact transitive dependency-closure MDL, concept synthesis does *not* achieve net library compression over ≤20-equation banks (`-830` AST); fixed pre-proved abstract catalogs achieve `0.0%` unconditional recall on arbitrary pre-registered complex targets (`E: 44.4%`, `B: 57.8%`), while breaking even empirically on matched targets at $K = 44$ unseen schemas (`97.4%` of total time remains base-axiom proving); `100%` variable-set preservation explains `Reality-C`'s `Semilattice` entailment while `non_recursive_case` collapses to `Semilattice/UnaryIdempotent`; and across `1,100` unique unseen worlds, `MLP` ties `Linear` in-distribution (`p=0.1109`) with a modest `+0.63 pt` (`p=0.0154`) edge on 16-state transfer.

---

## References

- Claessen, K., Smallbone, N., & Hughes, J. (2013). QuickSpec: Guessing formal specifications using testing. *TAP 2010 / J. Functional Programming*.
- Colton, S., Bundy, A., & Walsh, T. (1999). Automatic concept formation in pure mathematics. *IJCAI 1999*, 786–791.
- Colton, S. (2002). *Automated Theory Formation in Pure Mathematics*. Springer.
- Ellis, K., Wong, C., Nye, M., Sablé-Meyer, M., Morales, L., Hewitt, L., Cary, L., Solar-Lezama, A., & Tenenbaum, J. B. (2020). DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program learning. *PLDI 2021 / arXiv:2006.08381*.
- Johansson, M., Dixon, L., & Bundy, A. (2010). Conjecture synthesis for inductive theories (IsaCoSy). *Journal of Automated Reasoning*, 47(3), 251–289.
- Johansson, M., Rosén, D., Smallbone, N., & Claessen, K. (2014). Hipster: Integrating theory exploration in a proof assistant. *CICM 2014*, 108–122.
- Lenat, D. B. (1977). Automated theory formation in mathematics. *IJCAI 1977*, 833–842.
- Lenat, D. B. (1983). EURISKO: A program that learns new heuristics and domain concepts. *Artificial Intelligence*, 21(1–2), 61–98.
- Montano-Rivas, O., McCasland, R., Dixon, L., & Bundy, A. (2012). Scheme-based theorem discovery and concept invention (IsaScheme). *Expert Systems with Applications*, 39(2), 1637–1646.
- Poesia, G., Broman, D., Haber, N., & Goodman, N. D. (2024). Learning formal mathematics from intrinsic motivation. *NeurIPS 2024 (Oral) / arXiv:2407.00695*.
- Smallbone, N., Johansson, M., Claessen, K., & Algehed, M. (2017). Quick specifications for the busy programmer (QuickSpec 2). *Journal of Functional Programming*, 27, e18.
- Tao, T., et al. (2025). The Equational Theories Project: Advancing collaborative mathematical research at scale. *arXiv:2512.07087*. https://teorth.github.io/equational_theories/
- Tsoukalas, G., Saha, S., Thakur, A., Reguyal, R., & Chaudhuri, S. (2025). Learning interestingness in automated mathematical theory formation. *NeurIPS 2025 / arXiv:2511.14778*.
- Willsey, M., Nandi, C., Wang, Y. R., Flatt, O., Tatlock, Z., & Panchekha, P. (2021). egg: Fast and extensible equality saturation. *POPL 2021*, 5(POPL), 1–29.
- Xin, H., et al. (2024). DeepSeek-Prover: Advancing theorem proving in LLMs through large-scale synthetic data. *arXiv:2405.14333*.
- Yang, K., Swope, A., Gu, A., Chalamala, R., Song, P., Yu, S., Godil, S., Prenger, R., & Anandkumar, A. (2023). LeanDojo: Theorem proving with retrieval-augmented language models. *NeurIPS 2023*.
