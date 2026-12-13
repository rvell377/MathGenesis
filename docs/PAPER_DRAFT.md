# MathGenesis: Autonomous Algebraic Theory Formation and Cross-Structure Transfer in a Library-Free Lean 4 Environment

**Technical Research Paper / Preprint Draft (v3.2 — Major Revision)**  
Date: 2026-12-13 | Base Suite: `v3.1` + Audit Revision Suite `v3.2`

---

## Abstract

Can a formal reasoning system synthesize recursive operations, discover auxiliary lemmas, bundle shared equational laws into abstract theories, and transfer derived theorems to unseen inductive types without access to human mathematical libraries (`Init`/`Std`/`Mathlib`), predefined algebraic law templates, or pretrained language models? We present **Project MathGenesis**, an experimental framework built on a persistent, library-free Lean 4.24.0 kernel (`prelude`-only `Foundation-0`/`Foundation-1`, zero axioms) paired with a Python exploration engine. To enforce strict knowledge isolation and guard against intrinsic proxy-metric inflation, we separate exploration, kernel verification, and offline evaluation into three non-communicating layers and evaluate learned search policies strictly via **exogenous Lean-kernel acceptance outcomes** on fixed held-out task banks.

Across our pre-registered 5-track overnight suite (`162.2 min`, `5,531` persistent-kernel runs with `0` axioms and `0` false propositions accepted; `1,783/3,683` evaluation runs [`48.4%`] re-verified in a separate `lean` CLI process at `100.0%` pass rate) and a targeted v3.2 audit suite (`6` fine-grained ablation conditions, `260` factorial matrix runs, `600` baseline runs, `4` grammar-order sensitivity runs, and a general-grammar homomorphism pilot—all `0` axioms, `0` false acceptances, and `100%` CLI pass on re-verified runs), we report five empirical findings alongside six falsification checks:

1. **Fine-Grained Inductive Discovery & Generalization (`Reality-C`)**: Over `250` fixed observational equational proposals across `6` infinite inductive schemas, structural induction alone (`R1`) proves `63/250` (`25.2%`); adding lemma reuse (`R1b`) reaches `75/250` (`30.0%`); adding impasse-driven subgoal lemmas without generalization (`R2a`) reaches `85/250` (`34.0%`, plus `23` auxiliary lemmas); adding common-subterm generalization (`R2b`) jumps to **`179/250` (`71.6%`, plus `41` auxiliary lemmas, `220` total)** while *reducing* induction attempts (`1,134 → 829`, `-26.9%`) and runtime (`12.06s → 10.25s`). Cross-type abstract bundling (`R2c`) does *not* increase exploration-phase proposal solve rate (`179 → 179`), but transfers `16–24` derived higher-order theorems in `1` proof step to completely unseen infinite inductive types (where `24/24` transferred theorems in `overnight_v3` were absent from concrete bounded search, given concrete axiom instantiation on the unseen type).
2. **State-by-Budget Factorial CEGAR Scaling (`Reality-B`)**: Holding step budget fixed in a `14`-cell factorial matrix (`{8, 12, 16} × {4, 5, 6, 8}` plus `24 × {6, 8}`, `260/260` CLI-verified), invariant reuse and union composition (`P ∪ Q`, `C2` vs. `C1`) improves solve rates with `0` world-level losses across all cells (`58W-0L-72T`), scaling at fixed budget `5` from `+2.5 pt` (`8st`) to `+13.75 pt` (`12st`) and `+23.75 pt` (`16st`), and reaching `+22.5 pt` at `24st` (budget `8`) with `20.2%–48.1%` library MDL compression.
3. **Exogenous Learning vs. Linear & Heuristic Baselines**: On identical fixed held-out task banks (`60` unseen `Reality-B` worlds per setting), exogenous-feedback learning outperforms `RandomOrder` (`+2.64` to `+4.17 pt`), `StaticHeuristicOrder`, and `FeatureBucketGreedyOrder`. Crucially, however, **a simple linear logistic model (`LinearOrderGuide`) matches `MLP_TaskOrderGuide` at 12 states (`88.61%` vs. `89.03%`) and outperforms it on out-of-size 16-state transfer (`80.97%` vs. `79.44%`, `13W-4L-43T`)**—indicating that exogenous Lean feedback over structural features drives the gain, not neural depth.
4. **3-State Reference-Variety Entailment Audit**: Using an exact free-algebra normal-form entailment checker paired with finite counterexample search over `n ∈ {2, 3, 4}` models of `7` reference varieties (`129` semigroups, `74` commutative semigroups, `44` bands, `13` semilattices, `7` groups, `54` unary idempotents, `16` involutions; `0` evaluation errors, `0` undetermined), `6/6` 1-op theories in `Reality-C` R2 (`0/6` not entailed; exact Clopper–Pearson 95% CI `[0.0%, 45.9%]`) and `22/22` across `4` enumeration orders are `provably_entailed`, whereas `46/160` (`28.75%`, 95% CI `[21.9%, 36.4%]`) in Stage 1 `cliff16_80w` and `114/412` (`27.67%`, 95% CI `[23.4%, 32.3%]`) across all `200` finite-table worlds are `not_entailed_by_tested_reference_varieties`. Because both sample size and operator-generation mechanisms differ, we treat structural divergence as an **open research hypothesis**, not proof of new mathematics.
5. **General-Grammar Homomorphism Pilot & Honest Negative Findings**: Removing the hardcoded homomorphism template and enumerating general typed cross-type equations autonomously rediscovers `34` binary homomorphisms across `3` infinite types plus `1` verified composite homomorphism (`100%` CLI pass). We also explicitly document negative results: formation-cost non-amortization on small finite tables (`B0: 2.06s` vs. `B2: 8.06s`), confluence of monotonic CEGAR frontier ordering (`+0.0 pt`), superiority of linear models over MLPs on 16-state transfer, and enumeration-order sensitivity of discovery yield (`107 → 63` proved proposals when reversed).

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

We explicitly reject the claim of "zero assumptions." Our verifiable claim is **library-free and law-template-free formal exploration**: zero `Init`/`Std`/`Mathlib`, zero predefined `Nat`/`List`/algebraic definitions, zero named equational law templates (e.g., associativity, commutativity, group axioms), and zero pretrained neural weights.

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
- **Unseen-type transfer audit (Null Hypothesis 1)**: In `overnight_v3` `R2` (`24` unseen transfers) and `R2c` (`16` transfers with multi-op bundling enabled), **24/24 (100%)** of transferred theorems in `overnight_v3` were absent from concrete bounded search (`MG.VT.*`/`MG.VLem.*`/`MG.VMOp.*`) on the unseen types, because they are higher-order derived equations (AST sizes `7–19`) exceeding the concrete proposal generator's size cap. However, instantiating `MG.UInst.*` still requires proving the concrete axioms on the unseen type first, so total end-to-end runtime cost (`75.08s` for `R2c`) includes bundling and concrete verification overhead.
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

| Type Pair | Maps | Candidate Eqns | Obs. Survivors | Proved General Cross-Eqns | Autonomously Rediscovered Homomorphisms |
|---|---:|---:|---:|---:|---:|
| `T1 (0,1,1,1) → T2 (0,1,1)` | 4 | 1,620 | 378 | 112 | **28** |
| `T2 (0,1,1) → T3 (0,1)` | 4 | 540 | 57 | 26 | **4** |
| `T1 (0,1,1,1) → T3 (0,1)` | 4 | 540 | 61 | 28 | **2** |

Without any hardcoded homomorphism template, `34` binary homomorphism theorems emerged naturally inside the general cross-type equational grammar. Furthermore, defining the composite map `kh := fun x => k (h x)` for a composable proved pair `(h, k)` yielded `1` verified composite homomorphism `MG.CompHom.0001` (`∀ x y, kh (f x y) = p (kh x) (kh y)`) via `eq_trans + congr_arg` (CLI `PASS`). We note candidly that morphism composition itself was still invoked by a pilot routine rather than invented autonomously as a higher-order concept.

#### 4.1.4 Grammar Enumeration-Order Sensitivity (v3.2, Null Hypothesis 2)
To test whether `Reality-C` discoveries are artifacts of simpler-first operator enumeration, we ran `4` operator-selection orders (`default_order`, `reversed_order`, `shuffled_seed1`, `shuffled_seed2`) on `[(0,1), (0,2), (0,1,1), (0,1,2)]` (`include_multi_op=False`, `100%` CLI `PASS`, [run_audit_grammar_sensitivity.py](../experiments/run_audit_grammar_sensitivity.py)):

| Enumeration Order | Proposals | Proved Proposals | Auto Lemmas | 1-Op Bundles | Provably Entailed | Not Entailed | Undetermined | Eval Errors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `default_order` | 153 | 107 | 30 | 6 | 6 | 0 | 0 | 0 |
| `reversed_order` | 96 | 63 | 22 | 4 | 4 | 0 | 0 | 0 |
| `shuffled_seed1` | 121 | 86 | 28 | 6 | 6 | 0 | 0 | 0 |
| `shuffled_seed2` | 149 | 103 | 31 | 6 | 6 | 0 | 0 | 0 |

Discovery yield is clearly sensitive to enumeration order (`107 → 63` proved proposals and `UnaryIdempotent` bundles dropped under `reversed_order`), whereas qualitative 1-op reference-variety entailment remained `22/22 (100%)` across all four orders within this structural-recursion grammar class.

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

Holding budget fixed confirms genuine state-size scaling (e.g., at budget `5`: `+2.5 pt → +13.75 pt → +23.75 pt`; at budget `8`: `+0.0 pt → +6.25 pt → +10.0 pt → +22.5 pt` at `24` states), with **0 losses across all 14 cells (`58W-0L-72T`)**.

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

**Finding**: Exogenous-feedback learning consistently beats random, static heuristic, and tabular bucket baselines, but **Null Hypothesis 3 is NOT rejected**: a linear logistic model matches the MLP at 12 states and *beats* the MLP on out-of-size 16-state generalization (`+1.53 pt`, `13W-4L-43T`).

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
| `v3.2` Track 2 Factorial Matrix | 130 | 260 | 260 | **100.0%** | 100.0% | 0 / 0 |
| `v3.2` Track 3 Baselines (5 strategies) | 120 | 600 | 200 (`10/30` per seed) | 33.33% | 100.0% | 0 / 0 |
| `v3.2` Homomorphism Pilot | 1 | 1 | 1 | **100.0%** | 100.0% | 0 / 0 |

All `5,531` `overnight_v3` runs and `871` `v3.2` runs were checked by the persistent Lean 4.24.0 kernel (`0` axioms, `0` false acceptances); `100.0%` of the `2,254` runs subjected to separate-process `lean` CLI re-verification passed.

---

## 5. Discussion: Falsification Summary & Honest Negative Findings

### 5.1 Summary Against Six Null Hypotheses

| Null Hypothesis | Empirical Test in v3.2 | Verdict |
|---|---|---|
| **H0-1**: Lemma reuse suffices; abstract theories add nothing. | `R2b → R2c` adds `0` exploration proposals (`179 → 179`), but `24/24` unseen transfers in `overnight_v3` are higher-order equations absent from concrete search (given axiom instantiation). | **Partially supported** on exploration phase; **refuted** for higher-order unseen transfer (with instantiation cost caveat). |
| **H0-2**: Convergence to standard varieties is an artifact of enumeration order. | Reversing/shuffling op order lowers yield (`107 → 63`) but keeps `22/22` 1-op bundles `provably_entailed`. Still confined to one structural-recursion grammar class. | **Partially refuted** for enumeration order; **open** for broader grammar classes. |
| **H0-3**: Neural networks (MLPs) are unnecessary for task ordering. | `LinearOrderGuide` matches MLP at 12st (`88.61%` vs `89.03%`) and beats MLP at 16st (`80.97%` vs `79.44%`, `13W-4L-43T`). | **Not rejected** (linear model suffices and generalizes better). |
| **H0-4**: "Non-reducible" theories are merely unverified variants of known algebra. | Fixed 3-state auditor confirms `46/160` (`28.75%`) are not entailed by `7` reference varieties, but concrete analysis shows models like $C_2$ and simple non-quasigroup magmas. | **Not rejected** as a claim of "new mathematics"; reframed strictly as reference-variety non-entailment. |
| **H0-5**: Concept discovery is only hardcoded templates (e.g., homomorphisms). | Removing the homomorphism template still autonomously discovers `34` binary homomorphisms from general typed equations. Composition remains pilot-invoked. | **Refuted** for binary homomorphism equation discovery; **open** for higher-order concept invention. |
| **H0-6**: Abstraction worsens total cost on small finite problems. | `B0` (`2.06s`) remains `3.91×` faster than `B2` (`8.06s`) on 2–4 element finite tables. | **Confirmed** (honest negative result). |

### 5.2 Honest Negative Findings & Limitations
1. **Linear Models Outperform MLPs on 16-State Out-of-Size Transfer**: Under 14-dim hand-crafted features, exogenous Lean feedback is valuable, but an MLP overfits slightly compared to linear logistic regression (`79.44%` vs `80.97%`).
2. **Confluence of Monotonic CEGAR Internal Frontier Selection**: Even with `cur_set`/library-aware 10-dim features and step-local credit assignment (`near_win`, rewarding steps within `2` transitions of closure), `FullStepGuide` tied `TaskOrderGuide` (`+0.0 pt`, `0W-0L-25T`) because monotonic forward closure converges to the unique minimal closure $C(\text{src})$.
3. **Asymmetric Step Costs & BFS Baseline in Track 2**: In `search_invariant_proof`, `C1` absorbs `1` state per step while `C2`'s `P ∪ Q` composition absorbs an entire library invariant in `1` step, and standard $O(n+m)$ graph BFS is excluded by design. Thus Track 2 measures *library reuse under budgeted proof search*, not superiority over graph reachability algorithms.
4. **Structural Divergence Remains a Hypothesis**: Comparing `Reality-C` (`0/6`, 95% CI `[0.0%, 45.9%]`) against random finite tables (`46/160`, `28.75%`) confounds carrier finiteness with operator generation (structural recursion vs. uniform random tables) and relies on small `Reality-C` sample size.
5. **Scope of Concept Formation**: Current exploration operates over first-order operations (`A → A`, `A → A → A`) and equational laws; autonomous discovery of relations (`A → A → Prop`), higher-order predicates (`(A → A) → Prop`), quotient/product constructions, and self-expanding discovery grammars remains open for v4.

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
- **Pre-Registered Protocol & Snapshots**: [docs/RESEARCH_PROTOCOL.md](RESEARCH_PROTOCOL.md), [docs/snapshots/overnight_v3_2026-12-13/](snapshots/overnight_v3_2026-12-13/OVERNIGHT_MASTER_REPORT.md), and v3.2 audit artifacts in [docs/snapshots/audit_v32_2026-12-13/](snapshots/audit_v32_2026-12-13/) (`track1_ablation_summary.json`, `track1_case_study.md`, `grammar_sensitivity_summary.json`, `track2_matrix_summary.json`, `track3_baselines_summary.json`, `homomorphism_pilot_summary.json`, `audit_v32_cli_coverage.json`, `track5_reaudit_v32.json`).
- **Automated Tests**: `uv run pytest tests/test_strict_discovery.py tests/test_infinite_inductive.py tests/test_overnight_v3_components.py -q`.

---

## 8. Conclusion & Roadmap to v4

We presented **Project MathGenesis**, an isolated, library-free Lean 4.24.0 experimental platform for studying autonomous equational discovery, auxiliary lemma generalization, cross-structure theory bundling, and externally evaluated search guidance. Rigorous v3.2 falsification experiments clarify both what works and where current claims must be bounded:
1. **What is empirically established**: Common-subterm generalization drives the largest independent leap in inductive theorem proving (`85 → 179/250`, `-26.9%` induction attempts); structural bundling transfers higher-order derived equations to unseen infinite types in `1` step once axioms are instantiated; budgeted CEGAR invariant reuse scales cleanly with state size at fixed budget (`0` losses across `14` factorial cells); exogenous Lean-acceptance learning beats random and static heuristics; and binary homomorphism laws can emerge from general typed cross-type grammars without hardcoded templates.
2. **What is not established**: MLPs do not outperform linear logistic regression on current features; abstraction does not amortize formation cost on small finite tables; and reference-variety non-entailment on finite tables does not constitute discovery of new human mathematics.

For **v4**, rather than increasing theorem counts, our priority is expanding the *expressive frontier* of autonomous concept formation: general typed grammars for binary relations (`A → A → Prop`), higher-order properties (`(A → A) → Prop`), 2-binary-op theories (distributivity / semirings), quotient and product constructions, and comparison against the Equational Theories Project implication graph.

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
- Poesia, G., Broman, D., Haber, N., & Goodman, N. D. (2024). Learning formal mathematics from intrinsic motivation. *NeurIPS 2024 / arXiv:2407.00695*.
- Smallbone, N., Johansson, M., Claessen, K., & Algehed, M. (2017). Quick specifications for the busy programmer (QuickSpec 2). *Journal of Functional Programming*, 27, e18.
- Tao, T., et al. (2024). The Equational Theories Project. https://teorth.github.io/equational_theories/
- Willsey, M., Nandi, C., Wang, Y. R., Flatt, O., Tatlock, Z., & Panchekha, P. (2021). egg: Fast and extensible equality saturation. *POPL 2021*, 5(POPL), 1–29.
- Xin, H., et al. (2024). DeepSeek-Prover: Advancing theorem proving in LLMs through large-scale synthetic data. *arXiv:2405.14333*.
- Yang, K., Swope, A., Gu, A., Chalamala, R., Song, P., Yu, S., Godil, S., Prenger, R., & Anandkumar, A. (2023). LeanDojo: Theorem proving with retrieval-augmented language models. *NeurIPS 2023*.
- FERMAT / EvoAbstract Authors. (2025). Learning interestingness in automated mathematical theory formation. *NeurIPS 2025 / arXiv:2511.14778*.
