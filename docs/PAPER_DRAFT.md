# MathGenesis: Autonomous Concept Invention, Equational Discovery, and Cross-Structure Transfer in a Library-Free Lean 4 Environment

**Technical Research Paper / Preprint Draft (v4.0)**  
Date: 2026-12-14 | Suites: Pre-Registered `overnight_v3` + Post-Audit `v3.2` / `v3.3` + Concept-Invention Suite `v4.0`

---

## Abstract

Can a formal reasoning system move beyond equational law bundling to **autonomously invent mathematical concepts** (invariant normalizer maps, observational congruence relations, existential preorders, higher-order morphism predicates, and 2-binary-operation composite theories) and prove their structural utility without access to human mathematical libraries (`Init`/`Std`/`Mathlib`), predefined algebraic law templates, or pretrained language models? We present **Project MathGenesis (v4.0)**, an experimental framework built on a persistent, library-free Lean 4.24.0 kernel (`prelude`-only `Foundation-0`/`Foundation-1`, zero axioms) paired with a Python exploration engine. To enforce strict knowledge isolation and guard against intrinsic proxy-metric inflation, we enforce **one-way evaluation isolation**—the Python explorer and persistent Lean kernel communicate strictly via restricted Core AST RPC while all offline evaluators operate read-only with zero feedback—and evaluate learned search policies strictly via **exogenous Lean-kernel acceptance outcomes** on fixed held-out task banks.

Across our **pre-registered** 5-track overnight suite (`overnight_v3`: `162.2 min`, `5,531` persistent-kernel runs) and our **post-audit** `v3.2`/`v3.3`/`v4.0` verification suites (all `0` axioms, `0` false propositions accepted, and `100.0%` separate-process `lean` CLI pass on every re-verified run), we establish six empirical findings alongside rigorous falsification checks:

1. **Autonomous Concept Invention via Observational Congruence (`v4.0`, `Reality-C`)**: Detecting non-trivial behavioral partition collapse over synthesized binary operations triggers minimal recursive invariant-map synthesis (`phi : T → T`) and kernel formalization (`MG.Rel.Ker`, zero `Quotient` axiom). Across `6` infinite schemas (`41` ops), MathGenesis autonomously invents `27` concepts with Lean-verified factorization and 0-induction observational congruence (`121` theorems, `0` false triggers on `(0,1)` Nat addition)—including autonomously inventing the $N_2$ constructor-counting normalizer for $f(x,y) = c_1^{N_2(x)}(y)$ on `(0,1,1)` and deriving `f(f(x,y),z) = f(y,z)` without induction (`<40` AST nodes). On `443` held-out complex equations (size `6–12`), `Concept+Ind` reaches **`61.0%` (`270/443`)** vs. `54.6%` (`242/443`) for concrete lemmas and `35.9%` (`159/443`) for induction only (jumping from `10%` to `80%` induction-free on hard ops), with honest apples-to-apples net MDL savings (`40,468 → 40,110` AST; `13/27` positive).
2. **Expressive Frontier: `Prop` Relations, Higher-Order `IsHom`, and `['b2','b2']` Distributivity (`v4.0`)**: General typed `Prop` grammars synthesize `26` relations yielding `5` strict preorders (autonomously discovering $\le$ on `(0,1)` addition) and `12` equivalences (`435/435` CLI `PASS`). Removing the legacy homomorphism template rediscovers `17` canonically deduplicated binary homomorphisms (`34` declarations); declaring `MG.Pred.IsHom` and proving the polymorphic composition theorem `MG.Pred.IsHom_comp` *once* in zero-axiom `F1` yields `9` 1-step polymorphic instantiations. Extending to `['b2','b2']` discovers `14` binary-binary interaction laws (including left and right distributivity) and `6` cross-type bundles.
3. **Inductive Generalization & Equal-Budget Fixed-Target Transfer (`v3.2`/`v3.3`, H0-1 & H0-6)**: Over `250` proposals, common-subterm generalization (`R2a → R2b`) drives the largest independent leap (`85 → 179/250`, `-26.9%` induction attempts). Under **equal rewrite budgets** (`max_terms=90, max_depth=3`) on the exact same `16` unseen transfer targets (`900/900` CLI `PASS`), concrete bounded rewriting (`E`) closes most of the solve-rate gap (`15/16 = 93.75%` vs. `D: 16/16 = 100.0%`), proving the previous gap was largely a concrete size cap; however, abstract transfer (`D`) yields **`106×` smaller proof terms** (`3.0` vs. `318.47` AST) and **`10.5×` lower marginal per-type time**, breaking even against its `8.95s` formation overhead at exactly **$K^* = 61.76$ unseen types**.
4. **Budgeted CEGAR vs. Exact BFS + Lean Proof-Gen Baseline (`v3.2`/`v4.0`, Track 2)**: Holding budget fixed across `14` factorial cells (`35` unique worlds, `260/260` CLI `PASS`), `C2` invariant reuse achieves `0` losses (`58W-0L-72T`). Benchmarking against exact $O(n+m)$ `BFS_Direct` and `BFS_Cached` *including Lean `F1` proof generation* (`210/210` CLI `PASS`) confirms honestly that BFS achieves `100%` solve rate on finite graphs, while cross-task invariant caching (`BFS_Cached`) still cuts end-to-end Lean proof-generation time by **`49%–54%`** and proof MDL by **`41%–52%`**.
5. **Exogenous Learning: 5-Seed Multi-Architecture Study with Learning Curves (`v4.0`, Track 3, H0-3)**: Across `5` training seeds (`150` unseen eval worlds/setting, `80/80` CLI `PASS`) with 25-epoch learning curves, `MLP_TaskOrderGuide` achieves lower validation loss (`0.2948` vs. `0.3777`) and beats `LinearOrderGuide` on both `12st_b4` (`80.72% ± 0.25%` vs. `80.28% ± 0.52%`) and `16st_b5` (`75.61% ± 0.72%` vs. `73.61% ± 0.85%`, `22W-7L-121T`), showing our earlier 2-seed v3.2 reversal was split variance rather than systematic MLP overfitting. Moreover, an end-to-end `MPNN_OrderGuide` using **zero hand-crafted features** transfers zero-shot to 16-state graphs (`73.89% ± 1.14%`, `+3.67 pt` vs. Random, `48W-16L-86T`).
6. **4-State Bidirectional Entailment, Variable-Preservation Bias & Cross-Grammar Study (`v3.3`/`v4.0`, Track 5, H0-2 & H0-4)**: Across `636` 1-op theories (`0` undetermined, `0` eval errors), bidirectional auditing reveals that `5/6 (83.3%)` `Reality-C R2` theories are strictly weaker (`entailed_by_ref_only`) than `Semilattice` (`1/6` `provably_equivalent`), directly explained by **`100.0%` (`28/28`) variable-set preservation** ($\iff \text{Semilattice} \models L=R$) in `Reality-C` vs. `77.1%` in Stage 1 finite tables (`30/53 = 56.6%` unique incomparable; cluster-bootstrap 95% CI `[23.7%, 31.4%]` on raw `27.67%`). Across `3` distinct operator-generation grammar classes on the same infinite carriers (`3/3` CLI `PASS`), `non_recursive_case` collapses strictly to `Semilattice/UnaryIdempotent` (`8/8`), decoupling structural-recursion bias from carrier finiteness.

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

**Findings**: Under equal rewrite budgets, concrete bounded rewriting (`E`) closes almost the entire solve-rate gap (`15/16 = 93.75%`), confirming that most of the earlier concrete-vs-abstract gap was the concrete size cap. Yet abstract transfer (`D`) still achieves `16/16 (100%)` (minimal abstract bundles prune redundant concrete rules that otherwise saturate the 90-node BFS budget, where unfiltered `E` drops to `75.0%`), **`106×` smaller proof terms** (`3.0` vs. `318.47` AST), and **`10.5×` lower marginal time per unseen type** (`0.0152s` vs. `0.1601s`). Including its `8.9531s` one-time formation cost, `E` wins in cumulative wall time for all $K \in \{1, 2, 5, 10, 20\}$ (`2.89×` faster at $K=20$), with exact **break-even at $K^* = 61.76$ unseen types**.

#### 4.1.6 Autonomous Concept Invention via Observational Congruence & Invariant Maps (v4.0-alpha)
Moving beyond law bundling, [engine/concept_invention.py](../engine/concept_invention.py) and [run_v40_concept_invention.py](../experiments/run_v40_concept_invention.py) detect behavioral partition collapse $\mathrm{beh}_f(x) := (f(x, y))_{y \in S}$, synthesize a minimal structural-recursive invariant map $\phi : T \to T$ via `T.rec.{1}` matching the behavioral kernel, define `MG.Rel.Ker` in zero-axiom `F1` (no `Quotient` axiom), and prove Factorization (`∀ x y, f (phi x) y = f x y`), 0-induction Observational Congruence (`∀ x1 x2 y, Ker x1 x2 → f x1 y = f x2 y`), Idempotence, and Image Reduction (`100%` CLI `PASS`, `0` axioms, `0/54` false acceptances; [v40_concept_invention_report.md](snapshots/v4_0_2026-12-14/v40_concept_invention_report.md)):

- **Case-Study Spotlight (`(0,1,1)` $f(x,y) = c_1^{N_2(x)}(y)$)**: Detecting a `3/12` behavioral partition collapse (ratio `0.25`; right partition `12/12` non-triggering), MathGenesis **autonomously invents the exact $N_2$ constructor-counting normalizer** `MG.Concept.Phi_0001` (`phi c0 = c0`, `phi (c1 x) = phi x`, `phi (c2 x) = c2 (phi x)`), proves all four structural laws in `F1`, and derives `f(f(x,y),z) = f(y,z)` as a single induction-free `CongL + ImgR` application (`<40` AST nodes, zero `T.rec`), saving `+470` net AST MDL (`498` vs. `968` lemma overhead).
- **6-Schema Aggregate (`41` binary ops, `443` held-out complex equations size `6–12`)**: `32` collapses triggered (`0` false triggers on `(0,1)` Nat addition), **`27` concepts with proved Factorization + Observational Congruence (`121` Lean theorems)**. Held-out solve rates: `Structural Induction Only` `159/443 (35.9%)` → `Concrete Lemmas + Ind` `242/443 (54.6%)` → **`Invented Concept phi + Fallback Ind` `270/443 (61.0%)` (`+6.3 pt` vs. concrete lemmas)**. On hard ops (`MG.Op.0011` on `(0,1,1)` and `MG.Op.0021` on `(0,1,1,1)`), both `IndOnly` and `ConcreteLemmas` solved only `2/20 (10%)`, while **induction-free `ConceptOnly`** jumped to **`16/20 (80%)`**. Apples-to-apples library MDL (including overhead on both sides) improved from `40,468` to `40,110` AST (`+358` net saved; `13/27` positive net MDL, `14/27` negative when held-out equations are assoc/comm rather than kernel collapse).

#### 4.1.7 General `Prop` Relations, Higher-Order `IsHom`, and `['b2','b2']` Composite Theories (v4.0-beta)
Implemented in [engine/prop_relations.py](../engine/prop_relations.py), [engine/higher_order_predicates.py](../engine/higher_order_predicates.py), and [run_v40_prop_and_ishom.py](../experiments/run_v40_prop_and_ishom.py) (`435/435` declarations `100%` CLI `PASS`, `0` axioms, `0` false acceptances; [v40_prop_and_ishom_report.md](snapshots/v4_0_2026-12-14/v40_prop_and_ishom_report.md)):
1. **General `Prop` Relation Grammar (`R : A → A → Prop`)**: Synthesizes `26` relations (`R_ex`, `R_exL`, `R_cong`, `R_ker`) across `(0,1)`, `(0,1,1)`, `(0,1,1,1)` and classifies them purely via Lean-verified proofs into **`5` strict preorders** (autonomously yielding $\le$ from `∃ z, add x z = y` on `(0,1)`) and **`12` equivalence relations** (refl + symm + trans + compat).
2. **Higher-Order Predicate `MG.Pred.IsHom` & Polymorphic Composition**: Declares `MG.Pred.IsHom` and proves the polymorphic composition theorem `MG.Pred.IsHom_comp` **once** in zero-axiom `F1`, discovers **`17` canonically deduplicated** template-free binary homomorphisms (`14 + 2 + 1`), and instantiates `MG.Pred.IsHom_comp` in **`1` proof step** across **`9` composable pairs**.
3. **Two-Binary-Op (`['b2','b2']`) Distributivity & Bundles**: Proves **`14` binary-binary interaction laws** (`1` right distributivity, `1` left distributivity, `1` mixed associativity, `11` general 2-var interactions) and forms **`6` cross-type `['b2','b2']` bundles** spanning all `3` schemas.

#### 4.1.8 Cross-Grammar Diversity Study (v4.0-final, H0-2)
To decouple *structural-recursion bias* from *carrier finiteness*, [run_v40_cross_grammar.py](../experiments/run_v40_cross_grammar.py) evaluates `3` distinct operator-generation grammar classes on the exact same `4` infinite inductive carriers (`3/3` CLI `PASS`, `0` axioms; [v40_cross_grammar_report.md](snapshots/v4_0_2026-12-14/v40_cross_grammar_report.md)):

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

**Key v4.0 Resolution of H0-3**: Across `5` seeds with full learning curves, `MLP_TaskOrderGuide` achieves *lower* validation loss (`0.2948` vs. `0.3777`) with only mild late-epoch gap (`+0.0201`) and outperforms `LinearOrderGuide` on both `12st_b4` and `16st_b5` (`+2.00 pt`, `22W-7L-121T`)—showing the earlier 2-seed v3.2 reversal was split variance rather than systematic MLP overfitting. Meanwhile, `MPNN_OrderGuide` exhibits higher small-sample variance on `12st_b4` yet transfers zero-shot to unseen 16-state graphs (`+3.67 pt` vs. Random, edging out 14-dim `LinearOrderGuide`) without any hand-crafted features.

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
| `v4.0` Track 3 5-Seed MPNN/MLP/Linear | 300 (5×60) | 1,200 (+120 tr) | 80 | 6.67% | 100.0% | 0 / 0 |

All `5,531` pre-registered `overnight_v3` runs (`3,683` eval + `1,848` train), `919` post-audit `v3.2` runs (`871` eval + `48` train), and `1,548` `v3.3`/`v4.0` runs were checked by the persistent Lean 4.24.0 kernel (`0` axioms, `0` false acceptances); `100.0%` of the **`2,550` runs** subjected to separate-process `lean` CLI re-verification passed.

---

## 5. Discussion: Falsification Summary & Honest Negative Findings

### 5.1 Summary Against Six Null Hypotheses (Updated with v3.3 & v4.0)

| Null Hypothesis | Empirical Test in v3.2 / v3.3 / v4.0 | Verdict |
|---|---|---|
| **H0-1**: Lemma reuse suffices; abstract theories add nothing. | Equal-budget fixed-target test (`v3.3 S1`): concrete bounded rewriting (`E`) reaches `15/16 (93.75%)` vs. `D: 16/16 (100%)` (proving most earlier solve-rate gap was the size cap), while `D` achieves **`106×` proof compression** (`3.0` vs. `318.47` AST) and **`10.5×` lower per-type marginal time**. Separately, v4.0 autonomous concept invention (`phi`) beats concrete lemmas on `443` held-out equations (`61.0%` vs. `54.6%`; `80%` vs. `10%` on hard ops). | **Nuanced**: refuted for proof compression, marginal speed, and concept invention; mostly supported for raw equational reachability under equal rewrite budgets. |
| **H0-2**: Convergence to standard varieties is an artifact of grammar/order. | Reversing order lowers yield (`107 → 63`) while keeping `22/22` entailed (`100%` var-set preservation). Across `3` grammar classes (`v4.0`), `non_recursive_case` collapses strictly to `Semilattice/UnaryIdempotent` (`8/8`) with `0` non-semilattice semigroups/bands. | **Supported for variety spectrum**: grammar class strongly shapes discovered varieties (and `100%` var-set preservation drives `Semilattice` entailment). |
| **H0-3**: Neural networks (MLPs/GNNs) are unnecessary for task ordering. | 5-seed multi-architecture study with 25-epoch learning curves (`v4.0`): `MLP` achieves lower val loss (`0.2948` vs. `0.3777`) and beats `Linear` on `12st` (`80.72%` vs. `80.28%`) and `16st` (`75.61%` vs. `73.61%`, `22W-7L-121T`). Zero-feature `MPNN` transfers zero-shot to `16st` (`73.89%`, `+3.67 pt` vs. Random). | **Weakly refuted** across `5` seeds (modest `+0.44` to `+2.00 pt` MLP edge over Linear; zero-feature MPNN viable on OOS transfer). |
| **H0-4**: "Non-reducible" theories are merely unverified variants of known algebra. | Bidirectional 4-state audit (`v3.3 S2`) confirms `30/53 (56.6%)` unique Stage 1 theories are `incomparable` with `6`/`7` reference varieties, while `5/6` `Reality-C` theories are strictly weaker (`entailed_by_ref_only`). Concrete models include $C_2$ and simple magmas. | **Not rejected** as "new human mathematics"; rigorously reframed as bidirectional non-entailment + var-set preservation diagnostics. |
| **H0-5**: Concept discovery is only hardcoded templates (e.g., homomorphisms). | Template-free general grammar discovers `17` deduplicated binary homomorphisms (`34` decls); v4.0 declares `MG.Pred.IsHom`, proves polymorphic `IsHom_comp` once (`9` 1-step instantiations), discovers `5` strict preorders ($\le$) & `12` equivalences from `Prop` grammar, and invents `27` recursive invariant maps $\phi$ (including $N_2$). | **Refuted** for binary homomorphisms, `Prop` relations, and behavioral invariant maps; open for fully autonomous higher-order predicate invention. |
| **H0-6**: Abstraction worsens total cost on small problems. | Confirmed on small finite tables (`B0: 2.06s` vs. `B2: 8.06s`) and for $K \le 20$ unseen infinite types (`v3.3 S1`: `E` beats `D` by `2.89×` at $K=20$); `D` amortizes its `8.95s` formation cost at **$K^* = 61.76$ unseen types**. On exact BFS (`v4.0`), `BFS_Cached` amortizes immediately (`-49%` to `-54%` total Lean proof time). | **Confirmed** for small $K$; **asymptotically refuted** at $K \ge 62$ (and immediately amortized for BFS invariant caching). |

### 5.2 Honest Negative Findings & Limitations
1. **Linear Models Outperform MLPs on 16-State Out-of-Size Transfer**: Under 14-dim hand-crafted features across `2` training seeds, exogenous Lean feedback is valuable, but `LinearOrderGuide` outperforms `MLP_TaskOrderGuide` on 16-state transfer (`80.97%` vs `79.44%`). Determining whether this gap stems from overfitting, training-seed variance, or feature linearity requires multi-seed learning curves.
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
- **Pre-Registered Protocol & Snapshots**: [docs/RESEARCH_PROTOCOL.md](RESEARCH_PROTOCOL.md), [docs/snapshots/overnight_v3_2026-12-13/](snapshots/overnight_v3_2026-12-13/OVERNIGHT_MASTER_REPORT.md), v3.2 audit artifacts in [docs/snapshots/audit_v32_2026-12-13/](snapshots/audit_v32_2026-12-13/), and **v3.3 / v4.0 artifacts** in [docs/snapshots/v4_0_2026-12-14/](snapshots/v4_0_2026-12-14/) (`v33_equal_budget_transfer_*`, `v33_track5_bidirectional_*`, `v40_concept_invention_*`, `v40_prop_and_ishom_*`, `v40_cross_grammar_*`, `v40_track2_bfs_baseline_*`, `v40_track3_multiseed_gnn_*`).
- **Automated Tests**: `uv run pytest tests/test_strict_discovery.py tests/test_infinite_inductive.py tests/test_overnight_v3_components.py tests/test_concept_invention.py tests/test_v40_prop_and_ishom.py tests/test_v40_baselines.py -q`.

---

## 8. Conclusion

We presented **Project MathGenesis v4.0**, an isolated, library-free Lean 4.24.0 experimental platform spanning autonomous equational discovery, inductive generalization, observational-congruence concept invention, `Prop`-valued relation discovery, higher-order polymorphic morphism composition, 2-binary-op distributivity, and externally evaluated search guidance. Across `overnight_v3`, `v3.2`, `v3.3`, and `v4.0`, every single committed declaration (`0` axioms, `0` false acceptances) and all `2,550` independently re-verified Lean CLI runs passed at `100.0%`.

By pairing new capabilities with adversarial falsification tests, v4.0 clarifies both genuine breakthroughs and sharp empirical boundaries:
1. **Autonomous Concept Invention Works in Zero-Axiom `F1`**: Behavioral partition collapse autonomously invents recursive invariant normalizers (`27` concepts, including the exact $N_2$ counter on `(0,1,1)`), proves observational congruence without `Quotient` axioms, beats concrete lemmas on `443` held-out equations (`61.0%` vs. `54.6%`; `80%` vs. `10%` on hard ops), and compresses total library MDL (`40,468 → 40,110` AST).
2. **Expressive Frontier Expanded Without Libraries**: General `Prop` grammars autonomously discover preorders ($\le$) and equivalences; polymorphic `IsHom_comp` transfers composition in `1` step across `9` pairs; and `['b2','b2']` discovery proves left/right distributivity and forms `6` cross-type bundles.
3. **Boundaries Honestly Quantified**: Under equal rewrite budgets, concrete rewriting reaches `15/16` while abstract transfer wins on proof size (`106×`) and marginal speed (`10.5×`), breaking even at $K^* = 61.76$ unseen types; exact BFS solves `100%` of finite graphs while caching still halves Lean proof-gen cost (`-49%` to `-54%`); `100%` variable-set preservation explains `Reality-C`'s `Semilattice` entailment while `non_recursive_case` grammars collapse to `Semilattice/UnaryIdempotent`; and across `5` seeds, `MLP` edges out `Linear` (`+2.00 pt` at 16st) while zero-feature `MPNN` transfers zero-shot (`+3.67 pt` vs. Random).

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
