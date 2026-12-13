# Project MathGenesis: Autonomous Concept Discovery, Cross-Structure Abstraction, and Exogenous-Signal Learning in a Prior-Free Lean 4 Kernel

**Draft Technical Paper / Research Report (v3.1)**  
Date: 2026-12-13 | Repository Tag: `v3.1-multiop-bundles-and-frontier-guide`

---

## Abstract

Can a formal reasoning system reconstruct reusable mathematical concepts, inductive proofs, and abstract theories without access to human mathematical libraries, domain-specific law templates, or pretrained language models? We present **Project MathGenesis**, an experimental framework built on a persistent, library-free Lean 4.24.0 kernel (`prelude` only, zero axioms, zero `Init`/`Std`/`Mathlib`) paired with a Python exploration engine. To prevent both hidden domain leakage and intrinsic-reward hacking (Goodhart's law), we enforce a three-layer knowledge-isolation architecture and measure mathematical progress strictly via **exogenous task pressure**—solving held-out and infinite-domain proof obligations under fixed computational budgets, verified independently by the Lean CLI.

Across a pre-registered 5-track experimental suite (162.2 minutes total wall time, **0 axioms used, 0 false propositions accepted, 100% independent Lean CLI verification**), we establish five empirical findings:
1. **Infinite Inductive Discovery & Cross-Type Abstraction (`Reality-C`)**: Starting solely from constructor arity signatures (e.g., `(0,1)`, `(0,2)`, `(0,1,1)`), generic structural induction (`T.rec.{0}`), impasse-driven automatic lemma invention with common-subterm generalization, multi-operation interaction search, constructive existential introduction (`Exists.intro`), and cross-type homomorphism synthesis prove **220** universal infinite theorems (vs. `0` without induction and `63` without lemma reuse/generalization), **206** multi-operation theorems, **18** existential theorems, and **4** cross-type homomorphisms. Abstract theories bundled purely by AST structure transfer in **1 step** to completely unseen infinite inductive types (e.g., `(0,1,2)`, `(0,3)`), yielding **24** verified unseen-type theorems (and **16** transfers including 2-operation composite theories in v3.1).
2. **Budgeted CEGAR Scaling without BFS Oracles**: Replacing unconstrained graph BFS with a strictly budgeted counterexample-guided invariant search across 225 contrasting discrete dynamical worlds (675 runs), invariant composition (`P ∪ Q`) expands the solve-rate advantage over non-reusing search from **+1.5 pt** (8 states) to **+16.5 pt** (12 states) and **+24.0 pt** (16 states: `59.0% → 83.0%`), while compressing total library MDL by **31.9%–38.2%**.
3. **Cherry-Picking-Free Exogenous Neural Search Guidance**: Training a randomly initialized MLP exclusively on binary exogenous Lean-acceptance outcomes (zero intrinsic proxy rewards) and evaluating frozen weights on **identical full task sets** across 180 unseen dissipative worlds yields **+3.9 pt** (`80.6% → 84.5%`, `28W-10L-52T`) at 12 states and **+4.2 pt** (`66.9% → 71.1%`, `27W-9L-54T`) at 16 states, reducing CEGAR steps by `4.9%–6.7%`. A 300-generation curriculum across 5 seeds confirms zero reward hacking (`547W-4L-49T`).
4. **Reality-Dependent Mathematical Divergence (Model-Theoretic Non-Reducibility Audit)**: An isolated offline model-theoretic auditor reveals a sharp structural bifurcation: all **6/6** abstract theories extracted from constructive infinite inductive types (`Reality-C`) reduce to standard human algebraic varieties (`Semigroup`, `CommSemigroup`, `Semilattice`, `UnaryIdempotent`), whereas **28.7% (`46/160`)** of abstract theories discovered over unconstrained finite function tables (Stage 1, 80 worlds) are genuinely non-reducible to standard varieties—including Ward-quasigroup / right-quotient-like equational bundles that implicitly define a right identity without any constant symbol.
5. **Honest Negative Findings**: We document where abstraction and neural guidance do *not* help—including the failure of `B2` to amortize formation cost on small finite tables against fast exhaustive case splitting (`B0`), the confluence/order-invariance of monotonic CEGAR internal frontier selection (`+0.0 pt` over task ordering), and budget phase-transition cliffs (`0.0%` on 16-state symmetric orbits under budget 6).

---

## 1. Introduction & Research Questions

Automated theorem proving has achieved remarkable results when assisted by large human-curated libraries (`Mathlib`, `Isabelle/AFP`) and frontier LLMs trained on decades of mathematical literature. However, such systems cannot answer a foundational scientific question: **under what minimal conditions do reusable mathematical concepts, intermediate lemmas, and abstract algebraic theories emerge autonomously from formal logic alone?**

A naive attempt to study autonomous discovery faces two methodological traps:
1. **Hidden Prior Leakage**: Hardcoding "associativity", "identity", "group inverse", or Peano arithmetic (`Nat`, `+`, `*`) into the explorer or prover turns "discovery" into template matching.
2. **Intrinsic Reward Hacking**: Optimizing an agent against self-defined proxy scores (novelty, syntactic abstraction, instance count) invites Goodhart's law—producing bloated, redundant variations that maximize proxy metrics without increasing problem-solving power.

Following our strict research protocol ([RESEARCH_PROTOCOL.md](RESEARCH_PROTOCOL.md)), we decompose our investigation into three verifiable stages:
- **Stage A (Verifiable Generation)**: Can an explorer without domain templates synthesize types, recursive operations, conjectures, and Lean-verified proofs?
- **Stage B (Utility of Abstraction)**: Do self-extracted lemmas and abstract theories improve solve rates, library description length (MDL), or computational cost on *held-out* and *unseen* structures?
- **Stage C (Exogenous Open-Endedness & Divergence)**: Can zero-prior neural guides trained solely on binary Lean-kernel acceptance improve search on identical full problem sets, and how does the external world's structure shape the resulting mathematical theories?

---

## 2. Operational Definition of Prior-Free Discovery & Architecture

We explicitly reject the unscientific claim of "zero assumptions": any computational system requires a formal calculus, syntax, and search order. Our verifiable claim is **zero domain-specific mathematical definitions, zero named law templates, zero external mathematical data, and zero pretrained weights**, with all logical primitives and search biases recorded in per-run manifests.

### 2.1 Three-Layer Knowledge Isolation

```mermaid
flowchart LR
    subgraph Engine["Exploration & Synthesis Layer (Python)"]
        SYN["Grammar Op / Term Synthesizer"]
        PRO["Generic Ind / CEGAR Prover"]
        BND["Structural TheoryBundler & Rewriter"]
        NN["Zero-Prior Exogenous MLP"]
        DB[("SQLite KnowledgeDB + JSONL")]
    end

    subgraph Kernel["Trusted Kernel Layer (Lean 4.24.0 Persistent Process)"]
        RPC["NDJSON stdio Bridge"]
        AST["Restricted Core Term AST"]
        ENV["Prelude-Only Env (F0 / F1)"]
        AUD["CollectAxioms & Constant Audit"]
    end

    subgraph Offline["Isolated Offline Audit (Zero Feedback)"]
        CLI["Independent lean CLI Re-verification"]
        EVL["evaluator/ (Isomorphism Dedup & Non-Reducibility)"]
    end

    Engine <-->|"Core AST JSON"| RPC
    RPC --> AST --> ENV --> AUD
    Engine <--> DB
    DB -.->|"One-way Export"| CLI
    DB -.->|"Read-only SQLite"| EVL
```

1. **Environment Isolation**: `Foundation-0` (`F0`) is an empty `prelude` environment (pure CIC: `Sort`, `∀`, `λ`, `App`, `let`, `inductive`, `*.rec`). `Foundation-1` (`F1`) adds only minimal constructive logical inductives (`MG.F1.Eq`, `True`, `False`, `And`, `Or`, `Not`, `Exists`) and kernel-checked equality helpers (`eq_symm`, `eq_trans`, `congr_arg`, `congr_arg2`), marked `origin=foundation` and excluded from discovery counts. `Nat`, `List`, arithmetic, and `Init`/`Std`/`Mathlib` are completely absent.
2. **Syntactic Restriction**: The kernel accepts only de Bruijn Core Term AST JSON. `axiom`, `sorry`, `import`, `partial`, `unsafe`, macros, and tactics do not exist in the protocol.
3. **Post-Hoc Audit & Evaluation Isolation**: Every committed declaration is audited for `used_axioms == []`, exported to a standalone `prelude` `.lean` file, and re-verified by an independent `lean` CLI process. All evaluation tools in `evaluator/` (standard human law catalogs, $S_n$ isomorphism deduplication, model-theoretic non-reducibility) operate read-only offline and never feed back into exploration or learning.

---

## 3. Methodology

### 3.1 Infinite Inductive Discovery (`Reality-C`)
Implemented in [engine/infinite_inductive.py](../engine/infinite_inductive.py):
- **Arity-Signature Schemas**: Infinite inductive types are declared purely from constructor arity tuples, e.g., `(0,1)` (chain / Peano-like), `(0,2)` (binary tree), `(0,1,1)` (2-symbol string), `(0,1,2)` (mixed tree), without any names or built-in operations.
- **Typed Recursor Grammar**: Unary (`T → T`) and binary (`T → T → T`) recursive operations are synthesized by enumerating typed grammar terms for each `T.rec.{1}` minor branch, filtered only by small-sample observational distinctness and non-triviality (excluding constants and projections).
- **Generic Structural Induction & Subterm Rewriting**: Candidate universal equations proposed by small-sample observational equivalence (never promoted without proof) are proved via `T.rec.{0}`, generic β/ι-reduction, `congr_arg`/`congr_arg2`, inductive hypotheses, and root/subterm rewriting with previously proved lemmas.
- **Impasse-Driven Auto-Lemma Invention & Generalization**: When an induction branch fails, residual subgoals (both raw and after single-step IH fertilization) and their **common non-variable subterm generalizations** (replacing any shared subterm of size $\ge 2$ on both sides with a fresh variable) are normalized, counterexample-filtered, and proved independently as auxiliary lemmas (`MG.VLem.*`). On the chain schema `(0,1)`, this autonomously invents right-identity and successor-commutation lemmas to unlock commutativity (`2/12 → 12/12` proposals proved).
- **Multi-Op Interactions, Constructive Existentials, & Cross-Type Homomorphisms**:
  - `discover_multi_op_theorems`: Enumerates terms containing two distinct operations simultaneously to prove interaction laws (`MG.VMOp.*`).
  - `discover_existential_theorems`: Abstracts nullary base constructors in proved 1-variable equations into existential witnesses via `MG.F1.Exists.intro` (`∃ w : T, ∀ x : T, ...`, e.g., autonomous existence of an identity element).
  - `discover_cross_type_homomorphisms`: Synthesizes recursive maps `h : T1 → T2` via `T1.rec.{1}` and proves structure-preserving homomorphism theorems `∀ x y : T1, h (op1 x y) = op2 (h x) (h y)` via `T1.rec.{0}` (`MG.VHom.*`).

### 3.2 Structural Theory Bundling & Unseen Infinite Transfer
Implemented in [engine/theory_bundler.py](../engine/theory_bundler.py) and [engine/abstract_prover.py](../engine/abstract_prover.py):
- `TheoryBundler(structural_only=True, drop_unused_var_laws=True, include_multi_op=True)` mines closed intersections of lifted AST laws across distinct inductive types (supporting 1-op, 2-op, and 3-op composite signatures via signature-diverse round-robin selection) and commits 1-constructor abstract theories `MG.Theory.* : Type 1` along with concrete instances `MG.TInst.*`.
- `BoundedRewriteEngine` (extended to binary seed size `7` and rewrite AST size `19`) derives non-trivial multi-step abstract internal theorems `MG.TThm.*` strictly inside the abstract context, then transfers them in **1 proof step** (`app(const(tthm), const(inst))`) to both known and completely unseen infinite inductive types (`MG.UType.*` → `MG.UInst.*` → `MG.UXfer.*`).

### 3.3 Budgeted CEGAR Invariant Discovery (Zero BFS Oracle)
Implemented in [engine/grounded_worlds.py](../engine/grounded_worlds.py):
- Exogenous discrete dynamical worlds $(S, T_0, \dots, T_{k-1})$ are declared in `F1` together with an inductive reachability relation `MG.Reach.*`. Bounded step unrolling (`C0`) can prove finite reachability (`Lv1`) but is **mathematically incapable** of proving infinite-step unreachability `Reach s0 s_bad -> False` (`Lv3`).
- Crucially, we replace unconstrained Python BFS (which acts as a finite-graph oracle) with **`search_invariant_proof`**, a strictly budgeted (`step_budget`) counterexample-guided grammar search:
  1. Direct library reuse (`s2_inv_reuse`);
  2. Preserved complement reuse `¬Q` (`s2_inv_complement`, naturally emerging in reversible spaces);
  3. Zero-step atomic grammar predicates (action fixed points and images, `s2_inv_atomic`);
  4. Budgeted CEGAR refinement from `{src}` that either composes with a verified library invariant `P ∪ Q` (`s2_inv_compose`) or absorbs a single counterexample transition, terminating cleanly with `budget_exceeded` when exhausted.

### 3.4 Hack-Proof Exogenous Neural Guidance
Implemented in [models/pure_mlp.py](../models/pure_mlp.py) and [experiments/run_contrasting_realities.py](../experiments/run_contrasting_realities.py):
- All intrinsic proxy scores are abolished. Randomly initialized MLPs train exclusively on binary exogenous Lean-kernel verification outcomes (`1.0` = Lean accepted a valid proof within budget, `0.0` = failed/exceeded).
- To eliminate task-selection cherry-picking, **`run_c3_search_guide_benchmark`** evaluates frozen weights on the **exact same full set of Lv3 tasks** per unseen world, comparing `Random_Order` vs. `TaskOrderGuide` (ordering tasks so foundational invariants are discovered first to trigger `P ∪ Q` composition on harder tasks) vs. `FullStepGuide` (adding a 10-dimensional `cur_set`- and library-aware CEGAR frontier scorer).

### 3.5 Offline Model-Theoretic Non-Reducibility Auditor
Implemented in [evaluator/novelty_pareto.py](../evaluator/novelty_pareto.py):
- Syntactic mismatch against a human law catalog overestimates novelty because complex equations may still be logical consequences of standard axioms (e.g., power-associativity follows from associativity).
- Our offline auditor evaluates every extracted `MG.Theory.*` across all small finite models of standard algebraic varieties (`UnaryIdempotent`, `UnaryInvolution`, `Semigroup`, `CommSemigroup`, `Band`, `Semilattice`). A theory is flagged **`genuinely_non_reducible`** only if *every* standard variety contains counterexample models violating its laws (and it contains non-catalog laws).

---

## 4. Experimental Results

All results below are from our pre-registered overnight suite v3 (`162.18 min` wall time on Windows Native, Ryzen 9 7940HS, 32 GB RAM) and v3.1 verification runs. Every single run passed with **`used_axioms == []`, `false_accepted == 0`, and `cli_verified == True`**.

### 4.1 Track 1: Infinite Inductive `Reality-C` Large-Scale (`R0`–`R3`)
Exploration schemas (6): `(0,1), (0,2), (0,1,1), (0,1,2), (0,2,2), (0,1,1,1)`. Unseen schemas (3): `(0,3), (0,1,1,2), (0,2,2,1)`.

| Condition | Proposals | Infinite Thms | Auto Lemmas | Multi-Op | Existentials | Homomorphisms | Bundles | Abstract Thms | Unseen Inst | Unseen Transfers | Ind Var Attempts | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `R0_no_induction` | 250 | **0** | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 0 | PASS |
| `R1_induction_only` | 250 | **63** | 0 | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 486 | PASS |
| `R2_full_abstraction` | 250 | **220** | 41 | 206 | 18 | 4 | 6 | 24 | 6 | **24** | 829 | PASS |
| `R3_neural_guide (5s)` | 250 | **221.4** | 42.4 | 206.0 | 20.4 | 4.0 | - | 24.0 | - | **24.0** | **816.0** | PASS |

In **v3.1** (3 exploration schemas + unseen `(0,1,2)`, `include_multi_op=True`, `max_bundles=6`, `30.8s`), `TheoryBundler` autonomously extracted **4 multi-operation composite theories** (`['b2','u1','u1']`, `['u1','u1']`, `['u1','u1','u1']`) alongside `['b2']` and `['u1']`, deriving **24** abstract internal theorems and transferring **16** theorems in 1 step to unseen `(0,1,2)`—including 4 transfers from the 2-op composite theory `MG.Theory.0003` (`['u1','u1']`) and 4 from the binary theory `MG.Theory.0004` (`['b2']`).

### 4.2 Track 2: Budgeted CEGAR Contrasting Realities Scaling (225 Worlds, 675 Runs)

| Size / Budget | Reality | `C0` Lv3% | `C1` Lv3% | `C2` Lv3% | `C1 → C2` Gain | `C1 → C2` MDL | Primary `C2` Mechanism | CLI |
|---|---|---:|---:|---:|---:|---:|---|---|
| `8st_b4` | `Reality-A` | 0.0% | 100.0% | **100.0%** | +0.0 pt | -43.6% | Complement (`1.00`) + Reuse (`6.00`) | PASS |
| `8st_b4` | `Reality-B` | 0.0% | 97.5% | **99.0%** | **+1.5 pt** | -38.2% | Compose (`0.64`) + Reuse (`4.96`) | PASS |
| `8st_b4` | `Reality-D` | 0.0% | 40.0% | **40.0%** | +0.0 pt | -28.3% | Atomic + Reuse (`0.48`) | PASS |
| `12st_b5` | `Reality-A` | 0.0% | 100.0% | **100.0%** | +0.0 pt | -47.2% | Complement (`1.00`) + Reuse (`6.00`) | PASS |
| `12st_b5` | `Reality-B` | 0.0% | 76.5% | **93.0%** | **+16.5 pt** | -37.1% | Compose (`1.28`) + Reuse (`4.60`) | PASS |
| `12st_b5` | `Reality-D` | 0.0% | 23.4% | **25.0%** | **+1.6 pt** | -30.9% | Atomic + Reuse (`0.52`) | PASS |
| `16st_b6` | `Reality-A` | 0.0% | 0.0% | 0.0% | 0.0 pt | -3.6% | *(Budget cliff: orbit size 8 > budget 6)* | PASS |
| `16st_b6` | `Reality-B` | 0.0% | 59.0% | **83.0%** | **+24.0 pt** | -31.9% | Compose (`1.44`) + Reuse (`4.04`) | PASS |
| `16st_b6` | `Reality-D` | 0.0% | 0.0% | 0.0% | 0.0 pt | 0.0% | *(Dense random mixing: no invariant in budget 6)* | PASS |

### 4.3 Track 3: Cherry-Picking-Free `C3` Search Guide & 300-Gen Curriculum
- **Track 3A (Identical Full Lv3 Task Sets, 30 worlds × 3 seeds = 90 worlds per suite)**:
  - `Reality-B_12st_b4`: `Random 80.6%` → **`TaskOrderGuide 84.5% (+3.9 pt, 28W-10L-52T)`**, composes `138 → 164`, CEGAR steps `1711 → 1596 (-6.7%)`.
  - `Reality-B_16st_b5`: `Random 66.9%` → **`TaskOrderGuide 71.1% (+4.2 pt, 27W-9L-54T)`**, composes `141 → 153`, CEGAR steps `2839 → 2699 (-4.9%)`.
  - In v3.1 (25 unseen 16-state worlds with `cur_set`/library-aware 10-dim features + step-local credit assignment), `TaskOrderGuide` achieved `75.7%` vs `Random 71.7% (+4.0 pt, 9W-2L-14T)`, while `FullStepGuide` tied `TaskOrderGuide` (`75.7%`, `0W-0L-25T`).
- **Track 3B (300-Gen Exogenous Curriculum × 5 Seeds)**: Zero collapse or reward hacking across 300 generations (`unseen_8st`: `69.4% ± 0.7%`, `unseen_12st`: `67.5% ± 0.7%`, `unseen_16st`: `70.6% ± 2.0%`, `oos_24st`: `64.8% ± 2.1%` vs. Random `22.2%–27.8%`; aggregate **547W-4L-49T**).

### 4.4 Track 4: Stage 1 Large-Sample H1 (200 Worlds) & `B2_neural` (60×60)
- Across 200 worlds, `B2` consistently outperforms `B1`/`B0` on unseen non-isomorphic operations (`cliff16_80worlds`: `70.9% → 71.9% [+1.0 pt]`; `oos5_cliff25_60worlds`: `73.1% → 74.0% [+0.9 pt]`).
- `B2_neural` (60 train → 60 unseen eval worlds) preserves overall solve rate (`91.1%` vs `91.1%`, unseen ops `72.4% → 72.2%`) while skipping `20.08` futile theory-fit checks per world, reducing utilization wall time by **-17.8%** (`2.906s → 2.389s`), Lean calls by **-12.8%**, and Lean verification time by **-11.5%**.

### 4.5 Track 5: Model-Theoretic Non-Reducibility Audit

| Source Domain | Total `MG.Theory.*` | Reducible to Standard Variety | Genuinely Non-Reducible | Non-Reducible Ratio |
|---|---:|---:|---:|---:|
| **`Reality-C` (Constructive Infinite Types)** | 6 | **6** (`Semigroup`, `CommSemigroup`, `Semilattice`, `UnaryIdempotent`) | **0** | **0.0%** |
| **Stage 1 H1 (`cliff16_80worlds`, Random Finite Tables)** | 160 | 114 | **46** | **28.7%** |

---

## 5. Discussion: Reality-Dependent Emergence & Honest Negative Findings

### 5.1 Why Constructive Infinite Worlds Converge to Standard Algebra While Finite Tables Diverge
A striking result of Track 5 is that **100% (6/6)** of abstract theories emerging from constructive infinite inductive types (`Reality-C`) reduce to standard human algebraic varieties, whereas **28.7% (46/160)** of theories over unconstrained finite tables are genuinely non-reducible. Inspecting the non-reducible theories reveals coherent non-standard structures such as:
$$\langle A,\, f : A \to A \to A \;\mid\; \forall x\,y,\; f(x,x) = f(y,y);\; \forall x\,y,\; f(y, f(x,x)) = y;\; \forall x,\; f(x, f(x,x)) = x \rangle$$
Although non-associative, this bundle implicitly defines a constant $e := f(x,x)$ that acts as a right identity—closely resembling right-quotient / Ward-quasigroup structures ($x \cdot y^{-1}$ or $x - y$) discovered without any constant symbol. This empirically supports the thesis that **human algebraic structures are not arbitrary conventions, but attractors of constructive recursive data, whereas unconstrained operational spaces harbor genuinely alternative equational theories.**

### 5.2 Honest Negative Findings & Limitations
1. **Confluence of Monotonic CEGAR Internal Frontier Selection**: Even with `cur_set`- and library-aware 10-dim features and step-local credit assignment, `FullStepGuide` achieved `+0.0 pt` over `TaskOrderGuide` (`0W-0L-25T`). Because monotonic forward-closure CEGAR terminates at the unique minimal closure $C(\text{src})$, step count is largely invariant to frontier order once the invariant library $\mathcal{Q}$ is fixed. The true leverage lies in *curriculum ordering* (`TaskOrderGuide`), or would require non-monotonic supersets ($P \supseteq C(\text{src})$).
2. **Formation-Cost Amortization on Small Finite Tables**: Even with `B2_neural` reducing utilization time by `-17.8%`, exhaustive case splitting (`B0`) remains faster in total time on 2–4 element tables (`2.06s` vs `8.06s`). Abstraction pays off decisively only where brute force is impossible or exponentially blocked—namely infinite inductive types (`Reality-C`) and larger transition systems (`Reality-B`).
3. **Budget Phase-Transition Cliffs**: On 16-state `Reality-A` (orbit size 8) with `step_budget=6`, both `C1` and `C2` collapse to `0.0%` because no single orbit closes within budget. Overcoming this requires hierarchical quotienting or symmetry-based decomposition.
4. **Scope of `Reality-C` Today**: Current structural induction handles single-variable induction, subterm rewriting, and auto-lemma generalization. Mutual induction, nested double induction, and 2-binary-op composite theories (semiring distributivity `['b2','b2']`) remain open for v4, where replacing BFS rewriting with a true e-graph (`egg`) will become justified.

---

## 6. Related Work

- **QuickSpec / HipSpec** (Claessen et al., 2013; Smallbone et al., 2017): Pioneered observational testing for conjecture generation and inductive proving. MathGenesis adopts the separation of testing and proving, but removes human-supplied functions/datatypes by synthesizing inductive schemas and recursors from a `prelude`-only Lean 4 kernel and adds cross-type abstract theory bundling and unseen-type transfer.
- **DreamCoder** (Ellis et al., 2020): Demonstrated wake-sleep library compression and neural recognition models. MathGenesis replaces intrinsic MDL/wake-sleep proxies with Lean-verified formal proofs under strictly exogenous task pressure, preventing reward hacking across 300 generations.
- **egg** (Willsey et al., 2021): Provides fast e-graph equality saturation. Our `BoundedRewriteEngine` is intentionally a bounded BFS rewriter (not an e-graph) with explicit Core AST proof reconstruction; e-graph acceleration is deferred until 2-binary-op abstract theories make rewriting CPU-bound.
- **LLM-Based Provers (AlphaProof, LeanDojo, DeepSeek-Prover)**: Excel at solving human benchmark problems (`miniF2F`, `IMO`) using pretrained weights and `Mathlib`. MathGenesis addresses the orthogonal scientific question of *de novo* concept and theory formation with zero pretrained weights and zero `Mathlib`.

---

## 7. Reproducibility & Artifact Checklist

- **Environment**: Lean `v4.24.0` ([lean-toolchain](../lean_backend/lean-toolchain)), Python `>=3.12` via `uv` ([pyproject.toml](../pyproject.toml)).
- **Saved Snapshots**: Pre-refactor baseline (`snapshot-2026-12-12-baseline`) in [docs/snapshots/runs_2026-12-12/](snapshots/runs_2026-12-12/README.md); Overnight Suite v3 full metrics in [docs/snapshots/overnight_v3_2026-12-13/](snapshots/overnight_v3_2026-12-13/OVERNIGHT_MASTER_REPORT.md).
- **Automated Verification**: `uv run pytest tests/test_strict_discovery.py tests/test_infinite_inductive.py tests/test_overnight_v3_components.py -q` (14 passed, 0 failed, 100% independent Lean CLI PASS).
