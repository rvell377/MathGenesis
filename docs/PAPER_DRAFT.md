# MathGenesis: Autonomous Quotient Algebra Discovery, Zero-Shortcut Concept Formation, and the Empirical Limits of Abstraction in a Library-Free Lean 4 Environment

**Technical Research Paper / Preprint (v4.2 — Quotient Discovery & High-Power Falsification Edition)**  
Date: 2026-12-14 | Suites: `overnight_v3` + `v3.2`–`v4.1` + `v4.2` Flagship Suite

---

## Abstract

To what extent can a formal reasoning system synthesize inductive types and recursive operations, invent quotient algebraic structures, enumerate relational properties, abstract variable-arity polymorphic predicates, and transfer abstract theories to unseen types **without access to human mathematical libraries (`Init`/`Std`/`Mathlib`), named algebraic law templates, domain-specific prover shortcuts, or pretrained language models**? We present **Project MathGenesis (v4.2)**, a library-free Lean 4.24.0 (`prelude`-only `Foundation-0`/`Foundation-1`, zero axioms) + Python exploration platform enforcing strict one-way evaluation isolation.

Across our v4.2 flagship suite (100% of committed declarations audited with `used_axioms == []`, `false_accepted == 0`, and `100.0%` separate-process `lean` CLI re-verification across all v4.2 exports), we establish four core results—pairing genuine mathematical concept-formation breakthroughs with rigorous negative findings:

1. **Autonomous Quotient Algebra Discovery & Law Elevation (`36` schemas, `355` binary ops, `305` quotients, `unresolved_refs = 0`)**: Beyond proving full bidirectional observational equivalence ($\phi(a)=\phi(b) \iff \forall y, f(a,y)=f(b,y)$, `47/47` in v4.1), MathGenesis v4.2 autonomously tests idempotence ($\phi(\phi(x))=\phi(x)$), two-sided congruence ($\phi(f(\phi(x),\phi(y)))=\phi(f(x,y))$), and projected operations $\bar{f}(x,y):=\phi(f(x,y))$ in zero-axiom `F1`. Across `305` discovered concepts, **`98`** form verified **two-sided quotient algebras** (`72` left-congruence-only, `135` non-idempotent) and yield **`164` true two-sided quotient Law Elevations** (plus `177` elevations on left-only/non-idempotent projected ops, `341` total)—every single one backed by *both* a zero-axiom Lean 4 proof on $\bar{f}$ and a zero-axiom Lean 4 refutation theorem on raw $f$—including **`14/14` associativity elevations exclusively within true two-sided quotient algebras** (raw $f$ provably non-associative $\to$ quotient $\bar{f}$ provably associative). On conditional goals generated from elevated $\bar{f}$ laws, induction-free quotient lifting proves `89/89` (`56` true quotient, `33` non-idempotent) vs. `31/89 (34.8%)` by baseline induction. Under exact global unified transitive-closure MDL ($L(\bigcup_i \mathrm{Dep}^*(P_i))$, `5,780` decls), Global Set-Cover optimization confirms **`+0` AST** pure compression on already-solvable baseline goals (`204,684` AST), while Concepts+Quotients expand the **unbiased Pareto provability frontier** from **`1,286 → 1,357` theorems (`+71` net new theorems)**.
2. **Eliminating All Domain Shortcuts (`Prop` Depth-2 & Dynamic-Signature Dependent Telescope Anti-Unification)**: Removing v4.1's hidden `(0,1)` Nat-add antisymmetry branch yields a schema-agnostic algebraic antisymmetry prover verified across `(0,1)`, `(0,1,1)`, `(0,1,1,1)`, and `(0,2)`. Extending the general `Prop` grammar to Depth-2 (`exists_and`, `forall_imp`) across `12` schemas (`796` survivors) discovers **`+79` depth-2-only Lean-defined relations** (though adding `+0` new partial orders [`8 → 8`] and `+0` equivalences [`15 → 15`] under per-schema quotas). Removing v4.1's fixed 5-argument `(A,B,f,g,h)` binder table via dependent-telescope anti-unification over `140` heterogeneous concrete theorems (`8` schemas) autonomously abstracts **`10` polymorphic predicates** spanning inferred arities **`[3, 4, 5, 7]`** (single-type endomorphisms, unary/binary homomorphisms, relation-preserving monotone maps, and 2-op structure homomorphisms) with **`6` verified generic composition theorems** and **`38` 1-step instantiations** (`480` Lean decls).
3. **Goal-Directed Abstract Proving (`D1`–`D4`) & 20-Permutation Break-Even Distribution (`210` Independent Targets, $K=1..100$)**: Replacing fixed-catalog lookup (`D1: 0/210 = 0.0%`) with goal-directed abstract rewriting (`D2`) rescues pure abstract proving to **`17/210 (8.1%)`** (exact two-sided McNemar $p = 1.53 \times 10^{-5}$), while hybrid/unified provers (`D3`, `D4`) achieve **`89/210 (42.4%)`**, significantly outperforming concrete bounded rewriting (`E: 66/210 = 31.4%`, $p = 2.38 \times 10^{-7}$) while adding `+0` over concrete induction+lemmas (`B: 89/210 = 42.4%`, $p=1.0$, as all `17` `D2`-solved targets were already solved by `B`). Across **`20` random schema permutations** of $K=1..100$ unseen schemas, marginal and shared-base end-to-end break-even occurs in `100%` of orderings at **`median K* = 47.0` (IQR `[44.0, 51.25]`, range `[39, 57]`)**. Crucially, testing **true non-oracle** bundle-guided direct induction (`0.475s`/schema vs. `5.128s`, `1,067/2,484` axioms proved) matches **`0` complete bundles**, demonstrating empirically that concrete auto-lemma discovery cannot simply be bypassed when certifying abstract theory axioms.
4. **High-Power Level-3 Cross-Grammar Benchmark vs. `QuickSpec-2-Faithful` (`60` Schemas, `3` Distinct Grammars)**: Across `60` schemas spanning `G1_left_rec`, `G2_right_rec`, and `G3_nested_accum` (tail-recursive accumulators) under matched `20.0s` total wall-clock budgets (`1,160` held-out equations, `180/180` CLI `PASS`), a faithful QuickSpec-2 baseline with background-theory equational pruning (`5,165` laws pruned) achieves **`702/1,160 (60.52%)`**, matching `MG_v3_Gen` and `MG_v4_Concept` (`701/1,160 = 60.43%`, `0W–1L–59T`, exact two-sided sign-test $p = 1.0$). Diagnostic breakdown shows `17/58` non-empty schemas hit `0/20` across all three systems (shared arity-3 `congr_arg3` bottleneck) and `9/12` concept-bearing schemas were already at `20/20` or `0/20` ceilings, isolating **autonomous quotient/concept discovery across grammars** (`18` zero-axiom concepts across `G1`/`G2`/`G3`, `164` true two-sided quotient Law Elevations) as MathGenesis's true differentiation.

Secondary tracks—finite-world budgeted CEGAR vs. exact BFS (Appendix A) and a 1,100-world two-level hierarchical bootstrap + Holm–Bonferroni re-analysis of exogenous task-order learning (Appendix B, confirming `MLP/Linear > Random/Static` at Holm $p=0.002$ while finding `MLP vs Linear` [Holm $p=0.107$] and `MPNN vs Random` [Holm $p=0.369$] inconclusive)—are consolidated into Appendices to preserve a sharp focus on formal concept formation and abstraction.

---

## 1. Introduction & Research Questions

Modern automated theorem provers powered by large human libraries (`Mathlib`, `Isabelle/AFP`) and pretrained LLMs achieve strong performance on human benchmarks, yet leave open a foundational scientific question: **under a human-designed general verification and search calculus—without predefined mathematical libraries, named algebraic law templates, domain-specific prover shortcuts, or pretrained weights—can a formal system autonomously invent mathematically meaningful concepts (such as quotient algebras, order relations, and variable-arity polymorphic predicates), and when does abstraction genuinely pay off?**

Answering this rigorously requires avoiding two methodological pitfalls:
1. **Conflating Library-Free with Assumption-Free**: Any discovery engine embeds inductive biases in its kernel, term grammar, enumeration order, and proof rules. Scientific rigor requires *disclosing* every human-supplied mechanism (§2.2) and *eliminating* hidden domain shortcuts (such as Nat-specific branches or fixed-arity predicate templates).
2. **Selection Bias & Unpowered Claims**: Evaluating abstractions only on targets they already solve (`P(E | D)`), omitting transitive lemma dependencies in MDL, or testing weak baselines on small schema counts inflates perceived gains.

We organize MathGenesis v4.2 around four falsifiable questions:
- **RQ1 (Quotient Concept Formation)**: Can a library-free explorer autonomously discover observational normalizers $\phi$, prove two-sided congruence, construct induced quotient operations $\bar{f}$, and discover **Law Elevations** where $\bar{f}$ satisfies strictly stronger algebraic laws than raw $f$—and how do those concepts affect exact global MDL vs. the Pareto provability frontier?
- **RQ2 (Zero-Shortcut Generalization)**: When all hidden domain shortcuts (Nat-add antisymmetry branches, fixed 5-arg predicate binder shapes) are deleted, can generic algebraic provers, Depth-2 `Prop` grammars, and dependent-telescope anti-unifiers still discover partial orders, non-symmetric preorders, and variable-arity polymorphic composition theorems?
- **RQ3 (True Utility & Cost of Abstraction)**: When fixed-catalog transfer (`D1`) is upgraded to goal-directed abstract proving (`D2`, `D3`, `D4`) on independent unseen targets under matched wall-clock budgets, what is the true performance hierarchy—and what is the multi-order break-even distribution $K^*$ when base-axiom proving is accelerated?
- **RQ4 (Level-3 Cross-Grammar Generalization vs. Faithful Baselines)**: Across genuinely distinct recursion grammars (`G1_left_rec`, `G2_right_rec`, `G3_nested_accum`) and high sample size (`n=60`), where does MathGenesis outperform or merely match a faithful QuickSpec-2 baseline with background-theory pruning?

---

## 2. Architecture, Isolation & v4.2 Explicit Prior Disclosure

We explicitly reject the claim of "zero priors." Our verifiable claim is **library-free formal exploration without predefined mathematical libraries, named algebraic law templates, or domain-specific prover shortcuts**.

### 2.1 Three-Layer Knowledge Isolation

```mermaid
flowchart LR
    subgraph Engine["Exploration & Synthesis Layer (Python)"]
        SYN["Multi-Grammar Typed Term & Op Synthesizer"]
        PRO["Generic Ind / Quotient / Algebraic Prover"]
        HO["Dynamic Telescope Anti-Unifier & Abstract Prover (D1-D4)"]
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
        EVL["evaluator/ (4-State Bidirectional Entailment & ETP)"]
    end

    Engine <-->|"Core AST JSON"| RPC
    RPC --> AST --> ENV --> AUD
    Engine <--> DB
    DB -.->|"One-way Export"| CLI
    DB -.->|"Read-only SQLite"| EVL
```

1. **Environment Isolation**: `Foundation-0` (`F0`) is an empty `prelude` environment (pure CIC). `Foundation-1` (`F1`) adds only minimal constructive logical inductives (`MG.F1.Eq`, `True`, `False`, `And`, `Or`, `Not`, `Exists`) and kernel-checked equality helpers (`eq_symm`, `eq_trans`, `congr_arg`, `congr_arg2`), tagged `origin=foundation` and excluded from discovery counts. Zero `Init`/`Std`/`Mathlib`, zero `Nat`/`Quotient` axioms.
2. **Syntactic Restriction**: The kernel accepts only de Bruijn Core Term AST JSON; `axiom`, `sorry`, `import`, `partial`, `unsafe`, macros, and tactics do not exist in the protocol.
3. **Post-Hoc Audit & One-Way Evaluation**: Every committed declaration is checked for `used_axioms == []`, and standalone `prelude` `.lean` exports are re-verified in a separate `lean` CLI process. Offline evaluators (`evaluator/`) operate strictly read-only with zero feedback into search.

### 2.2 Explicit Prior & Search-Grammar Disclosure (Refreshed for v4.2)

Table 1 enumerates every human-supplied mechanism vs. autonomously discovered output in v4.2 (explicitly noting v4.2 removals of prior shortcuts):

| Component | Human-Supplied Mechanism / Inductive Bias | Autonomously Discovered / Verified in v4.2 |
|---|---|---|
| Inductive types | Constructor arity tuples `(0,1)`, `(0,2)`, etc. (`Sort 1` inductives) | Concrete type declarations (`MG.Type.*`) |
| Recursive ops | 3 distinct `T.rec.{1}` grammars: `G1_left_rec`, `G2_right_rec`, `G3_nested_accum` (higher-order motive `fun _ => T -> T`) | Specific non-trivial recursive definitions (`MG.Op.*`) |
| Equational proofs & lemmas | Structural induction (`T.rec.{0}`), β/ι-reduction, congruence, impasse subgoal extraction + Boyer-Moore common-subterm generalization | Concrete Lean Core AST proofs (`MG.VT.*`) & auxiliary lemmas (`MG.VLem.*`) |
| Quotient concepts | Behavioral partition detection, bounded recursive normalizer search (`<=8,000` cands), idempotence/congruence/quotient-op verification pipeline | Normalizers `phi` (`MG.Concept.*`), `98` two-sided quotient algebras (`MG.Quot.*`), `341` Lean-refuted Law Elevations, `89/89` lifted proofs |
| `Prop` relations & orders | General bottom-up `Prop` enumerator (Depth-1 & Depth-2: `Eq`, `Exists`, `forall`, `Not`, `And`, `exists_and`, `forall_imp`); **schema-agnostic** algebraic antisymmetry prover (**`(0,1)` Nat-add hardcode deleted in v4.2**) | `796` observationally distinct relations (`+79` depth-2-only), `8` partial orders across `(0,1)/(0,1,1)/(0,1,1,1)/(0,2)`, `10–11` non-symmetric preorders (`NotSymm_*`), `15` equivalences |
| Higher-order predicates | Dependent-telescope Plotkin anti-unification over `KnowledgeDB` types (**fixed 5-arg `(A,B,f,g,h)` role table deleted in v4.2**); arity-agnostic BFS composition search | `10` variable-arity polymorphic predicates (`arities [3, 4, 5, 7]`), `6` generic composition theorems (`single_carrier` & `two_carrier`), `38` 1-step instantiations |
| Abstract theories & proving | Structural `TheoryBundler`, `D1` catalog lookup, `D2` goal-directed abstract BFS rewriting, `D3`/`D4` hybrid/unified budget-matched provers | Abstract bundles (`MG.Theory.*`), internal theorems (`MG.TThm.*`), compiled abstract proof chains, multi-order break-even curves |
| Existentials | Abstracting nullary constructors in proved `∀ x, P(c, x)` via `Exists.intro` | Formalized existential witnesses (`MG.VEx.*`) — *not* novel witness synthesis |

*Remaining Autonomy Boundary*: While v4.2 removes all domain-specific prover shortcuts and fixed predicate binder templates, the meta-level discovery algorithms themselves (behavioral partition detection, Plotkin anti-unification, composition goal meta-schema) remain human-designed (Level 4 autonomy; inventing new concept-formation rules themselves—Level 5—remains open).

---

## 3. Core v4.2 Methodology

### 3.1 Autonomous Quotient Algebra Discovery, Law Elevation & Global Unified MDL
Implemented in [engine/quotient_algebra.py](../engine/quotient_algebra.py) and [engine/concept_invention.py](../engine/concept_invention.py):
- **Quotient Formalization Pipeline**: Given a synthesized binary op $f : T \to T \to T$ and minimal behavioral normalizer $\phi : T \to T$ (whose full bidirectional equivalence $\phi(a)=\phi(b) \iff \forall y, f(a,y)=f(b,y)$ was proved `47/47` in v4.1), v4.2 attempts zero-axiom `F1` proofs of:
  1. **Idempotence** (`MG.Quot.Idem_*`): $\forall x,\ \phi(\phi(x)) = \phi(x)$, identifying $\mathrm{Im}(\phi) = \mathrm{Fix}(\phi) \cong T/{\sim}$.
  2. **Two-Sided Congruence** (`MG.Quot.Cong2_*`): $\forall x\,y,\ \phi(f(\phi(x), \phi(y))) = \phi(f(x, y))$ (with fallback synthesis of a two-sided normalizer $\phi_{\leftrightarrow}$ if one-sided $\phi$ fails right congruence). Every concept is strictly classified into `two_sided_quotient_algebra`, `left_congruence_only`, or `non_idempotent_normalizer`.
  3. **Induced Quotient Operation & Law Elevation**: Defines $\bar{f}(x, y) := \phi(f(x, y))$ (`MG.Quot.Op_*`), tests algebraic laws (`assoc`, `comm`, `idem_op`, `left_id_c*`, `right_id_c*`, `left_absorb_c*`, `right_absorb_c*`) on $\bar{f}$, and compares against raw $f$. A **Law Elevation** is recorded *only* when $\bar{f}$ has a zero-axiom Lean proof of the law AND raw $f$ has an explicit finite counterexample formalized as a zero-axiom Lean refutation theorem (`MG.Quot.RawRefute_*`).
  4. **Quotient-Lifted Proving**: Lifts proved $\bar{f}$ laws + $\phi$ congruence to prove $\phi(\mathrm{lhs}) = \phi(\mathrm{rhs})$ and raw $f(\mathrm{lhs}, z) = f(\mathrm{rhs}, z)$ goals with **zero structural induction**.
- **Exact Global Unified MDL & Set-Cover Optimizer**: Fixing v4.1's per-op summing and silent unresolved-ref skips, `compute_transitive_dep_closure_mdl(..., strict=True)` asserts `unresolved_refs == 0`. `compute_global_unified_mdl_and_pareto` computes the exact global union $L(\bigcup_i \mathrm{Dep}^*(P_i))$ across all ops (never double-counting shared lemmas), runs greedy + 1-swap Set-Cover subset selection over concepts, and reports three transparent metrics: (i) shared-goal global union closure AST, (ii) full constructed library AST, and (iii) the **Pareto frontier** (theorems proved vs. fixed global AST budget).

### 3.2 Zero-Shortcut Generic Algebraic Prover & Depth-2 `Prop` Grammar
Implemented in [engine/prop_relations.py](../engine/prop_relations.py):
- **Generic Antisymmetry Prover**: Deletes all `arity_sig == (0, 1)` and `branch_templates` hardcodes (enforced by static AST audit in [tests/test_v42_prop_generic.py](../tests/test_v42_prop_generic.py)). For any existential order $R(x,y) \iff \exists z, f(x,z)=y$ on *any* schema, it automatically proves four generic zero-axiom lemmas—associativity, right identity $e$, generic left cancellation (via `T.rec.{0}` + arbitrary-arity path projectors via `T.rec.{1}`), and generic zero-sum-free ($f(a,b)=e \to a=e$ via `T.rec.{0}` constructor disjointness)—and combines them into a single schema-agnostic antisymmetry proof term.
- **Depth-2 `Prop` Combinators**: Extends bottom-up formula enumeration (`grammar_depth=2`) with capture-free relational composition / joinability (`exists_and`: $\exists w, P(x,w) \land Q(w,y)$) and universal-implication specialization preorders (`forall_imp`: $\forall w, P(x,w) \to P(y,w)$), with full finite-sample deduplication and zero-axiom Lean formalization.

### 3.3 Dynamic-Signature Dependent Telescope Anti-Unification
Implemented in [engine/dynamic_ho_predicates.py](../engine/dynamic_ho_predicates.py):
- Deletes v4.1's fixed 5-argument `(A, B, f, g, h)` role mapping (enforced by static audit in [tests/test_v42_dynamic_ho.py](../tests/test_v42_dynamic_ho.py)).
- Given any heterogeneous pool of concrete Lean theorems, performs Plotkin anti-unification over theorem bodies AND fixed-point recursive anti-unification over the Lean types of generalized constants queried from `KnowledgeDB`, emitting dependency-ordered dependent telescopes deduplicated up to alpha-equivalence.
- Synthesizes generic polymorphic composition proofs for both **two-carrier** predicates ($P\ A\ B\ s_A\ s_B\ h \to P\ B\ C\ s_B\ s_C\ k \to P\ A\ C\ s_A\ s_C\ (k \circ h)$) and **single-carrier** endomorphism predicates ($P\ A\ s\ h \to P\ A\ s\ k \to P\ A\ s\ (k \circ h)$) via arity-agnostic equational BFS, implication chaining, and `MG.F1.And` elimination/introduction.

### 3.4 Goal-Directed Abstract Provers (`D1`–`D4`) & Level-3 Cross-Grammar `QuickSpec-2-Faithful`
Implemented in [engine/abstract_prover.py](../engine/abstract_prover.py) and [engine/level3_grammars.py](../engine/level3_grammars.py):
- **`D1`–`D4`**: Upgrades `D1` (fixed catalog lookup) to **`D2`** (lifts concrete goal to matched abstract theory, runs bounded bidirectional equational BFS over abstract axioms + abstract theorems, compiles the multi-step rewrite chain into a zero-axiom Lean 4 proof term), **`D3`** (transfers matched abstract theorems into the concrete lemma pool and runs `B` under the exact same wall-clock budget), and **`D4`** (dynamically allocates budget across `D1` $\to$ `D2` $\to$ `D3`).
- **Level-3 Evaluation Taxonomy**: Distinguishes Level-1 (standard schemas), Level-2 (hash-seeded schemas within the same left-recursive grammar), and **Level-3 (genuinely distinct recursion grammars)**: `G1_left_rec`, `G2_right_rec` (recursion on 2nd arg), and `G3_nested_accum` (tail-recursive accumulators using higher-order motive `fun _ => T -> T` and generalized-motive induction).
- **`QuickSpec-2-Faithful`**: Bottom-up size-ordered conjecture generator with a `BackgroundTheoryNormalizer` (oriented + ordered-symmetric rewrite rules and congruence-closure pruning of redundant equations) evaluated under **matched TOTAL wall-clock budgets** (discovery + concept invention + held-out proving combined).

---

## 4. Experimental Results

All v4.2 experiments ran on Lean `4.24.0` + Python `3.12` (Windows Native, Ryzen 9 7940HS, 32 GB RAM) with **`used_axioms == []`**, **`false_accepted == 0`**, and **`100.0%` independent `lean` CLI pass** on all exported Lean files. All snapshots are archived in [docs/snapshots/v4_2_2026-12-14/](snapshots/v4_2_2026-12-14/).

### 4.1 Autonomous Quotient Algebra Discovery, Law Elevation & Global Unified MDL (`36` Schemas)
Executed in [experiments/run_v42_quotient_and_mdl.py](../experiments/run_v42_quotient_and_mdl.py) across `36` schemas (`6` standard + `30` fresh, `355` binary ops, `674.89s`, `lean_cli_verified = True`, `unresolved_refs = 0`; [quotient_mdl_report.md](snapshots/v4_2_2026-12-14/quotient_mdl_report.md)):

| Quotient Metric / Law Kind | Count | Verification Status |
|---|---:|---|
| Binary ops evaluated / Concepts discovered | 355 / 305 | Zero-axiom `F1`, CLI `PASS` |
| **`two_sided_quotient_algebra`** (idem + two-sided cong.) | **98** | `MG.Quot.Idem_*` + `MG.Quot.Cong2_*` |
| `left_congruence_only` / `non_idempotent_normalizer` | 72 / 135 | Strict structural classification |
| **Total Law Elevation events** ($\bar{f}$ proved, raw $f$ refuted) | **341** | **341/341** zero-axiom Lean raw refutations |
| — **In true `two_sided_quotient_algebra`** | **164** | **Includes all `14/14` associativity elevations** |
| — In `left_congruence_only` / `non_idempotent_normalizer` projected ops | 41 / 136 | Non-quotient projected-op elevations (`177`) |
| — Breakdown by law kind (`assoc` / `idem_op` / `right_id` / `right_absorb`) | 14 / 53 / 89 / 185 | `right_id`: `36+26+15+8+4`; `right_absorb`: `104+48+24+5+4` |
| **Conditional lifted goals** (generated from elevated $\bar{f}$ laws) | **89 / 89 (100.0%)** | vs. **`31 / 89 (34.8%)`** baseline ind (`56` true quot. / `33` non-idem) |

**Exact Global Unified MDL & Pareto Frontier (`5,780` deduplicated Lean declarations, `unresolved_refs = 0`)**:

| Strategy | Shared-Goal Proofs AST | Global Dep Closure AST | Total Shared-Goal MDL AST | Delta vs. Baseline | Max Theorems Proved (Pareto) |
|---|---:|---:|---:|---:|---:|
| Baseline (Concrete Lemmas + Ind) | 98,932 | 105,752 | **204,684** | 0 (`1.000×`) | 1,286 (`204,684` AST) |
| Per-Proof Greedy Concept (All 305) | 98,648 | 106,514 | 205,162 | -478 (`1.002×`) | — |
| **Global Set-Cover Optimized** | 98,932 | 105,752 | **204,684** | **+0** (`0/305` kept) | — |
| **Concepts + Quotients (Full Frontier)** | — | — | — | — | **1,357 (`+71` new thms; `226,774` AST)** |

*Full constructed library AST*: `563,476` library-only (`662,408` with proofs).  
**Key Scientific Conclusion**: Under exact global transitive-closure MDL with zero unresolved references, quotient concepts do *not* compress proofs of already-baseline-solvable goals (`+0` AST optimal). Their genuine mathematical value is **algebraic law elevation** (`164` verified elevations on true two-sided quotient algebras including all `14/14` non-associative $\to$ associative quotients, plus `177` on projected normalizer ops) and **expanding the unbiased Pareto provability frontier** (`1,286 → 1,357`, `+71` net new held-out goals; while conditional lifted goals reach `89/89` vs. `31/89`).

*(For continuity with v4.1: on `12` schemas / `89` ops / `1,258` equations, `47/47` concepts proved full bidirectional equivalence and `Concept+Fallback` improved solve rate from `680/1,258 = 54.1%` to `722/1,258 = 57.4%`, `+42` eqs; [v41_concept_rigor_report.md](snapshots/v4_1_2026-12-14/v41_concept_rigor_report.md).)*

---

### 4.2 Zero-Shortcut Generic `Prop` Depth-2 Ablation & Dynamic-Signature Higher-Order Predicates

#### 4.2.1 Generic Algebraic Antisymmetry & Depth-1 vs. Depth-2 `Prop` Ablation (`12` Schemas)
Executed in [experiments/run_v42_prop_depth2.py](../experiments/run_v42_prop_depth2.py) (`12` schemas including `(0,1)`, `(0,1,1)`, `(0,1,1,1)`, `(0,2)`, `(0,1,2)`, `(0,2,2)`, `274.19s`, CLI `PASS` on both arms, `used_axioms == []`; [prop_depth2_report.md](snapshots/v4_2_2026-12-14/prop_depth2_report.md)):

| Metric | Depth-1 | Depth-2 | Delta |
|---|---:|---:|---:|
| Candidates enumerated | 3,837 | 4,259 | +422 |
| Observationally distinct survivors | 717 | **796** | **+79** |
| Lean-defined relations (quota-capped/schema) | 427 | 432 | +5 |
| **New depth-2-only Lean-defined relations** | 0 | **79** | **+79** |
| Partial orders (`antisymm`, zero Nat hardcodes) | 8 | 8 | +0 |
| Non-symmetric preorders (`NotSymm_*` proved) | 11 | 10 | -1 |
| Equivalences | 15 | 15 | +0 |
| Wall-clock time (s) | 141.58 | 132.57 | -9.01 |

Unit tests ([tests/test_v42_prop_generic.py](../tests/test_v42_prop_generic.py)) statically enforce zero `(0,1)` / `branch_templates` hardcodes and verify the exact same schema-agnostic antisymmetry prover across `(0,1)` Nat-add, `(0,1,1)` binary-string prefix order, `(0,1,1,1)` ternary-string prefix order, and `(0,2)` binary-tree right-spine grafting. Depth-2 adds `79` new Lean-defined relations (`exists_and` joinability/composition and `forall_imp` specialization preorders) at negligible runtime overhead, but adds **`+0` new partial orders (`8 → 8`) and `+0` new equivalences (`15 → 15`)** while per-schema definition quotas slightly reduce non-symmetric preorders (`11 → 10`)—an honest yield/quality trade-off where many depth-2 survivors are image-restricted or specialization preorders rather than new partial orders.

#### 4.2.2 Dynamic-Signature Dependent Telescope Anti-Unification (`8` Schemas)
Executed in [experiments/run_v42_dynamic_ho.py](../experiments/run_v42_dynamic_ho.py) (`8` schemas, `140` heterogeneous concrete theorems, `480` Lean decls, `10.39s`, `zero_axioms = True`, `lean_cli_verified = True`; [dynamic_ho_report.md](snapshots/v4_2_2026-12-14/dynamic_ho_report.md)):

| Predicate | Inferred Arity | Carriers | Inferred Dependent Telescope | Instances | Comp. Proved | Comp. Mode | 1-Step Insts |
|---|---:|---:|---|---:|---|---|---:|
| `MG.DynPred.P_0003` | **3** | 1 | `(T0 : Type) (v0 : T0 -> T0) (v1 : T0 -> T0 -> T0)` | 20 | **True** | `single_carrier` | 10 |
| `MG.DynPred.P_0004` | **3** | 1 | `(T0 : Type) (v0 : T0 -> T0) (v1 : T0 -> T0)` | 20 | **True** | `single_carrier` | 10 |
| `MG.DynPred.P_0005` | **5** | 2 | `(T0 T1 : Type) (v0 : T0->T0->Prop) (v1 : T1->T1->Prop) (v2 : T0->T1)` | 11 | **True** | `two_carrier` | 9 |
| `MG.DynPred.P_0006` | **5** | 2 | `(T0 T1 : Type) (v0 : T0->T0->T0) (v1 : T1->T1->T1) (v2 : T0->T1)` | 11 | **True** | `two_carrier` | 9 |
| `MG.DynPred.P_0007` | **5** | 2 | `(T0 T1 : Type) (v0 : T0->T0) (v1 : T1->T1) (v2 : T0->T1)` | 10 | **True** | `two_carrier` | 0 |
| `MG.DynPred.P_0008` | **7** | 2 | `(T0 T1 : Type) (v0 : T0->T0) (v1 : T1->T1) (v2 : T0->T0->T0) (v3 : T1->T1->T1) (v4 : T0->T1)` | 8 | **True** | `two_carrier` | 0 |
| `P_0001/02/09/10` | **4** | 2 | Single-side preservation shapes (e.g., `(T0 T1) (v0 : T0->T0->T0) (v1 : T0->T1)`) | 60 | False | `None` | 0 |

From one mixed pool (`71` binary cross-type, `10` unary hom, `20` unary endo, `20` binary endo, `11` relation monotone maps, `8` two-op homs), a single signature-agnostic anti-unifier autonomously recovers **`10` predicates across arities `[3, 4, 5, 7]`** and synthesizes **`6` generic polymorphic composition theorems** + **`38` 1-step composed theorems** (including relation-preserving monotone map composition `P_0005` and 7-binder 2-op structure homomorphism composition `P_0008`).

---

### 4.3 Goal-Directed Abstract Proving (`D1`–`D4`) & 20-Permutation Break-Even Distribution
Executed in [experiments/run_v42_d1_d4_transfer.py](../experiments/run_v42_d1_d4_transfer.py) (`906.23s`, `cli_verified = True`, `used_axioms == []`, `false_accepted = 0`; [d1_d4_transfer_report.md](snapshots/v4_2_2026-12-14/d1_d4_transfer_report.md)):

#### 4.3.1 Part 1: 8-Condition Unbiased Independent Transfer (`210` Targets, `12` Unseen Schemas, `1.5s` Matched Budget)

| Condition | Solved | Solve Rate | Wall Time (s) | Mean Proof AST Nodes |
|---|---:|---:|---:|---:|
| `A` (Induction only) | 40 / 210 | 19.0% | 0.97 | 185.7 |
| `B` (Induction + concrete lemmas) | **89 / 210** | **42.4%** | 13.79 | 121.4 |
| `C` (Local concrete rewrite) | 72 / 210 | 34.3% | 5.41 | 98.1 |
| `E` (Concrete bounded rewrite) | 66 / 210 | 31.4% | 2.78 | 91.0 |
| `D1` (Fixed abstract catalog lookup, v4.1) | 0 / 210 | 0.0% | 0.02 | — |
| **`D2` (Goal-directed abstract BFS rewrite)** | **17 / 210** | **8.1%** | 1.57 | 124.4 |
| **`D3` (Transferred thms + concrete lemmas + ind)** | **89 / 210** | **42.4%** | 14.74 | 121.4 |
| **`D4` (Dynamic unified: `D1 → D2 → D3`)** | **89 / 210** | **42.4%** | 16.12 | 125.9 |

*Exact Two-Sided McNemar & 2,000-Resample Paired Bootstrap 95% CIs* (`D4` breakdown: `D1=0, D2=17, D3=72, none=121`):
- **`D2 vs D1`** (`17` vs `0`, discordant `(17, 0)`): **`+8.10 pp [+4.76, +11.90]`**, exact two-sided McNemar **$p = 2^{-16} \approx 1.53 \times 10^{-5}$**.
- **`D4 vs E`** (`89` vs `66`, discordant `(23, 0)`): **`+10.95 pp [+7.14, +15.24]`**, exact two-sided McNemar **$p = 2^{-22} \approx 2.38 \times 10^{-7}$**.
- **`D2 vs E`** (`17` vs `66`, discordant `(1, 50)`): **`-23.33 pp [-29.05, -17.62]`**, exact two-sided McNemar **$p = 52 \cdot 2^{-50} \approx 4.62 \times 10^{-14}$**.
- **`D3 vs B` & `D4 vs B`** (`89` vs `89`, discordant `(0, 0)`): `+0.00 pp`, $p = 1.0$.

**Interpretation**: Replacing fixed-catalog lookup (`D1 = 0%`) with goal-directed abstract rewriting (`D2`) yields a statistically significant rescue (`0% → 8.1%`, $p = 1.53 \times 10^{-5}$), proving 17 unseen complex goals purely via compiled multi-step abstract rewrite chains in Lean 4 (note: v4.1's `0 vs 40` McNemar p-value is corrected to exact two-sided $2^{-39} \approx 1.82 \times 10^{-12}$). Crucially, however, **all `17` `D2`-solved targets were a strict subset of `B`'s `89` solved targets** (`D3/D4 vs B` discordant `(0, 0)`), because many unseen concrete operations did not match the 6 small training bundles; `D3`/`D4` integrate abstract and concrete proving without regressing relative to `B`, but do not yet expand total recall beyond `B`.

#### 4.3.2 Part 2: 20-Permutation $K = 1 \dots 100$ Break-Even Distribution & Non-Oracle Base-Axiom Audit
Across `K = 100` distinct unseen schemas (`D: 428` proved, `E: 416` proved; theory formation `5.02s`) evaluated over **`20` random schema-order permutations**:
- **Marginal & Shared-Base End-to-End Break-Even $K^*$**: **`100.0%` (`20/20`)** of orderings cross at **`median K* = 47.0`**, **IQR `[44.0, 51.25]`**, range `[39, 57]` (confirming v4.1's single-order `K=44` sits at the 25th percentile).
- **Honest Negative Finding on Bypassing the `97%` Base-Axiom Bottleneck**: Testing **true non-oracle** bundle-guided direct induction (zero access to `u_all_thms`; screening all `6` bundles against all compatible op tuples and charging declaration, op synthesis, screening, and all failed+succeeded induction checks) runs in `0.475s`/schema vs. `5.128s` (`10.79×` faster, `1,067/2,484` candidate axioms proved), **yet matches `0` complete bundles**! Because harder bundle axioms (e.g., associativity, left-commutativity) require auxiliary impasse auto-lemmas (`MG.VLem.*`) produced during concrete exploration, naive non-oracle skipping of base discovery fails to certify complete abstract instances—confirming that accelerating *lemma-assisted* base-axiom verification remains the primary open systems bottleneck.

---

### 4.4 High-Power Level-3 Cross-Grammar Benchmark vs. `QuickSpec-2-Faithful` (`60` Schemas)
Executed in [experiments/run_v42_level3_quickspec.py](../experiments/run_v42_level3_quickspec.py) across **`60` schemas** (`20` `G1_left_rec`, `20` `G2_right_rec`, `20` `G3_nested_accum`; `1,160` held-out equations; matched `20.0s` **total** wall-clock budget per schema per method; `180/180` independent Lean CLI `PASS`, `used_axioms == []`; [level3_quickspec_report.md](snapshots/v4_2_2026-12-14/level3_quickspec_report.md)):

| System | Overall Held-Out (`1,160` eqs) | `G1_left_rec` (`360`) | `G2_right_rec` (`400`) | `G3_nested_accum` (`400`) | Discovery Thms | Concepts | BG-Pruned | Mean Wall (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`QuickSpec_2_Faithful`** | **702 / 1,160 (60.52%)** | 212 (58.89%) | 280 (70.00%) | 210 (52.50%) | 1,991 | 0 | 5,165 | 6.08 |
| `MG_v3_Gen` | 701 / 1,160 (60.43%) | 211 (58.61%) | 280 (70.00%) | 210 (52.50%) | 2,132 | 0 | 4,860 | 6.46 |
| `MG_v4_Concept` | 701 / 1,160 (60.43%) | 211 (58.61%) | 280 (70.00%) | 210 (52.50%) | **2,159** | **18** (`7/5/6`) | 4,888 | 6.62 |

- **Overall Pairwise (`MG_v4_Concept` vs. `QuickSpec_2_Faithful`)**: **`0W–1L–59T`**, mean diff `-0.0008 [-0.0025, +0.0000]`, exact two-sided sign-test **$p = 1.0000$**, Wilcoxon $p = 0.3173$.
- **Diagnostic Breakdown & Scientific Takeaway**: Across the `60` schemas, `2` (`fresh_G1_04 (0,3)`, `fresh_G1_05 (0,3,3)`) yielded `0` held-out eqs and `17/58` non-empty schemas hit `0/20` across all three systems (shared arity-3 `congr_arg3` bottleneck). Among the `12` schemas where `MG_v4_Concept` formalized concepts (`18` total), `5/12` were already at `20/20` ceiling under `MG_v3_Gen` and `4/12` were at `0/20`, explaining `MG_v4_Concept` vs. `MG_v3_Gen` parity (`701 vs. 701`, `0W–0L–60T`). Once QuickSpec-2's genuine background-theory equational pruning (`5,165` redundant equations pruned) is faithfully implemented under matched total budgets at high power (`n=60`, 3 distinct grammars), `QuickSpec_2_Faithful` matches MathGenesis on generic held-out equational solving. MathGenesis's distinct contribution is **not** beating QuickSpec-2 on generic equational proving, but **autonomously inventing structural concepts across all 3 grammars** (`7` on `G1`, `5` on `G2`, `6` on tail-recursive `G3_nested_accum`) that yield verified quotient algebras and Law Elevations (§4.1).

---

### 4.5 Prior Core Findings Retained (Track 1 Ablation & Track 5 Bidirectional Entailment)
- **Track 1 6-Condition Ablation (`v3.2`, `250` proposals, `100%` CLI `PASS`)**: `R0` `0%` $\to$ `R1` (ind) `63 (25.2%)` $\to$ `R1b` (+reuse) `75 (30.0%)` $\to$ `R2a` (+subgoal) `85 (34.0%)` $\to$ **`R2b` (+generalization) `179 (71.6%)`** (`+41` auto-lemmas = `220` total, cutting induction attempts `-26.9%` `1,134 → 829` and wall time `12.06s → 10.25s`) $\to$ `R2c` (+abstraction) `179 (71.6%)`. Generalization drives exploration yield; abstraction is orthogonal.
- **Track 5 Bidirectional 4-State Entailment & Cross-Grammar Variety Spectrum (`v3.3`/`v4.0`, `636` 1-op theories, `0` undetermined, `0` eval errors)**: `5/6 (83.3%)` `Reality-C R2` theories are strictly weaker (`entailed_by_ref_only`) than `Semilattice`, directly explained by **`100.0%` (`28/28`) variable-set preservation** vs. `77.1%` in Stage 1 finite tables (`30/53 = 56.6%` unique incomparable; cluster-bootstrap 95% CI `[23.7%, 31.4%]`). Under `non_recursive_case` (`v4.0`), `8/8` bundles collapse strictly to `Semilattice/UnaryIdempotent`, confirming grammar class strongly shapes recovered varieties.

---

## 5. Discussion: Falsification Summary & Limitations

### 5.1 Updated Null-Hypothesis Verdicts (v4.2)

| Null Hypothesis | Empirical Verdict in v4.2 |
|---|---|
| **H0-1** (Abstract theories add nothing over concrete lemmas) | **Refuted for true two-sided quotient Law Elevation (`164` true quotient elevations incl. `14/14` `assoc`, `+71` unbiased Pareto theorems) and goal-directed `D2 vs D1` (`8.1%` vs. `0%`, $p=1.53 \times 10^{-5}$)**; **not rejected** for `D3/D4 vs B` solve rate (`42.4%` vs. `42.4%`, `(0,0)`, $p=1.0$) or pure shared-goal MDL compression (`+0` AST). |
| **H0-2** (Variety spectrum is a grammar artifact) | **Supported**: `100%` var-set preservation drives `Semilattice` entailment in `Reality-C`, and `non_recursive_case` collapses `8/8` to `Semilattice/UnaryIdempotent`. |
| **H0-3** (Neural networks are unnecessary for task ordering) | **Not rejected under rigorous 2-level hierarchical bootstrap + Holm–Bonferroni** across `1,100` unique worlds (Appendix B: `MLP vs Linear` Holm $p=0.107$, `MPNN vs Random` Holm $p=0.369$ — inconclusive). |
| **H0-4** (Non-reducible Stage 1 theories are known algebra) | **Reframed** via 4-state bidirectional entailment (`30/53` unique Stage 1 incomparable with 7 reference varieties; concrete models include $C_2$ and simple non-associative magmas). |
| **H0-5** (Concept discovery is only hardcoded templates) | **Substantially refuted** at Level 4: zero Nat-add hardcodes (`8` partial orders across 4+ arity families), zero fixed 5-arg HO binder shapes (`10` predicates across arities `[3,4,5,7]`, `6` generic composition proofs), `98` two-sided quotient algebras with `341` Law Elevations. **Open** at Level 5 (inventing concept-formation meta-rules themselves). |
| **H0-6** (Abstraction worsens total cost) | **Empirically resolved**: marginal & shared-base end-to-end transfer crosses at **`median K* = 47.0` (IQR `[44.0, 51.25]`, `20/20` permutations)**, while naive non-oracle skipping of concrete auto-lemma discovery matches `0` complete bundles—confirming that accelerating lemma-assisted base-axiom verification remains the dominant end-to-end bottleneck. |

### 5.2 Key Limitations
1. **No Pure AST Compression on Already-Solvable Goals**: Even globally optimal Set-Cover selection keeps `0/305` concepts on already-baseline-solvable goals (`+0` AST); concept overhead only pays off via Law Elevation and Pareto coverage expansion (`+71` new theorems).
2. **Parity with `QuickSpec-2-Faithful` on Generic Equational Solving**: On generic held-out equations across 3 grammars (`n=60`), faithful QuickSpec-2 pruning matches MathGenesis (`60.52%` vs. `60.43%`).
3. **Finite-Sample Deduplication in `Prop` Enumeration**: Observational deduplication over finite samples cannot guarantee carrier-wide semantic distinctness; reported survivor counts (`796`) are observationally distinct candidates.
4. **Level-5 Meta-Rule Autonomy**: Inventing *new* concept-formation schemes (beyond behavioral quotients, `Prop` enumeration, and Plotkin anti-unification) remains future work.

---

## 6. Related Work

- **AM / Eurisko** (Lenat, 1977; 1983) & **HR** (Colton et al., 1999; 2002): Pioneered automated concept and theory formation using heuristic production rules and interestingness measures; MathGenesis enforces a library-free Lean 4 `prelude` kernel with zero intrinsic interestingness proxies and zero axioms.
- **IsaCoSy / IsaScheme** (Johansson et al., 2010; Montano-Rivas et al., 2012) & **QuickSpec / HipSpec / Hipster** (Claessen et al., 2013; Johansson et al., 2014; Smallbone et al., 2017): Established observational conjecture generation and inductive theory exploration. We directly benchmark a faithful QuickSpec-2 pruning baseline across `60` schemas and `3` recursion grammars (§4.4), isolating autonomous quotient algebra discovery and dynamic higher-order anti-unification as MathGenesis's orthogonal contributions.
- **DreamCoder** (Ellis et al., 2020): Wake-sleep MDL library learning; our exact global unified transitive-closure MDL audit (§4.1) demonstrates that strict Lean proof-term compression diverges from coverage expansion on small equational banks.
- **Equational Theories Project** (Tao et al., 2025), **Intrinsic-Motivation Formal Discovery** (Poesia et al., 2024; Tsoukalas et al., 2025), **`egg`** (Willsey et al., 2021), & **LLM Provers** (Yang et al., 2023; Xin et al., 2024): Complementary formal-discovery and proof-automation lines; MathGenesis targets the strictly library-free, zero-pretrained-weights regime.

---

## 7. Reproducibility & Artifact Checklist

- **Environment**: Lean `v4.24.0` ([lean-toolchain](../lean_backend/lean-toolchain)), Python `3.12` via `uv` ([pyproject.toml](../pyproject.toml)), Ubuntu CI in [.github/workflows/ci.yml](../.github/workflows/ci.yml).
- **v4.2 Snapshots**: [docs/snapshots/v4_2_2026-12-14/](snapshots/v4_2_2026-12-14/) (`quotient_mdl_*`, `d1_d4_transfer_*`, `level3_quickspec_*`, `prop_depth2_*`, `dynamic_ho_*`, `track3_hierarchical_*`). Prior snapshots preserved in `docs/snapshots/v4_1_2026-12-14/`, `v4_0_2026-12-14/`, `audit_v32_2026-12-13/`, `overnight_v3_2026-12-13/`.
- **Automated Tests**: `uv run pytest tests/ -q` (`81` tests across all v3–v4.2 suites, including static zero-hardcode audits).

---

## 8. Conclusion

Project MathGenesis v4.2 demonstrates that a strictly library-free, zero-axiom Lean 4.24.0 explorer—with all hidden domain shortcuts removed—can autonomously discover **`98` two-sided quotient algebras**, **`164` true two-sided quotient Law Elevations** (including all `14/14` non-associative $\to$ associative quotients, plus `177` projected-op elevations), **`79` depth-2 `Prop` relations**, and **`10` variable-arity polymorphic predicates (`arities [3,4,5,7]`) with `6` generic composition proofs**. Equally importantly, our high-power falsification suites clarify the exact empirical boundaries of abstraction: quotient concepts expand the unbiased Pareto provability frontier (`+71` theorems) rather than compressing already-easy proofs (`+0` global Set-Cover AST); goal-directed abstract rewriting rescues `D1` (`0% → 8.1%`) while `D3/D4` do not yet exceed `B` (`42.4%`, `(0,0)`) and honest 20-permutation break-even occurs at `median K* = 47.0` (with naive non-oracle skipping of concrete auto-lemma discovery matching `0` bundles); and a faithful QuickSpec-2 baseline matches MathGenesis on generic held-out equational solving across 60 multi-grammar schemas (`60.52%` vs. `60.43%`), pinpointing structural concept formation as MathGenesis's true scientific niche.

---

## Appendix A: Secondary Track 2 — Finite-World Budgeted CEGAR & Exact BFS Baseline

In `Reality-B` finite transition worlds (`35` unique worlds across `14` state-by-budget cells, `260/260` CLI `PASS`, [run_audit_track2_matrix.py](../experiments/run_audit_track2_matrix.py)), invariant reuse (`C2` vs. `C1`) yields `58W–0L–72T` with gains up to `+23.75 pt` (`16st`, budget `5–6`) and `+22.50 pt` (`24st`, budget `8`). Because finite-graph reachability is solvable in $O(n+m)$ via standard BFS, [run_v40_track2_bfs_baseline.py](../experiments/run_v40_track2_bfs_baseline.py) (`210/210` CLI `PASS`) benchmarks `BFS_Direct` and `BFS_Cached` including full zero-axiom Lean `F1` proof-term generation: exact BFS solves `100.0%` of worlds, while cross-task invariant caching (`BFS_Cached`) still cuts end-to-end Lean proof-generation time by **`49%–54%`** (`469.4ms → 239.0ms` at 24 states) and proof MDL by **`41%–52%`** (`9,750 → 4,947` AST).

## Appendix B: Secondary Track 3 — Two-Level Hierarchical Bootstrap Re-Analysis (`1,100` Unique Worlds)

To properly account for model-seed clustering across `10` training seeds $\times$ `110` unique unseen `Reality-B` worlds/seed (`1,100` unique worlds, `250/250` CLI `PASS`) and family-wise error across all `10` pairwise comparisons, [experiments/run_v42_track3_hierarchical_stats.py](../experiments/run_v42_track3_hierarchical_stats.py) ([track3_hierarchical_report.md](snapshots/v4_2_2026-12-14/track3_hierarchical_report.md)) runs a **10,000-iteration 2-level hierarchical bootstrap (Level 1: seeds; Level 2: paired worlds within seed)** with **Holm–Bonferroni FWER adjustment** ($\alpha = 0.05$):

| Pooled 1,100-World Comparison | Mean Diff | Hierarchical 95% CI | Unadj. $p$ | Holm–Bonferroni $p$ | Verdict (Never Calling Non-Sig. a "Tie") |
|---|---:|---|---:|---:|---|
| `MLP vs Random` | +3.64 pt | `[+2.86, +4.46]` | 0.0002 | **0.0020** | Significant (`MLP > Random`) |
| `Linear vs Random` | +3.20 pt | `[+2.42, +4.03]` | 0.0002 | **0.0020** | Significant (`Linear > Random`) |
| `MLP vs Static` | +1.95 pt | `[+1.45, +2.52]` | 0.0002 | **0.0020** | Significant (`MLP > Static`) |
| `Linear vs Static` | +1.52 pt | `[+1.01, +2.08]` | 0.0002 | **0.0020** | Significant (`Linear > Static`) |
| `Static vs Random` | +1.69 pt | `[+0.89, +2.50]` | 0.0002 | **0.0020** | Significant (`Static > Random`) |
| `MLP vs Linear` | +0.44 pt | `[+0.06, +0.82]` | 0.0214 | **0.1070** | **Inconclusive** (not significant; not equivalence) |
| `MPNN vs Random` | +1.86 pt | `[-0.38, +3.69]` | 0.0922 | **0.3688** | **Inconclusive** (not significant; not equivalence) |

At `16st_b5` (`500` worlds), `MLP vs Linear` (`+0.63 pt`, hierarchical 95% CI `[-0.03, +1.30]`, unadj. $p=0.0626$, Holm $p=0.3130$) is likewise **inconclusive** once seed clustering and multiple comparisons are properly controlled. Thus, exogenous Lean feedback robustly outperforms `Random` and `Static` heuristics (`Holm p = 0.0020`), while a linear model suffices and neural-network necessity (`H0-3`) is **not rejected**.

---

## References

- Claessen, K., Smallbone, N., & Hughes, J. (2013). QuickSpec: Guessing formal specifications using testing. *TAP 2010 / JFP*.
- Colton, S., Bundy, A., & Walsh, T. (1999). Automatic concept formation in pure mathematics. *IJCAI 1999*, 786–791.
- Colton, S. (2002). *Automated Theory Formation in Pure Mathematics*. Springer.
- Ellis, K., et al. (2020). DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program learning. *PLDI 2021*.
- Johansson, M., Dixon, L., & Bundy, A. (2010). Conjecture synthesis for inductive theories (IsaCoSy). *JAR*, 47(3), 251–289.
- Johansson, M., Rosén, D., Smallbone, N., & Claessen, K. (2014). Hipster: Integrating theory exploration in a proof assistant. *CICM 2014*, 108–122.
- Lenat, D. B. (1977; 1983). Automated theory formation in mathematics (*IJCAI 1977*) / EURISKO (*AIJ*, 21).
- Montano-Rivas, O., et al. (2012). Scheme-based theorem discovery and concept invention (IsaScheme). *ESA*, 39(2), 1637–1646.
- Poesia, G., Broman, D., Haber, N., & Goodman, N. D. (2024). Learning formal mathematics from intrinsic motivation. *NeurIPS 2024 (Oral)*.
- Smallbone, N., Johansson, M., Claessen, K., & Algehed, M. (2017). Quick specifications for the busy programmer (QuickSpec 2). *JFP*, 27, e18.
- Tao, T., et al. (2025). The Equational Theories Project. *arXiv:2512.07087*.
- Tsoukalas, G., et al. (2025). Learning interestingness in automated mathematical theory formation. *NeurIPS 2025*.
- Willsey, M., et al. (2021). egg: Fast and extensible equality saturation. *POPL 2021*.
- Xin, H., et al. (2024). DeepSeek-Prover. *arXiv:2405.14333*.
- Yang, K., et al. (2023). LeanDojo. *NeurIPS 2023*.
