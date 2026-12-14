# MathGenesis: Automated Discovery and Zero-Axiom Certification of Quotient Structures, and the Empirical Limits of Abstraction in Library-Free Lean 4

**Technical Research Paper / Preprint (v4.3 — Audit-Rigorous Quotient Certification & Exact MDL Edition)**  
Date: 2026-12-14 | Suites: `v4.3` Audit-Rigorous Suite + `v4.2` Transfer/Cross-Grammar Suites + `v3.2`–`v4.1`

---

## Abstract

To what extent can a formal exploration system synthesize inductive datatypes and recursive operations, discover quotient algebraic structures, and certify their non-degeneracy and algebraic properties **without access to human mathematical libraries (`Init`/`Std`/`Mathlib`) or pretrained language models**—and when does abstraction actually improve theorem proving or proof compression? We present **Project MathGenesis (v4.3)**, a library-free Lean 4.24.0 (`prelude`-only `Foundation-0`/`Foundation-1`, `used_axioms == []`) + Python exploration framework with strict one-way evaluation isolation and explicit disclosure of all human-supplied search grammars and verification probes.

Following a zero-base external methodological audit of v4.2, v4.3 eliminates data leakage in held-out equations, strictly separates independent held-out evaluation from conditional quotient-lifted goals, replaces greedy MDL heuristics with an **exact connected-component 0-1 global MDL optimizer**, enforces a logically sound **3-state (`Proved`/`Refuted`/`Unknown`)** classification with zero-axiom Lean refutations, certifies non-degeneracy in Lean 4, and commits **100% of evaluation proofs** into the standalone `.lean` export verified by the external `lean` CLI. Across our v4.3 flagship suites (zero axioms `used_axioms == []`, `false_accepted == 0`, `100.0%` independent `lean` CLI pass across all `9,051` committed library + evaluation declarations), we establish four core results:

1. **Zero-Axiom Certified Non-Degenerate Quotient Algebras & Algebraic Classification (`36` schemas, `355` binary ops, `305` concepts)**: Under strict 3-state classification, **`98`** concepts form proved **two-sided quotient algebras** (`70` one-sided-proved/other-unknown, `2` Lean-refuted left-congruence-only, `76` Lean-refuted non-idempotent, `59` unproved/unknown). Zero-axiom Lean 4 non-degeneracy certification (`CertNonConstPhi`, `CertNonConstOp`, `CertNonLeftProj`, `CertNonRightProj`) proves that **`82 / 98 (83.7%)`** are **formally certified non-degenerate** (and `16` are right-projection degenerate; `0` constant or left-projection). Grouping by algebraic structure reveals four families—**`15`** commutative monoids (`(Nat, +)`-like), **`1`** non-commutative free-monoid-like quotient, **`7`** 2-element Boolean semilattices, and **`59`** non-associative magmas (`4` unique finite Cayley isomorphism classes for $|\mathrm{Im}(\phi)| \le 6$). Certified non-degenerate two-sided quotients yield **`116` Law Elevations** (plus `48` on right-projection quotients and `205` on non-two-sided projections; `369/369` backed by zero-axiom Lean raw-$f$ refutations). Crucially, **`13/14` associativity elevations come from right-projection degeneracy**, leaving **`1` true non-degenerate associativity elevation**: a non-associative binary-tree operation (`MG.T004`, `MG.Op.0403`) whose autonomous quotient normalizer extracts left-spine depth.
2. **Formal Zero-Axiom Isomorphism Case Study (`BinTree / ~_phi ≅ (Nat, +, 0)`)**: For that non-associative binary-tree operation, we formally prove in zero-axiom `Foundation-1` (`5` isomorphism/homomorphism theorems + `4` non-degeneracy certificates + raw non-associativity refutation + quotient associativity, independent `lean` CLI `PASS`) that the autonomously discovered infinite quotient algebra is isomorphic as a monoid to $(\mathbb{N}, +, 0)$.
3. **Fair `Q0–Q4` Quotient Discovery Ablation (`12` schemas, `115` ops, `933` zero-leakage Clean held-out equations, `5/5` CLI `PASS`)**: Under identical recursor normalizer syntax spaces and matched candidate budgets (`1,000`/op, requiring non-identity and non-constant maps), direct weak-congruence search (`Q2` random: **`46`** certified non-degenerate quotients, `5` families, `3` `assoc` elevations; `Q3` direct enumeration: **`38`**, `5` families, `42` non-degenerate elevations, `44.9s`) discovers *more* diverse quotient structures than observational behavioral partition guidance (`Q4`: **`35`**, `4` families, `40` elevations, `50.2s`), because `Q4` requires stronger raw left-factoring (`FactorL`). Conversely, on zero-leakage Clean held-out proving over raw $f$, `Q4` achieves **`375/933 (+19)`** vs. `Q2` **`358/933 (+2)`**, `Q3` **`360/933 (+4)`**, and `Q0`/`Q1` **`356/933 (+0)`**—exposing a fundamental trade-off between **structural quotient diversity** and **raw-operation equational rewriting utility**.
4. **Exact 0-1 Global MDL & Empirical Limits of Abstraction**: On strictly separated, zero-leakage Clean held-out equations (`2,951` eqs across `36` schemas), Concepts+Quotients provide only a small raw-operation recall gain (**`1,040 → 1,059`, `+19` eqs [`+0.64 pp`]; `+3` [`+0.10 pp`] from certified non-degenerate quotients**), while conditional quotient-lifted goals are reported separately (`89/89` vs. `31/89`). Because the concept dependency coupling graph decomposes into isolated components (max concept component size `1`, max goal component size `10`), **exact connected-component 0-1 optimization proves global optimality (`is_exact_global_opt = True`)**: keeping **`0/305` concepts (`152,146` AST, `+0` compression)** is globally optimal on short equational banks, with amortization analysis showing `6–7` shared shortened goals per concept are required to break even on dependency overhead (`402–418` AST). Together with `D3/D4` vs. concrete induction+lemmas (`B`: `89/210` vs. `89/210`, `+16.9%` time) and parity with a `QuickSpec`-inspired baseline (`702` vs. `701 / 1,160`), our results rigorously bound where abstraction pays off in library-free formal discovery.

---

## 1. Introduction & Research Questions

Automated theorem provers powered by large human libraries (`Mathlib`, `Isabelle/AFP`) and pretrained LLMs achieve strong benchmark scores, yet leave open two foundational scientific questions: **(1) in a strictly library-free formal kernel without pretrained weights, can an automated explorer synthesize inductive datatypes and operations, discover non-degenerate quotient algebraic structures, and formally certify them with zero axioms?** and **(2) under leak-free evaluation and exact optimization, what are the true empirical limits of abstraction on equational proving and proof compression?**

Answering these questions honestly requires avoiding two common methodological pitfalls:
1. **Overclaiming Autonomy**: Library-free does *not* mean assumption-free. MathGenesis uses human-designed recursion grammars, observational partition and congruence pipelines, and—for algebraic law verification—an explicit probe table of standard algebraic laws (`assoc`, `comm`, `idem_op`, left/right identity, left/right absorber) in the tradition of schema/template-based explorers (IsaScheme, RoughSpec). We explicitly disclose every human-supplied mechanism (§2.2).
2. **Evaluation Bias & Unproved Optimality**: Mixing conditional goals generated from discovered laws into held-out benchmarks, omitting lemma deduplication (`exclude_keys`), conflating unproved properties with refutations, or claiming global optimality from greedy heuristics distorts scientific conclusions. Version 4.3 corrects all of these systematically.

We organize MathGenesis v4.3 around four falsifiable research questions:
- **RQ1 (Certified Non-Degenerate Quotient Discovery)**: Across synthesized inductive types and multi-grammar binary operations, how many discovered normalizers form **formally certified non-degenerate** two-sided quotient algebras (excluding constant and projection degeneracies), what isomorphism classes and algebraic families emerge, and how often does non-degenerate Law Elevation occur?
- **RQ2 (Role of Observational Partitioning — `Q0–Q4`)**: Under matched syntax spaces and candidate budgets, how does behavioral partition guidance (`Q4`) compare against trivial normalizers (`Q1`), random normalizer sampling (`Q2`), and direct idempotent+congruence enumeration (`Q3`) across quotient diversity, non-degenerate law elevation, and Clean held-out proving?
- **RQ3 (Exact Global MDL & Amortization Limits)**: When evaluated strictly on zero-leakage Clean held-out equations with **exact 0-1 global optimization**, do discovered quotient concepts compress proofs—and if not, what exact amortization threshold governs compression?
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
        MDL["Exact Connected-Component 0-1 MDL Optimizer"]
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
3. **Full-Population Post-Hoc Audit**: Every committed declaration—including in v4.3 **all committed Clean held-out and conditional evaluation proofs** (`1,343` eval proofs + `7,708` library decls = `9,051` decls in §4.1)—is checked for `used_axioms == []` and exported to standalone `prelude` `.lean` files verified by a separate `lean` CLI process.

### 2.2 Explicit Prior, Search-Grammar & Probe Disclosure

| Component | Human-Supplied Mechanism / Inductive Bias | Autonomously Discovered / Certified Output |
|---|---|---|
| Inductive types | Constructor arity tuples `(0,1)`, `(0,2)`, etc. (`Sort 1` inductives) | Concrete type declarations (`MG.T*`) |
| Recursive ops | `T.rec.{1}` grammars: `left_rec`, `shallow_case`, `nested_rec`, `G2_right_rec`, `G3_nested_accum` | Non-trivial recursive definitions (`MG.Op.*`) |
| Equational proofs & lemmas | Structural induction (`T.rec.{0}`), β/ι-reduction, congruence, impasse subgoal extraction + generalization | Concrete Lean proofs (`MG.VT.*`) & auxiliary lemmas (`MG.VLem.*`) |
| Quotient discovery | Behavioral partition detection (`detect_behavioral_partition`) or direct `Q2`/`Q3` search over bounded `T.rec.{1}` normalizer space (`_candidate_phi_branch_options`); 3-state verification + Lean refutation pipeline | Normalizers `phi` (`MG.Concept.Phi_*`), `98` two-sided quotients (`82` Lean-certified non-degenerate), `MG.Quot.Op_*`, Lean refutation & non-degeneracy certificates |
| Algebraic law probes | **Explicit verification probe table (`law_specs`)**: `assoc`, `comm`, `idem_op`, `left/right_id_c*`, `left/right_absorb_c*` (analogous to IsaScheme/RoughSpec templates) | Proved quotient laws (`MG.Quot.*`), zero-axiom raw-$f$ refutations (`MG.Quot.RawRefute_*`), Law Elevation events |
| `Prop` relations & HO predicates (Secondary) | Depth-1/2 `Prop` enumerator + schema-agnostic algebraic antisymmetry sufficient conditions (no `(0,1)` Nat hardcode); dependent-telescope Plotkin anti-unification over specialized morphism pools | `796` observationally distinct relations, `8` partial orders, `10` variable-arity predicates (`[3,4,5,7]`), `6` composition theorems |
| Abstract theories (`D1–D4`) | Structural `TheoryBundler`, `D1` lookup, `D2` abstract BFS rewrite, `D3`/`D4` hybrid provers | Abstract bundles (`MG.Theory.*`), multi-order break-even sensitivity analysis |

*Autonomy Boundary*: MathGenesis operates at the level of **automated structure discovery and formal certification within human-designed meta-algorithms** (synthesizing concrete normalizers, proving congruence/non-degeneracy/laws). It does *not* invent the abstract concept of "quotient algebra" itself or autonomously formulate new concept-formation rules.

---

## 3. Core v4.3 Methodology

### 3.1 Zero-Axiom Quotient Certification: 3-State Classification & Non-Degeneracy
Implemented in [engine/quotient_algebra.py](../engine/quotient_algebra.py):
- **Quotient Realization Without `Quot` Axioms**: A normalizer $\phi : T \to T$ satisfying idempotence $\forall x, \phi(\phi(x)) = \phi(x)$ and two-sided congruence $\forall x\,y, \phi(f(\phi(x), \phi(y))) = \phi(f(x, y))$ defines a canonical representative system for the congruence $x \sim_\phi y \iff \phi(x) = \phi(y)$ with induced quotient operation $\bar{f}(x, y) := \phi(f(x, y))$, requiring zero quotient axioms.
- **Logically Sound 3-State Classification (`Proved` / `Refuted` / `Unknown`)**: Never conflates failure to prove with falsity ($\neg\text{Proved}(P) \not\Rightarrow \text{Proved}(\neg P)$). For each of `idem`, `cong_left`, `cong_right`, and `cong2`, failure to prove triggers finite counterexample search (depth $\le 4$); if a counterexample is found, the property is marked `refuted` and certified via a zero-axiom Lean negation theorem (`MG.Quot.Refute_* : P -> MG.F1.False`); otherwise it is marked `unknown`. Concepts are classified into `two_sided_quotient_algebra`, `left_congruence_only`, `right_congruence_only`, `one_sided_proved_other_unknown`, `refuted_non_idempotent`, or `unproved_unknown`.
- **Zero-Axiom Non-Degeneracy Certification**: Every quotient is tested against four degeneracy hypotheses—constant $\phi$ ($\forall x\,y, \phi(x)=\phi(y)$), constant $\bar{f}$ ($\forall x\,y\,z\,w, \bar{f}(x,y)=\bar{f}(z,w)$), left projection ($\forall x\,y, \bar{f}(x,y)=\phi(x)$), and right projection ($\forall x\,y, \bar{f}(x,y)=\phi(y)$). A quotient is labeled **`certified_non_degenerate`** *only* when all four negations are formally proved in Lean 4 with `used_axioms == []` (`CertNonConstPhi_*`, `CertNonConstOp_*`, `CertNonLeftProj_*`, `CertNonRightProj_*`).
- **Canonical Isomorphism Signatures**: Finite quotients ($|\mathrm{Im}(\phi)| \le 6$) are deduplicated up to bijection via canonical lexicographically minimal Cayley tables (`cayley_iso_key`), while infinite/larger quotients are grouped by algebraic family (`commutative_monoid_like`, `non_commutative_monoid_like`, `boolean_semilattice_2`, `non_associative_magma`).
- **v4.3 `nested_rec` Bug Fix**: Fixes a v4.2 bug where `discover_quotient_algebra` omitted auxiliary base unary ops (`uop`) from `ops_map` for `nested_rec` operations.

### 3.2 Zero-Leakage Evaluation & Exact Connected-Component 0-1 Global MDL
- **Zero-Leakage Held-Out Filtering**: `collect_lemma_exclude_keys(baseline_lemmas)` extracts normalized equation keys (both orientations `lhs = rhs` and `rhs = lhs`) from all discovered `MG.VLem.*` and `MG.VT.*` theorems and passes them as `exclude_keys` to `generate_heldout_equations`. (A retrospective audit of v4.2 showed `657 / 3,015 = 21.79%` of v4.2 held-out equations overlapped with `baseline_lemmas`, accounting for `52.35%` of v4.2's baseline solves.)
- **Strict Separation of Conditional Goals**: Goals generated from elevated quotient laws (`generate_quotient_lifted_goals`) are evaluated and reported in a strictly separate section and **never** added to Clean held-out counts or global MDL.
- **Exact Connected-Component 0-1 Global MDL Optimizer**: Rather than greedy/1-swap heuristics, `compute_global_unified_mdl_and_pareto` identifies fixed baseline dependencies, builds the undirected coupling graph over all switchable Clean shared goals (without restricting to `alt_size <= baseline_size`), decomposes it into connected components, and solves every component of size $\le 20$ by **exact 0-1 enumeration** (`is_exact_global_opt = True`). Unit tests ([tests/test_v43_audit_rigor.py](../tests/test_v43_audit_rigor.py)) explicitly verify this solver finds the global optimum on the 2-concept shared-dependency counterexample where greedy fails. We also compute per-concept **amortization thresholds** $M^* = \lceil \Delta_{\text{dep}} / \bar{s}_{\text{proof}} \rceil$.

---

## 4. Experimental Results

All v4.3 experiments ran on Lean `4.24.0` + Python `3.12` (Windows Native, Ryzen 9 7940HS, 32 GB RAM) with `used_axioms == []`, `false_accepted == 0`, and `100.0%` independent `lean` CLI pass. All snapshots are archived in [docs/snapshots/v4_3_2026-12-14/](snapshots/v4_3_2026-12-14/).

### 4.1 Audit-Rigorous Quotient Certification, Clean Held-Out & Exact 0-1 MDL (`36` Schemas)
Executed in [experiments/run_v43_quotient_and_mdl.py](../experiments/run_v43_quotient_and_mdl.py) (`36` schemas: `6` standard + `30` fresh; `355` binary ops: `211` `left_rec`, `72` `shallow_case`, `72` `nested_rec`; `1,014.22s`; **`9,051` committed declarations including all `1,343` evaluation proofs**, `lean_cli_verified = True`; [quotient_mdl_v43_report.md](snapshots/v4_3_2026-12-14/quotient_mdl_v43_report.md)):

#### 4.1.1 Strict 3-State Classification & Property-Level Lean Refutations
| Classification | Count | Property | Proved | Refuted (Lean Certified) | Unknown |
|---|---:|---|---:|---:|---:|
| **`two_sided_quotient_algebra`** | **98** | `idem` | 190 | 76 (**76**) | 39 |
| `one_sided_proved_other_unknown` | 70 | `cong_left` | 158 | 45 (**45**) | 102 |
| `left_congruence_only` | 2 | `cong_right` | 144 | 80 (**80**) | 81 |
| `refuted_non_idempotent` | 76 | `cong2` | 98 | 80 (**80**) | 127 |
| `unproved_unknown` | 59 | | | | |

Every single refuted property (`76/76` `idem`, `45/45` `cong_left`, `80/80` `cong_right`, `80/80` `cong2`) is backed by a zero-axiom Lean 4 refutation theorem, while `59` concepts with no proof and no counterexample are transparently reported as `unproved_unknown` (never mislabeled non-idempotent).

#### 4.1.2 Zero-Axiom Non-Degeneracy, Isomorphism Classes & Law Elevation
| Quotient / Law Elevation Metric | Certified Non-Degenerate Two-Sided | Right-Projection Two-Sided | Non-Two-Sided Projected | Total |
|---|---:|---:|---:|---:|
| Two-sided quotient algebras (`98` total; `0` constant / `0` left-proj) | **82 (83.7%)** | 16 (16.3%) | — | 98 |
| Algebraic families (`comm_monoid` / `free_monoid` / `bool_semilattice` / `non_assoc_magma`) | **15 / 1 / 7 / 59** (`4` unique finite Cayley iso classes) | 16 (`right_proj`) | — | — |
| **Law Elevation events** (`369/369` Lean raw-$f$ refutations) | **116** | 48 | 205 | 369 |
| **Associativity (`assoc`) Law Elevations** | **1** (`MG.T004`, `Op.0403`) | 13 | 0 | 14 |

**Generator Grammar Bias Analysis (Explaining Law Skew & `two_sided_resynthesis == 0`)**: Across all `355` binary operations, **`352 / 355 (99.2%)`** possess a left-identity base constructor $f(c_i, y) = y$ (and `8 / 355 = 2.3%` a left-absorber). This directly explains two phenomena flagged by external audit:
1. **Why `two_sided_resynthesis_count == 0`**: A full funnel trace of all `305` concepts showed `174` passed two-sided congruence on samples while `131/131` entering `detect_two_sided_behavioral_partition` failed `triggered` (`k = n` discrete partition). Because every one of those `131` ops has a left identity $c_0$, raw term equality $f(c_0, a) = f(c_0, b) \iff a = b$ forces any raw two-sided observational partition to be the identity relation.
2. **Why `right_absorb` and `right_id` dominate Law Elevations**: Because left-recursive grammars fix left-argument base behavior to identity/projection, quotienting the left spine frequently turns right-side constants into right identities or right absorbers on $\bar{f}$.

#### 4.1.3 Strictly Separated Clean Held-Out, Conditional Lifted Goals & Exact 0-1 Global MDL
| Evaluation Bank | Metric | Baseline | Augmented (Concept+Quotient) | Net Gain / Delta |
|---|---|---:|---:|---|
| **Clean Zero-Leakage Held-Out** (`2,951` eqs) | Proved equations | 1,040 (35.24%) | **1,059 (35.89%)** | **`+19` (`+0.64 pp`)**: `+3` cert. non-deg. two-sided (`+0.10 pp`), `+16` right-proj. |
| **Conditional Lifted Goals** (separate, `89` eqs) | Proved equations | 31 / 89 (34.8%) | **89 / 89 (100.0%)** | `+58` (measures lifting utility on elevated laws, *not* unbiased recall) |
| **Exact 0-1 Global MDL** (`1,040` Clean shared goals) | Total AST (`unresolved=0`) | **152,146** (proofs `108,902`, deps `43,244`) | Greedy: `152,682` (`-536`)<br>**Exact 0-1 Opt: `152,146`** | **`+0` AST (`0/305` concepts kept)**, **`is_exact_global_opt = True`** |

- **Exact Optimality Proof & Amortization Threshold**: In the dependency coupling graph, the maximum concept component size is `1` and maximum goal component size is `10`, so exact 0-1 enumeration proves global optimality with zero heuristic gap. Only `2` concepts shorten any shared Clean goal: `concept_0006` (`2` goals, `-66.0` AST/goal vs. `+402` AST overhead $\implies$ requires **$M^* \ge 7$** shared goals to amortize) and `concept_0079` (`2` goals, `-76.0` AST/goal vs. `+418` AST overhead $\implies$ requires **$M^* \ge 6$** shared goals). Thus, **short equational banks mathematically cannot amortize quotient definition overhead**, and quotient concepts provide negligible raw-operation recall (`+0.10 pp` non-degenerate). Their value lies in **algebraic structure recovery and classification on the quotient space**, not raw-$f$ equational proving.

---

### 4.2 Formal Case Study: Infinite Quotient Monoid `BinTree / ~_phi ≅ (Nat, +, 0)`
Executed in [experiments/run_v43_case_study_iso.py](../experiments/run_v43_case_study_iso.py) (`3.78s`, `used_axioms == []`, independent `lean` CLI `PASS`; [bintree_quotient_iso_nat.lean](snapshots/v4_3_2026-12-14/bintree_quotient_iso_nat.lean)):

On the binary-tree type `MG.BinTree` (`c0 = Leaf`, `c1 = Node l r`), MathGenesis synthesizes the non-associative operation
$$f(\text{Leaf}, y) = y, \qquad f(\text{Node } l\ r, y) = \text{Node } (f(l, y))\ y$$
(formally refuted as non-associative in Lean via `MG.Quot.RawRefute_Assoc_0001`). MathGenesis autonomously synthesizes the left-spine normalizer
$$\phi(\text{Leaf}) = \text{Leaf}, \qquad \phi(\text{Node } l\ r) = \text{Node } (\phi\, l)\ \text{Leaf},$$
proves idempotence, two-sided congruence, all four non-degeneracy certificates (`CertNonConstPhi`, `CertNonConstOp`, `CertNonLeftProj`, `CertNonRightProj`), and quotient associativity (`MG.Quot.Assoc_0001`) + right identity (`Leaf`) on $\bar{f}(x,y) := \phi(f(x,y))$. Defining explicit maps $\mathrm{toNat} : \mathrm{BinTree} \to \mathrm{Nat}$ (left-spine length) and $\mathrm{fromNat} : \mathrm{Nat} \to \mathrm{BinTree}$ (left-leaning comb), we formally certify in zero-axiom `F1`:
1. `MG.Iso.toNat_fromNat`: $\forall n : \mathrm{Nat},\ \mathrm{toNat}(\mathrm{fromNat}(n)) = n$ (surjectivity / right inverse)
2. `MG.Iso.fromNat_toNat`: $\forall t : \mathrm{BinTree},\ \mathrm{fromNat}(\mathrm{toNat}(t)) = \phi(t)$ (bijection onto quotient normal forms $\mathrm{Im}(\phi)$)
3. `MG.Iso.toNat_phi`: $\forall t : \mathrm{BinTree},\ \mathrm{toNat}(\phi(t)) = \mathrm{toNat}(t)$ (well-definedness on $\mathrm{BinTree}/{\sim_\phi}$)
4. `MG.Iso.toNat_hom`: $\forall x\,y : \mathrm{BinTree},\ \mathrm{toNat}(\bar{f}(x, y)) = \mathrm{add}(\mathrm{toNat}(x), \mathrm{toNat}(y))$ (monoid homomorphism)
5. `MG.Iso.fromNat_hom`: $\forall m\,n : \mathrm{Nat},\ \mathrm{fromNat}(\mathrm{add}(m, n)) = \bar{f}(\mathrm{fromNat}(m), \mathrm{fromNat}(n))$ (inverse monoid homomorphism)

This provides a complete, zero-axiom formal witness that MathGenesis recovers a non-degenerate infinite quotient monoid isomorphic to $(\mathbb{N}, +, 0)$ from a non-associative binary-tree operation.

---

### 4.3 Fair `Q0–Q4` Quotient Discovery Ablation (`12` Schemas, `115` Ops)
Executed in [experiments/run_v43_q0_q4_ablation.py](../experiments/run_v43_q0_q4_ablation.py) across `12` schemas (`6` standard + `6` fresh; `115` binary ops; `933` zero-leakage Clean held-out equations; matched recursor syntax space `_candidate_phi_branch_options`, matched `1,000` candidates/op budget, requiring non-identity and non-constant maps for `Q2`/`Q3`; `5/5` independent Lean CLI `PASS`; [q0_q4_ablation_report.md](snapshots/v4_3_2026-12-14/q0_q4_ablation_report.md)):

| Cond | Strategy | Two-Sided | **Cert. Non-Deg** | RProj/Const | Families (Finite Iso) | Non-Deg Elev (`Assoc`) | Clean Held-Out (+Gain) | Exact 0-1 MDL (`GlobalOpt`) | Search Time | CLI |
|---|---|---:|---:|---:|---|---:|---|---:|---:|:---:|
| `Q0` | No quotient (baseline) | 0 | **0** | 0 | 0 (0) | 0 (0) | 356 / 933 (+0) | 45,586 (`True`) | 0.0s | `PASS` |
| `Q1` | Trivial constant `c0` | 0 | **0** | 0 | 0 (0) | 0 (0) | 356 / 933 (+0) | 45,586 (`True`) | 72.2s | `PASS` |
| **`Q2`** | **Random normalizer** | **60** | **46** | 14 | **5 (9)** | 37 (**3**) | 358 / 933 (+2) | 45,586 (`True`) | 51.8s | `PASS` |
| **`Q3`** | **Direct idem+cong2 enum** | 55 | **38** | 17 | **5 (3)** | **42** (1) | 360 / 933 (+4) | 45,586 (`True`) | **44.9s** | `PASS` |
| **`Q4`** | **MG behavioral partition** | 43 | **35** | 8 | 4 (2) | 40 (1) | **375 / 933 (+19)** | 45,586 (`True`) | 50.2s | `PASS` |

**Key Scientific Finding (Structural Diversity vs. Raw-Equation Rewriting Trade-Off)**:
- When `Q2` and `Q3` are given the *same* non-constant recursor space and directly test weak two-sided congruence $\phi(f(\phi(x), \phi(y))) = \phi(f(x, y))$, they discover **more** certified non-degenerate quotients (`Q2`: `46`, `5` families, `9` finite isomorphism classes, `3` non-degenerate `assoc` elevations; `Q3`: `38`, `42` non-degenerate elevations, fastest `44.9s`) than observational partition guidance (`Q4`: `35`).
- Why? `Q4`'s behavioral partition demands raw left-factoring $f(\phi(x), y) = f(x, y)$ (`FactorL`), a strictly stronger condition than quotient congruence. That stronger condition prunes away quotients that do not factor raw $f$, explaining why `Q4` finds fewer quotients—yet simultaneously gives `Q4` **4.75×–9.5× higher Clean held-out rewriting gains (`+19` vs. `+4`/`+2`)** on raw $f$!
- Across all five conditions, exact 0-1 global MDL remains identically **`45,586` AST (`0` concepts selected, `is_exact_global_opt = True`)**.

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

### 5.1 Revised Null-Hypothesis Verdicts (v4.3)

| Null Hypothesis | Rigorous Verdict in v4.3 |
|---|---|
| **H0-1** (Abstraction adds nothing over concrete lemmas) | **Not rejected for general equational proving or short-bank MDL**: `D3/D4` ties `B` (`89/210`, `+16.9%` time), exact 0-1 global MDL selects `0/305` concepts (`+0` AST), and Clean held-out gain from non-degenerate quotients is `+3/2,951 (+0.10 pp)`. **Refuted specifically for quotient structure recovery**: `82` Lean-certified non-degenerate two-sided quotients (`116` Law Elevations, including `BinTree / ~ ≅ (Nat, +, 0)`) and conditional quotient lifting (`89/89` vs. `31/89`). |
| **H0-2** (Variety & law spectrum is a grammar artifact) | **Strongly supported**: `99.2% (352/355)` of synthesized binary ops have a left identity, directly driving right-identity/right-absorber elevation skew and raw two-sided partition collapse. |
| **H0-3** (Neural networks are unnecessary for finite-world task ordering) | **Not rejected** under 2-level hierarchical bootstrap + Holm–Bonferroni across `1,100` worlds (Appendix B: `MLP vs Linear` Holm $p=0.107$, `MPNN vs Random` Holm $p=0.369$ — inconclusive). |
| **H0-4** (Non-reducible Stage 1 theories are known algebra) | **Reframed** via 4-state bidirectional entailment (`30/53` unique Stage 1 incomparable with 7 reference varieties). |
| **H0-5** (Concept discovery is only hardcoded templates) | **Partially refuted**: MathGenesis autonomously synthesizes concrete normalizers and certifies `82` non-degenerate quotients without library/Nat hardcodes; **not refuted** at the meta-rule level (algebraic law probes `law_specs` and quotient/anti-unification pipelines remain human-designed). |
| **H0-6** (Abstraction worsens total cost) | **Nuanced / not generally refuted**: Order-sensitivity `D` vs. `E` crosses at `median K* = 47.0` under shared base costs, but `D4` is `+16.9%` slower than `B` on `210` targets, exact 0-1 MDL keeps `0` concepts until `M >= 6–7` shared goals, and naive non-oracle skipping of base lemmas matches `0` bundles. |

### 5.2 Key Limitations
1. **Human-Designed Meta-Algorithms & Law Probes**: The quotient discovery pipeline, algebraic law probe table (`law_specs`), and antisymmetry sufficient conditions are human-designed. Inventing new concept-formation rules autonomously remains open.
2. **Rarity of Structural Law Elevation**: Only `1 / 355` ops achieved a certified non-degenerate `assoc` elevation (while `13` came from right-projection degeneracy), reflecting the strong left-identity bias (`99.2%`) of current op grammars.
3. **No Short-Bank MDL Compression**: Exact 0-1 global optimization proves `0/305` concepts compress Clean shared goals (`152,146` AST) because `2` shortened goals per concept cannot amortize `~400` AST of concept overhead (threshold `M >= 6–7`).
4. **In-House Baseline & Dedicated HO Inputs**: Our `QuickSpec`-inspired baseline is a faithful reimplementation inside Lean rather than external Haskell QuickSpec 2, and dynamic HO anti-unification (§4.4.3) was tested on morphism-enriched theorem pools.

---

## 6. Related Work

- **Automated Concept Formation — AM (Lenat, 1977) & HR (Colton et al., 1999; 2002)**: Pioneered automated concept formation and conjecture making (HR generated 20 OEIS integer sequences and rediscovered abelian groups, centers, and normal subgroups using finite data tables, OTTER, and MACE, while noting quotient groups and cosets as difficult extensions). MathGenesis differs by operating over **infinite inductive types** in a **library-free Lean 4 `prelude` kernel** to synthesize recursive normalizers $\phi$ and formally certify congruence, non-degeneracy, and monoid isomorphisms with zero axioms.
- **Inductive Theory Exploration — IsaCoSy (Johansson et al., 2010), IsaScheme (Montano-Rivas et al., 2012), QuickSpec / HipSpec / Hipster (Claessen et al., 2013; Johansson et al., 2014; Smallbone et al., 2017), TheSy (Singher & Itzhaky, 2021), RoughSpec, & Lemmanaid (2024)**: Established observational conjecture generation, e-graph/SyGuE exploration, and schema/template-guided law discovery over inductive types. MathGenesis's `law_specs` verification probes follow the IsaScheme/RoughSpec template lineage; its orthogonal contribution is **synthesizing new quotient normalizers $\phi$ and formally certifying quotient operations and Law Elevations** rather than only enumerating equations over existing functions.
- **Quotient Infrastructure in Proof Assistants**: Isabelle's `quotient_package` / `lift_definition`, Lean's `Quot` axioms, and Coq Setoids / QITs assist humans in lifting definitions over user-specified equivalences; MathGenesis automates the *discovery* of normalizers and avoids quotient axioms via idempotent canonical representatives.
- **Library Learning & Proof Compression — DreamCoder (Ellis et al., 2021), Stitch (Bowers et al., 2023), Babble (Cao et al., 2023), & 2025–2026 Lean 4 Compression Studies (`LeanLean`, `DreamProver`, `VeriBase`)**: Prior work has documented corpus overfitting, negative abstractions, and "compression debt" in LLM/Mathlib proof corpora. MathGenesis complements this literature with a **zero-LLM, library-free, exact 0-1 global MDL audit** proving zero compression on small equational banks and deriving explicit per-concept amortization thresholds (`6–7` goals).

---

## 7. Reproducibility & Artifact Checklist

- **Environment**: Lean `v4.24.0` ([lean-toolchain](../lean_backend/lean-toolchain)), Python `3.12` via `uv` ([pyproject.toml](../pyproject.toml)), CI in [.github/workflows/ci.yml](../.github/workflows/ci.yml).
- **v4.3 Snapshots & Standalone Verified Lean Artifacts**: [docs/snapshots/v4_3_2026-12-14/](snapshots/v4_3_2026-12-14/) (`quotient_mdl_v43_*`, `q0_q4_ablation_*`, `case_study_iso_summary.json`, `bintree_quotient_iso_nat.lean`). Prior snapshots preserved in `v4_2_2026-12-14/`, `v4_1_2026-12-14/`, `v4_0_2026-12-14/`.
- **Automated Tests**: `uv run pytest tests/ -q` (includes v4.3 exact 0-1 MDL counterexample test, zero-leakage `exclude_keys` audit, and zero-axiom Lean non-degeneracy certification tests).

---

## 8. Conclusion

Project MathGenesis v4.3 demonstrates what can—and cannot—be rigorously established in a library-free, zero-axiom Lean 4 exploration environment once evaluation leakage, conditional goal mixing, greedy MDL approximations, and unproved-vs-refuted conflations are eliminated. On the positive side, MathGenesis autonomously discovers and formally certifies **`82` non-degenerate two-sided quotient algebras** across `4` algebraic families (`4` unique finite Cayley isomorphism classes), including a complete zero-axiom formal proof of an infinite quotient monoid isomorphism **`BinTree / ~_phi ≅ (Nat, +, 0)`** lifted from a provably non-associative binary-tree operation; and our fair `Q0–Q4` ablation uncovers a sharp trade-off between weak-congruence search (`Q2`/`Q3`: higher quotient diversity) and behavioral-partition search (`Q4`: `4.75×–9.5×` higher raw-operation rewriting gains). On the negative side, exact 0-1 global MDL proves **`0/305` concepts** compress short Clean held-out banks (`M >= 6–7` amortization threshold), non-degenerate quotients add only `+3/2,951 (+0.10 pp)` on raw held-out proving, `D3/D4` do not outperform concrete induction+lemmas (`B`), and a `QuickSpec`-inspired baseline matches MathGenesis on generic equational solving—clarifying that the genuine scientific value of automated quotient discovery lies in **algebraic structure recovery and formal certification**, not short-horizon equational proof compression.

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
