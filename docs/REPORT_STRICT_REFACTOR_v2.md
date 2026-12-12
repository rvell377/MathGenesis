# MathGenesis リファクタリング統合レポート (v2): BFS 依存の排除と無限帰納型 `Reality-C` の実証

作成日: 2026-12-12。ベースライン記録タグ `snapshot-2026-12-12-baseline`（`20a425a`）からの修正・検証結果。

---

## 1. 修正の目的（ベースライン時点での課題）

ベースライン時点の客観的監査で特定された以下の 3 つの構造的ギャップを解消するために改修を実施した：

1. **実装バグ（Step 0）**: `run_contrasting_realities.py` の `C2` において、行動等式書き換え `_prove_action_eq_by_lemmas` の `_symm` 引数逆転と Lean 拒否時のフォールバック欠落により、Lv2 解答率が `C0` より低下していた（`Reality-A: 100.0% -> 94.4%`, `Reality-B: 100.0% -> 98.9%`）。
2. **BFS オラクル依存（Step 1）**: 旧 `invent_or_reuse_invariant_proof` は Python 側で無制限 BFS により到達可能集合を厳密計算してから Lean へ変換していたため、「探索による概念発見」ではなく有限グラフオラクルになっており、解答率が常に `100.0%` に張り付いて再利用による到達限界の拡大を測れなかった。
3. **無限帰納型の未達（Step 2 & 3）**: strict 条件（`F1` のみ・`Nat` ゼロ・公理ゼロ・法則テンプレートゼロ）の実装がすべて有限テーブルに閉じており、当初の [DESIGN_v0.1.md](DESIGN_v0.1.md) の核心である「無限帰納型上の再帰演算合成・汎用構造帰納・異種無限構造間の横断抽象化と未見型転送」が未実装だった。

---

## 2. 実験結果 ①：無限帰納型 `Reality-C` の `R0 / R1 / R2` アブレーションと未見無限型転送

- 実装: [engine/infinite_inductive.py](../engine/infinite_inductive.py), [experiments/run_reality_c_infinite.py](../experiments/run_reality_c_infinite.py)
- 共通条件: `Foundation-1`（`prelude` のみ・`Nat`/群/順序/既存数学ライブラリゼロ・公理依存 `0`・法則テンプレートゼロ・全条件独立 `lean` CLI `PASS`）
- 探索期の異種無限帰納型: `(0, 1)`（鎖 / Peano 様）、`(0, 2)`（二分木）、`(0, 1, 1)`（2 記号列）
- 評価用の**完全未見無限帰納型**: `(0, 1, 2)`（探索期に一度も出現しない混合無限帰納型 `MG.UType.0004`）

| Condition | Proposals | Proved Infinite Thms | Structural Ind Thms | Cross-Type Bundles | Abstract Thms | Known Transfers | Unseen Inf Inst | Unseen Inf Transfers | Elapsed(s) | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `R0_no_induction` | 106 | **0** | 0 | 0 | 0 | 0 | 0 | **0** | 1.219 | PASS |
| `R1_induction_only` | 106 | **32** | 32 | 0 | 0 | 0 | 0 | **0** | 1.588 | PASS |
| `R2_full_abstraction` | 106 | **42 (+31.3%)** | **14 (-56.3%)** | **2** | **4** | **20** | **3** | **8** | 4.047 | PASS |

### 実証されたこと
- **構造帰納の必須性（`R0 -> R1`）**: 有限の全ケース展開が使えない無限帰納型では、定義的等価のみ（`R0`）の解答数は `0 / 106`。コンストラクタ署名から自動構築する汎用構造帰納 `T.rec.{0}`（`R1`）により `32` 件の無限全称定理を突破。
- **補題再利用の効用（`R1 -> R2`）**: 多ラウンド補題再利用により、同一の 106 候補から証明件数が `32 -> 42`（+31.3%）へ増加し、同時に重い構造帰納の実行回数は `32 -> 14`（-56.3%）へ削減。
- **異種無限型を横断する自律抽象化と未見無限型への 1 ステップ転送**:
  - 鎖 `(0,1)`・二分木 `(0,2)`・2記号列 `(0,1,1)` を横断して `MG.Theory.0001`（二項演算の冪結合律原型＋右交代律、6 インスタンス）と `MG.Theory.0002`（冪等単項作用、5 インスタンス）を `TheoryBundler(structural_only=True)` が自律抽出。
  - 探索期に固定された抽象理論を、**未見の無限帰納型 `(0, 1, 2)`** の演算 3 個へインスタンス化（`MG.UInst.0001..0003`）し、抽象内部定理を **1 ステップ適用で 8 件転送（`MG.UXfer.0001..0008`）**、独立 Lean CLI で `PASS`。

---

## 3. 実験結果 ②：BFS 非依存・予算付き CEGAR による対照現実比較（12 状態・`step_budget=5`）

- 実装: [engine/grounded_worlds.py](../engine/grounded_worlds.py) (`search_invariant_proof`), [experiments/run_contrasting_realities.py](../experiments/run_contrasting_realities.py)
- 条件: 各現実 10 世界（12 状態・3 行動・`step_budget=5`・BFS オラクル完全不使用）、`C3` は 8 状態 16 世界訓練 → 16 状態 10 世界ゼロショット評価。全条件で公理 `0`・偽課題受理 `0`・独立 `lean` CLI `PASS`。

| Reality | Cond | Lv1 Reach% | Lv2 ActionEq% | Lv3 ∞-Unreach% | Mean ActLaws | ActRewrites | Mean Invs | InvReuses | Mean MDL AST | Lean ms | CLI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Reality-A` | `C0` | 100.0% | 100.0% | 0.0% | 6.00 | 0.00 | 0.00 | 0.00 | 1333 | 3.34 | PASS |
| `Reality-A` | `C1` | 100.0% | 100.0% | 100.0% | 6.00 | 0.00 | 8.00 | 0.00 | 6661 | 13.85 | PASS |
| `Reality-A` | `C2` | 100.0% | **100.0%** | 100.0% | 6.00 | 0.90 | **2.00** | 6.00 | **3441 (-48.3%)** | **7.21 (-47.9%)** | PASS |
| `Reality-B` | `C0` | 100.0% | 100.0% | 0.0% | 1.40 | 0.00 | 0.00 | 0.00 | 532 | 1.60 | PASS |
| `Reality-B` | `C1` | 100.0% | 100.0% | 78.8% | 1.40 | 0.00 | 6.30 | 0.00 | 5142 | 9.57 | PASS |
| `Reality-B` | `C2` | 100.0% | **100.0%** | **91.2% (+12.4pt)** | 1.40 | 0.00 | **2.70** | 4.60 | **3065 (-40.4%)** | **5.89 (-38.5%)** | PASS |
| `Reality-D` | `C0` | 100.0% | N/A | 0.0% | 0.00 | 0.00 | 0.00 | 0.00 | 268 | 1.01 | PASS |
| `Reality-D` | `C1` | 100.0% | N/A | 33.3% | 0.00 | 0.00 | 0.80 | 0.00 | 704 | 1.94 | PASS |
| `Reality-D` | `C2` | 100.0% | N/A | 33.3% | 0.00 | 0.00 | **0.10** | 0.70 | **427 (-39.3%)** | **1.24 (-36.1%)** | PASS |

- **Lv4 ゼロショットサイズ外汎化（`C3`、BFS なし `search_invariant_proof` 上で評価）**:
  - `Reality-A`: Random `60.0%` → C3 Neural **`100.0%`** (`9W-0L-1T`, CLI PASS)
  - `Reality-B`: Random `33.3%` → C3 Neural **`75.0%`** (`9W-0L-1T`, CLI PASS)
  - `Reality-D`: Random `0.0%` → C3 Neural `0.0%` (`0W-0L-10T`, CLI PASS)

### 実証されたことと誠実な限界
- **Step 0 バグ解消**: `C2` の Lv2 解答率は全現実で `100.0%` を維持し、低下は解消。
- **BFS 非依存での真の再利用・合成効果**: 散逸系 `Reality-B` において、予算付き CEGAR では `C1` が予算切れで `78.8%` に留まるのに対し、`C2` は既知不変量との合成（`s2_inv_compose`: `P ∪ Q`）により**解答率そのものを `91.2%`（+12.4pt）へ押し上げ**つつ、MDL `-40.4%`・Lean 時間 `-38.5%` を達成。
- **現実依存の創発手順の分岐**: 同じ探索器が、`Reality-A` では補集合再利用（`s2_inv_complement`）、`Reality-B` では合成再利用（`s2_inv_compose`）、`Reality-D` では原子述語（`s2_inv_atomic`）をそれぞれ主要経路として選択。
- **残る限界（次の課題）**:
  1. `C3` ニューラルモデルはまだ「候補ペアの優先選択」に留まっており、文法展開・補題選択そのものを誘導する探索ガイドへの統合は次段階。
  2. `Reality-C` の構造帰納は現在 1 変数帰納＋補題書き換えまでであり、自動的な補助補題の一般化（generalization）や相互帰納・存在量化導入は今後の拡張対象。

---

## 4. 追補 (v2.1)：自動補助補題発明・存在量化導入・`C3` 真の探索ガイド

上記 2 つの残課題に対して追加実装・検証を実施した（全条件で公理 `0`・偽課題受理 `0`・独立 `lean` CLI `PASS`）。

### 4.1 `Reality-C` 高度化：部分項書き換え＋失敗サブゴールからの自動補助補題発明＋存在量化（`Exists.intro`）

- 実装: [engine/infinite_inductive.py](../engine/infinite_inductive.py)（`_one_step_subterm_rewrites`, `discover_infinite_theorems` の `auto_subgoal_lemma`, `discover_existential_theorems`）
- 失敗した帰納ステップの残差サブゴール（`ih` による 1 ステップ書き換え後の未解決等式）を自動で補助補題（`MG.VLem.*`）として抽出・構造帰納証明し、さらに 1 変数等式中の基底コンストラクタを証人として構成的存在量化定理（`MG.VEx.*`：`∃ w : T, ∀ x : T, ...`）を自動導出。

| Condition | Proposals | Proved Infinite Thms | Auto Lemmas | Existential Thms | Cross-Type Bundles | Abstract Thms | Known Transfers | Unseen Inf Inst | Unseen Inf Transfers | Elapsed(s) | CLI |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `R0_no_induction` | 106 | **0** | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 1.265 | PASS |
| `R1_induction_only` | 106 | **32** | 0 | 0 | 0 | 0 | 0 | 0 | **0** | 1.602 | PASS |
| `R2_full_abstraction` | 106 | **73** | **21** | **16** | **3** | **4** | **20** | **3** | **8** | 7.654 | PASS |

- 特に鎖型 `MG.Type.0001` (`[0, 1]`) では、v2 時点で未解決だった交換律を含む 10 件の提案すべてに対し、右単位元・後者交換に相当する補助補題（`auto_subgoal_lemma` 10 件）を自力発見することで **`2 / 12` → `12 / 12`（100%）** へ完全突破し、さらに構成的存在量化定理 `8` 件（全体 `16` 件）を Lean 証明した。

### 4.2 `C3` 真の探索ガイド（同一の全課題集合に対する補題構築順ガイド：cherry-picking 排除）

- 実装: [experiments/run_contrasting_realities.py](../experiments/run_contrasting_realities.py) (`run_c3_search_guide_benchmark`)
- 8 状態 16 世界で「狭い予算内に単体で不変量が閉じて Lean に受理されたか（0/1）」のみを学習したゼロ事前知識 `PurePythonPolicyMLP` を凍結し、未見の 12 状態 15 世界（`Reality-B`、`step_budget=4`）の**完全に同一の全 Lv3 課題集合**を解く順序（補題構築順）をガイド：

| Mode（同一の全課題集合・同一予算） | Eval Worlds (12st) | Full-Set Solve% | `s2_inv_compose` Count | Paired W-L-T | False Acc | CLI Sample |
|---|---:|---:|---:|---|---:|---|
| `Random_Order` | 15 | 79.5% | 23 | - | 0 | PASS |
| `C3_Neural_Guide` | 15 | **82.8% (+3.33pt)** | **28 (+21.7%)** | **5W - 2L - 8T** | 0 | PASS |

- 問題の選別（cherry-picking）を完全に排した条件でも、基礎不変量から先に証明してライブラリを育て、後続の難題で不変量合成（`P ∪ Q`）を誘発することで、同一予算内の総合解答率が向上することを確認した。

