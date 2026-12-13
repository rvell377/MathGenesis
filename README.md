# Project MathGenesis

**Lean 4.24.0 + Python による、数学ライブラリ非依存（Library-Free）の自律的代数理論形成・構造間転移フレームワーク**

Project MathGenesis は、既存の数学ライブラリ（`Init` / `Std` / `Mathlib`）・事前学習済みモデル・分野固有の法則テンプレートを与えず、`prelude` のみの最小依存型理論カーネル（`Foundation-0` / `Foundation-1`）の上で、**演算合成・自動補題発見と一般化・横断的抽象理論形成・未見構造への転移・外発的 Lean 受理信号のみによる探索順序学習**が成立する条件とその限界を検証する実験基盤です。

- **統合論文ドラフト (v4.1 — Rigor & Unbiased Edition)**: [docs/PAPER_DRAFT.md](docs/PAPER_DRAFT.md)
- **v3.3 → v4.1 ロードマップ・スナップショット**: [docs/PLAN_v4_ROADMAP.md](docs/PLAN_v4_ROADMAP.md) / [docs/snapshots/v4_0_2026-12-14/](docs/snapshots/v4_0_2026-12-14/) / [docs/snapshots/v4_1_2026-12-14/](docs/snapshots/v4_1_2026-12-14/)
- **最新実験統合レポート (v3 / v3.1)**: [docs/REPORT_OVERNIGHT_v3.md](docs/REPORT_OVERNIGHT_v3.md)
- **厳格探索仕様・知識境界**: [docs/PLAN_STRICT_DISCOVERY.md](docs/PLAN_STRICT_DISCOVERY.md) / [docs/RESEARCH_PROTOCOL.md](docs/RESEARCH_PROTOCOL.md)
- **初期設計仕様 (v0.1)**: [docs/DESIGN_v0.1.md](docs/DESIGN_v0.1.md)

---

## 知識遮断の3重防御（厳格条件）

すべての現行実験（`strict` / `Reality-C` / `Grounded Worlds` / `Overnight Suite v3` / `Audit Suite v3.2`）は以下の不変条件を強制し、常駐 Lean 4.24.0 カーネルで **公理依存 `0`・偽課題受理 `0`** を確認しています。別プロセスの `lean` CLI による独立再検証は、`overnight_v3` で評価実行 `1,783 / 3,683` 件（`48.4%`、Track 1/2/4 は `100%`、Track 3A/3B は `16.7%` 標本）、`v3.2` 監査スイートで `471 / 871` 件（Track 1/2/文法感度/準同型パイロットは `100%`、Track 3 ベースラインは `33.3%` 標本）を実施し、**再検証対象すべてが `100.0% PASS`** しています。

1. **環境隔離**: Lean 4.24.0 の常駐カーネルは `prelude` ビルド済みの `F0`（定数ゼロ）または `F1`（最小論理結合子・等号のみ、`Nat`・群・順序なし）のみを読み込み、`Init` / `Std` / `Mathlib` を完全遮断。
2. **構文制限**: 探索器とカーネル間は制限付き Core Term AST（JSON）のみを受け渡し、`axiom` / `sorry` / `import` / `partial` / `unsafe` / タクティクは AST スキーマ上に存在しない。
3. **後段監査と評価隔離**: 全受理宣言の公理依存を `Lean.CollectAxioms` で監査し、純粋な `.lean` ファイルへエクスポートして別プロセスの `lean` CLI で独立再検証する。現代数学カタログや 3 値モデル論的含意監査器（`evaluator/`）は探索器・報酬・学習データへ一切フィードバックしない。

*(注: 「完全に無前提」とは主張しません。`F1` の論理帰納型、等号補助規則、探索文法、列挙順、予算上限は明示的な帰納バイアスとして論文 §2.2 および実行マニフェストへ開示しています。)*

---

## 主要な実証結果（v3 / v3.2 / v3.3 / v4.0 反映）

| 実験トラック | 検証内容 | 主な定量結果（全条件：常駐カーネル公理 `0`・偽受理 `0`・CLI 対象 `2,550` 件すべて `100% PASS`） |
|---|---|---|
| **v4.0 自律的概念発明（観測的合同・不変写像 $\phi$）** | 行動分割の縮退から最小再帰不変写像 $\phi$ と核同値関係 `MG.Rel.Ker`（`Quotient` 公理ゼロ）を自律合成・証明（`100%` CLI `PASS`） | 全 6 スキーマ（41 二項演算）で **27 概念**（121 定理）を自律発明（`(0,1)` 自然数加法は誤発火 `0`）。`(0,1,1)` の $f(x,y)=c_1^{N_2(x)}(y)$ から **$N_2$ 計数正規化写像を自律発明**し `f(f(x,y),z)=f(y,z)` を帰納法ゼロ（`<40` AST）で導出。保留複雑等式 443 件で `Concept+Ind` が **`61.0%`**（具体補題 `54.6%`, 帰納のみ `35.9%`；難演算では `10% → 80%` 帰納法なし）、公平 MDL も `40,468 → 40,110` AST 圧縮。 |
| **v4.0 `Prop` 関係文法・高階 `IsHom`・2 二項演算** | 一般 `Prop` 関係・多相合成定理 `MG.Pred.IsHom_comp`・`['b2','b2']` 相互作用（`435/435` 宣言 `100%` CLI `PASS`） | 一般 `Prop` 文法で 26 関係合成 → **狭義前順序 5 個**（`(0,1)` 加法から $\le$ を自律導出）・**同値関係 12 個**。多相合成定理 `IsHom_comp` を 1 回証明し、重複排除済み一般準同型 **17 組**へ **9 件の 1 ステップ多相適用**。`['b2','b2']` で左右分配律を含む **14 法則**・**6 複合束**を発見。 |
| **v3.3 等予算転移（`H0-1 / H0-6`）** | 同一 16 未見目標上で 5 条件（`A`–`E`）を同一書換予算比較＋損益分岐点 $K^*$（`900/900` 宣言 `100%` CLI `PASS`） | 同一予算下の具体書換 `E` が `15/16 (93.75%)` まで肉薄（従来の大差の主因はサイズ上限 `<=5`）する一方、抽象転移 `D` は **`16/16 (100%)`**・**証明項 106 倍圧縮（3.0 vs 318.47 AST）**・**限界時間 10.5 倍高速**。形成費用 `8.95s` 込みの損益分岐点は **$K^* = 61.76$ 未見型**。 |
| **Track 1: 無限帰納型 `Reality-C`（6 条件細分化アブレーション）** | 6 探索無限型＋3 未見無限型における帰納法・再利用・自動補題・共通部分項一般化・抽象化の独立寄与測定（`100%` CLI `PASS`） | 固定 250 候補に対し：`R0` `0` → `R1`（帰納のみ）`63 (25.2%)` → `R1b`（+再利用）`75 (30.0%)` → `R2a`（+自動補題、一般化なし）`85 (34.0%)` → **`R2b`（+一般化）`179 (71.6%)`**（補助補題 `41` 件と合わせて `220` 件；帰納試行数は `1,134 → 829 (-26.9%)`・実行時間も `12.06s → 10.25s` に減少）。`R2c`（+抽象化）は探索側 `179` 件を変えず、未見型へ `16–24` 件の大規模一階導出等式を 1 ステップ転移（`overnight_v3` では `24/24` 件が具体探索未発見；等予算対照実験を v3.3 で実施）。一般文法パイロットでは準同型専用テンプレートなしで `34` 宣言（変数交換重複排除後 **`17` 組**）の二項準同型を再発見（`100%` CLI `PASS`）。 |
| **Track 2: 予算付き CEGAR 状態数×予算マトリクス** | `Reality-B` における状態数 `{8,12,16} × 予算 {4,5,6,8}` ＋ `24 × {6,8}` の交差実験（35 ユニーク世界・`260/260` 100% CLI `PASS`） | 予算固定でも状態数と予算の組合せによる再利用効果を確認（例：予算 5 固定で `8st +2.5pt → 12st +13.75pt → 16st +23.75pt`、予算 8 固定で `24st +22.5pt`）。全 14 セルで **0 敗（`58W-0L-72T`）**、MDL 圧縮 `20.2%–48.1%`。*(注: 有限グラフ到達可能性自体は BFS で $O(n+m)$ であり、制約付き証明探索における不変量再利用効果の測定。)* |
| **Track 3: 外発的探索順序学習 vs 単純・線形ベースライン** | 固定保留タスクバンク（60 未見世界/設定）上で `Random` / `StaticHeuristic` / `FeatureBucketGreedy` / `LinearOrderGuide` / `MLP_TaskOrderGuide` を比較 | 外発的 Lean 受理信号による学習はランダム・静的ヒューリスティック・バケット法を上回る（`+2.64〜+4.17 pt`）。一方、**線形ロジスティック回帰が 12 状態で MLP と同等（`88.61%` vs `89.03%`）、サイズ外 16 状態では MLP を上回った（`80.97%` vs `79.44%`, `13W-4L-43T`）**—現行特徴量では MLP の必然性なし（負の知見）。300 世代×5 シードでも観測された報酬悪用なし（`547W-4L-49T`）。 |
| **Track 4: Stage 1 大標本 200 世界＋`B2_neural`** | 有限等式抽象化（200 世界、`100%` CLI）と外発的適合予測フィルタ（60 訓練→60 評価、評価 `100%` CLI） | `cliff16`（`+1.0pt`）・`oos5`（`+0.9pt`）で未見演算における `B2 > B1/B0`。`B2_neural` は解答率 `91.1%` を維持しつつ利用時間 `-17.8%`・Lean 呼出 `-12.8%` を削減。*(負の知見: 形成費用込みでは `B0: 2.06s` に対し `B2: 8.06s` であり小規模有限表では総費用回収未達。)* |
| **Track 5: 3 値モデル論的参照多様体監査（v3.2 修正版）** | 自由代数正規形による `provably_entailed` 判定＋$n \in \{2,3,4\}$ の 7 参照多様体モデル（129 半群等）による反例探索＋例外分離 | 全 DB で `evaluation_error = 0`, `undetermined = 0`。`Reality-C` R2 は `6/6` が `provably_entailed`（非含意 `0/6`, 95% CI `[0.0%, 45.9%]`；4 列挙順感度実験でも `22/22` すべて `provably_entailed`）。Stage 1 有限表では `cliff16_80w` の `46/160`（`28.75%`, 95% CI `[21.9%, 36.4%]`）、全 200 世界の `114/412`（`27.67%`, 95% CI `[23.4%, 32.3%]`）が `not_entailed_by_tested_reference_varieties`。*(標本数・生成法の差を含むため、構造的分岐は今後の検証仮説として位置付け。)* |

---

## Quick Start

### 1. 環境構築（Lean 4.24.0 + `uv` Python 3.12+）

```powershell
# Python 環境同期
uv sync

# Lean 4.24.0 常駐カーネルのビルド
cd lean_backend
lake build
cd ..
```

### 2. コアテストの実行

```powershell
# 無限帰納型 Reality-C・非還元性監査・CEGAR・v4.0/v4.1 全検証テスト
uv run pytest tests/test_strict_discovery.py tests/test_infinite_inductive.py tests/test_overnight_v3_components.py tests/test_concept_invention.py tests/test_v40_prop_and_ishom.py tests/test_v40_baselines.py tests/test_v41_general_prop.py tests/test_v41_higher_order.py -q
```

### 3. 主要実験の再現コマンド

```powershell
# 1) 有限厳格ベースライン（F1 / F0 対照）
uv run python experiments/run_strict.py --foundation F1 --seed 0
uv run python experiments/run_strict.py --foundation F0 --seed 0

# 2) 無限帰納型 Reality-C（R0 / R1 / R2 アブレーション＋2演算複合理論＋未見無限型転送）
uv run python experiments/run_reality_c_infinite.py --ablation --out-dir runs/repro_reality_c

# 3) BFS 非依存・予算付き CEGAR 対照現実比較（Reality-A / B / D）
uv run python experiments/run_contrasting_realities.py --seeds-per-reality 10 --num-states 12 --step-budget 5 --out-dir runs/repro_cegar

# 4) 夜間統合スイート v3 全 5 トラック（チェックポイント対応・約 2.7 時間）
uv run python experiments/run_overnight_v3.py --out-dir runs/repro_overnight_v3 --max-wall-minutes 420
```

---

## リポジトリ構成

```text
MathGenesis/
├── lean_backend/           # Lean 4.24.0 常駐カーネル (F0/F1/F2, Core AST 検証, 公理監査)
├── engine/                 # 探索・証明・抽象化・自律的概念発明コア
│   ├── concept_invention.py       # v4.0 行動分割検出・最小再帰不変写像 φ 合成・観測的合同証明
│   ├── prop_relations.py          # v4.0 一般 Prop 関係文法 (R : A→A→Prop) と前順序/同値関係証明
│   ├── higher_order_predicates.py # v4.0 高階述語 IsHom・多相合成定理 IsHom_comp・重複排除準同型
│   ├── infinite_inductive.py      # 無限帰納型合成・汎用構造帰納・自動補助補題・存在量化
│   ├── grounded_worlds.py         # 離散状態遷移世界・予算付き CEGAR 不変量探索・特徴量抽出
│   ├── theory_bundler.py          # 構造ベース 1演算/2演算複合抽象理論束ね (MG.Theory.*)
│   ├── abstract_prover.py         # 抽象理論内部推論 (BoundedRewriteEngine) と 1ステップ転送
│   └── strict_finite.py           # 有限型・関数表・全ケース証明の厳格ベースライン
├── models/                 # 外生 Lean 受理信号のみで学習するゼロ事前知識モデル (PureMLP / PyTorch)
├── evaluator/              # 探索器から完全隔離されたオフライン評価器 (同型排除・モデル論的非還元性監査)
├── experiments/            # 再現可能なベンチマーク・夜間統合スイートランナー
├── tests/                  # 単体・反証・独立 Lean CLI 再検証テスト群
└── docs/                   # 論文ドラフト・設計書・全実験レポート・スナップショット
```
