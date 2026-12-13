# Project MathGenesis

**Lean 4.24.0 + Python による、数学分野の事前知識を遮断した自律的数学発見・概念抽象化フレームワーク**

Project MathGenesis は、既存の数学ライブラリ（`Init` / `Std` / `Mathlib`）・事前学習済みモデル・分野固有の法則テンプレートを一切与えず、`prelude` のみの最小依存型理論カーネル（`Foundation-0` / `Foundation-1`）の上で、**概念の自律生成・形式証明・横断的抽象化・未見構造への転送・外生信号のみによる自己学習**が成立する条件を検証する実験基盤です。

- **統合論文ドラフト**: [docs/PAPER_DRAFT.md](docs/PAPER_DRAFT.md)
- **最新実験統合レポート (v3 / v3.1)**: [docs/REPORT_OVERNIGHT_v3.md](docs/REPORT_OVERNIGHT_v3.md)
- **厳格探索仕様・知識境界**: [docs/PLAN_STRICT_DISCOVERY.md](docs/PLAN_STRICT_DISCOVERY.md) / [docs/RESEARCH_PROTOCOL.md](docs/RESEARCH_PROTOCOL.md)
- **初期設計仕様 (v0.1)**: [docs/DESIGN_v0.1.md](docs/DESIGN_v0.1.md)

---

## 知識遮断の3重防御（厳格条件）

すべての現行実験（`strict` / `Reality-C` / `Grounded Worlds` / `Overnight Suite v3`）は以下の不変条件を強制し、全トラックで **公理依存 `0`・偽課題受理 `0`・独立 `lean` CLI 再検証 100% `PASS`** を確認しています。

1. **環境隔離**: Lean 4.24.0 の常駐カーネルは `prelude` ビルド済みの `F0`（定数ゼロ）または `F1`（最小論理結合子・等号のみ、`Nat`・群・順序なし）のみを読み込み、`Init` / `Std` / `Mathlib` を完全遮断。
2. **構文制限**: 探索器とカーネル間は制限付き Core Term AST（JSON）のみを受け渡し、`axiom` / `sorry` / `import` / `partial` / `unsafe` / タクティクは AST スキーマ上に存在しない。
3. **後段監査と評価隔離**: 全受理宣言の公理依存を `Lean.CollectAxioms` で監査し、最後に純粋な `.lean` ファイルへエクスポートして別プロセスの `lean` CLI で独立再検証する。現代数学カタログやモデル論的非還元性チェッカー（`evaluator/`）は探索器・報酬・学習データへ一切フィードバックしない。

*(注: 「完全に無前提」とは主張しません。`F1` の論理帰納型、等号補助規則、探索文法、予算上限は明示的な帰納バイアスとしてマニフェストへ記録しています。また `run_v02_*` 等の旧テンプレート実装は比較用の歴史的コードとして分離しています。)*

---

## 主要な実証結果（v3 / v3.1）

| 実験トラック | 検証内容 | 主な定量結果（全条件：公理 `0`・偽受理 `0`・CLI `PASS`） |
|---|---|---|
| **Track 1: 無限帰納型 `Reality-C`** | 6 探索無限型＋3 完全未見無限型における汎用構造帰納・自動補助補題一般化・複数演算相互作用・存在量化・準同型・横断抽象化 | `R0`（帰納なし）`0` 件 → `R1`（帰納のみ）`63` 件 → **`R2`（自動補題＋再利用＋抽象化）`220` 件**（自動補題 `41`・複数演算 `206`・存在量化 `18`・異種型間準同型 `4`・抽象内部定理 `24`・**未見無限型への 1 ステップ転送 `24` 件**）。`R3` ニューラル帰納変数ガイドは `R2` より少ない試行回数（`829 → 816`）で `221.4` 件を達成。v3.1 では **2 演算・3 演算複合抽象理論（`['b2','u1','u1']`, `['u1','u1']`）の抽出と未見無限型転送（16 件）**も確認。 |
| **Track 2: 予算付き CEGAR（BFS なし）** | 対照的現実（`Reality-A/B/D`）× 3 サイズ（8/12/16 状態）× 25 世界（計 675 実行）での不変量探索・再利用・合成 | 散逸系 `Reality-B` で、既知不変量との合成 `s2_inv_compose`（`C1 → C2`）の解答率優位が **`+1.5pt`（8st）→ `+16.5pt`（12st）→ `+24.0pt`（16st: `59.0% → 83.0%`）** と拡大し、MDL を `-31.9%〜-38.2%` 圧縮。 |
| **Track 3: `C3` 真の探索ガイド** | Cherry-picking ゼロの**同一全 Lv3 課題集合**に対する外生ニューラル探索ガイド（180 世界対応比較）＋ 300 世代カリキュラム | `Reality-B` で `12st`: `80.6% → 84.5% (+3.9pt, 28W-10L-52T, CEGAR ステップ -6.7%)`、`16st`: `66.9% → 71.1% (+4.2pt, 27W-9L-54T, -4.9%)`。300 世代×5 シードでもハック・崩壊ゼロ（`547W-4L-49T`）。*(負の知見: 単調閉包 CEGAR の内部フロンティア選択は `TaskOrderGuide` に対し `+0.0pt` であり、効果の主因は基礎不変量の構築順。)* |
| **Track 4: Stage 1 大標本 200 世界＋`B2_neural`** | 有限等式抽象化（200 世界）と外生適合予測フィルタ（60 訓練→60 評価） | `cliff16`（`+1.0pt`）・`oos5`（`+0.9pt`）で未見演算における `B2 > B1/B0` を確認。`B2_neural` は総合解答率 `91.1%` を維持しつつ利用時間 `-17.8%`・Lean 呼出 `-12.8%` を削減。*(負の知見: 小規模有限表では `B0` 全ケース検査が速く、総費用回収は未達。)* |
| **Track 5: モデル論的非還元性監査** | 抽出された抽象理論 `MG.Theory.*` が標準代数多様体へ還元可能かをオフライン自動判定 | 構成的無限世界（`Reality-C`）は **`6 / 6` すべて標準多様体（Semigroup / Semilattice / UnaryIdempotent 等）へ自律収束**。一方、非制約有限演算世界（Stage 1 `cliff16_80worlds`）では `160` 理論中 **`46` 個（`28.7%`）が既知標準多様体から独立な真の非還元理論**（例：定数記号なしで右単位元を暗黙定義する差算／Ward 準群様構造）と判明。 |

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
# 無限帰納型 Reality-C・非還元性監査・CEGAR・Strict 基盤テスト
uv run pytest tests/test_strict_discovery.py tests/test_infinite_inductive.py tests/test_overnight_v3_components.py -q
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
├── engine/                 # 探索・証明・抽象化コア
│   ├── infinite_inductive.py  # 無限帰納型合成・汎用構造帰納・自動補助補題・存在量化・準同型
│   ├── grounded_worlds.py     # 離散状態遷移世界・予算付き CEGAR 不変量探索・特徴量抽出
│   ├── theory_bundler.py      # 構造ベース 1演算/2演算複合抽象理論束ね (MG.Theory.*)
│   ├── abstract_prover.py     # 抽象理論内部推論 (BoundedRewriteEngine) と 1ステップ転送
│   └── strict_finite.py       # 有限型・関数表・全ケース証明の厳格ベースライン
├── models/                 # 外生 Lean 受理信号のみで学習するゼロ事前知識モデル (PureMLP / PyTorch)
├── evaluator/              # 探索器から完全隔離されたオフライン評価器 (同型排除・モデル論的非還元性監査)
├── experiments/            # 再現可能なベンチマーク・夜間統合スイートランナー
├── tests/                  # 単体・反証・独立 Lean CLI 再検証テスト群
└── docs/                   # 論文ドラフト・設計書・全実験レポート・スナップショット
```
