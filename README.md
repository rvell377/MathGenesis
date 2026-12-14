# Project MathGenesis

**Lean 4.24.0 + Python による、数学ライブラリ非依存（Library-Free）の自律的代数理論形成・構造間転移フレームワーク**

Project MathGenesis は、既存の数学ライブラリ（`Init` / `Std` / `Mathlib`）・事前学習済みモデル・分野固有の法則テンプレートを与えず、`prelude` のみの最小依存型理論カーネル（`Foundation-0` / `Foundation-1`）の上で、**演算合成・自動補題発見と一般化・横断的抽象理論形成・未見構造への転移・外発的 Lean 受理信号のみによる探索順序学習**が成立する条件とその限界を検証する実験基盤です。

- **統合論文ドラフト (v4.2 — Quotient Discovery & High-Power Falsification Edition)**: [docs/PAPER_DRAFT.md](docs/PAPER_DRAFT.md)
- **v3.3 → v4.2 ロードマップ・スナップショット**: [docs/PLAN_v4_ROADMAP.md](docs/PLAN_v4_ROADMAP.md) / [docs/snapshots/v4_0_2026-12-14/](docs/snapshots/v4_0_2026-12-14/) / [docs/snapshots/v4_1_2026-12-14/](docs/snapshots/v4_1_2026-12-14/) / [docs/snapshots/v4_2_2026-12-14/](docs/snapshots/v4_2_2026-12-14/)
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

## 主要な実証結果（v4.2 反映）

| 実験トラック | 検証内容 | 主な定量結果（全条件：`used_axioms == []`・偽受理 `0`・独立 `lean` CLI `100% PASS`） |
|---|---|---|
| **v4.2 商代数構造の自律発見・法則昇格・グローバル統一MDL** | `36`スキーマ・`355`二項演算で冪等性・両側合同性・商演算 $\bar{f}(x,y):=\phi(f(x,y))$・法則昇格・`unresolved_refs=0` グローバルMDLを検証 | **`98`件の真の両側商代数**（左合同のみ`72`・非冪等`135`）と **`164`件の真の両側商代数法則昇格（結合律昇格`14/14`件すべてここ）**＋非商射影昇格`177`件（計`341`件、全件に公理ゼロLean生演算反証付き）。条件付き商持ち上げ証明 `89/89` vs ベースライン帰納法 `31/89`。Global Set-Cover MDLは既存解の純粋圧縮で `+0 AST`（`204,684` AST）である一方、**無バイアス Paretoフロンティアでは証明可能定理数を `1,286 → 1,357 (+71件)` へ拡張**。 |
| **v4.2 ゼロ特化汎用 `Prop` (Depth-2) & 動的テレスコープ高階反単一化** | `(0,1)` Nat-add特化分岐と固定5引数テーブルを完全撤去（静的テスト強制）し、`12`スキーマ Depth-2 `Prop`・`8`スキーマ異種140定理で検証 | スキーマ非依存の汎用反対称性証明器が `(0,1)/(0,1,1)/(0,1,1,1)/(0,2)` で半順序 **`8`件** を証明、Depth-2 で **`+79`件** の新規Lean定義関係を発見。動的テレスコープ反単一化がアリティ **`[3,4,5,7]`** の **`10`述語**・**`6`汎用合成定理**・**`38`件の1ステップ具体合成**（`480` Lean宣言）を自律発見。 |
| **v4.2 `D1–D4` 目標指向型抽象証明 & 20順列 $K=1..100$ 損益分岐点** | `210`独立未見目標（`1.5s`統一予算）で `A/B/C/E/D1/D2/D3/D4` 比較＋`100`未見スキーマの`20`ランダム順列分布＆非オラクル基礎公理監査 | `D1`（固定カタログ）`0/210 (0%)` → **`D2`（目標指向型抽象書換）`17/210 (8.1%)`**（両側McNemar $p=1.53\times 10^{-5}$）→ **`D3/D4` `89/210 (42.4%)`**（`E: 31.4%`を有意に上回る $p=2.38\times 10^{-7}$、一方 `B: 42.4%` に対し `(0,0)` で未超過）。転移マージナル／共通基礎総時間の損益分岐点は **`median K*=47.0` (IQR `[44.0, 51.25]`, 20/20交差)**。また、自動補助補題探索を省いたナイーブな非オラクル誘導直接帰納は完全バンドル一致 `0` 件（難公理には補助補題が必須という誠実な負の知見）。 |
| **v4.2 Level-3 異種3文法 (`n=60`) vs `QuickSpec-2-Faithful`** | `G1_left_rec` / `G2_right_rec` / `G3_nested_accum`（末尾再帰）の`60`スキーマ・`1,160`保持等式を総時間`20.0s`統一で直接比較（`180/180` CLI `PASS`） | 背景理論枝刈り（`5,165`件枝刈り）を備えた `QuickSpec_2_Faithful` が **`702/1,160 (60.52%)`**、`MG_v3_Gen` / `MG_v4_Concept` が **`701/1,160 (60.43%)`**（`0W-1L-59T`, $p=1.0$）。汎用等式証明率は互角であり、MathGenesisの差別化点が**3文法横断での構造的概念・商代数の自律発明（`18`概念・`341`法則昇格）**にあることを高検出力で実証。 |
| **Appendix A/B (Track 2 CEGAR/BFS & Track 3 1,100世界階層統計)** | 有限グラフCEGAR vs 厳密BFS＋`1,100`独立世界の2段階階層ブートストラップ＋Holm–Bonferroni補正 | 厳密BFSは`100%`解くが、`BFS_Cached`でLean証明時間`-49%〜-54%`・MDL`-41%〜-52%`。Track 3は `MLP/Linear > Random/Static`（Holm $p=0.0020$）が頑健に有意な一方、`MLP vs Linear`（Holm $p=0.107$）・`MPNN vs Random`（Holm $p=0.369$）は**不確定（inconclusive）**。 |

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
# 無限帰納型 Reality-C・非還元性監査・CEGAR・v4.0/v4.1/v4.2 全検証テスト (81 tests)
uv run pytest tests/ -q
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
