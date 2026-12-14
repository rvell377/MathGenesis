# Project MathGenesis

**Lean 4.24.0 + Python による、数学ライブラリ非依存（Library-Free）の自律的代数理論形成・構造間転移フレームワーク**

Project MathGenesis は、既存の数学ライブラリ（`Init` / `Std` / `Mathlib`）・事前学習済みモデルを与えず、`prelude` のみの最小依存型理論カーネル（`Foundation-0` / `Foundation-1`）の上で、**帰納的データ型と演算の合成・商代数構造の自動発見と無公理形式認証（非退化性・3状態分類・同型性）・厳密 0-1 MDL と抽象化の限界実証**を行う実験基盤です。

- **統合論文ドラフト (v4.4 — Claim-to-Theorem Lean Certification, Factorial Ablation & All-Candidate Exact MDL Edition)**: [docs/PAPER_DRAFT.md](docs/PAPER_DRAFT.md)
- **v4.4 外部監査対応・設計記録**: [docs/AUDIT_v44_PLAN.md](docs/AUDIT_v44_PLAN.md)（v4.3 記録: [docs/AUDIT_RESPONSE_AND_DIAGNOSTIC_PLAN_v43.md](docs/AUDIT_RESPONSE_AND_DIAGNOSTIC_PLAN_v43.md)）
- **スナップショット**: [docs/snapshots/v4_4_2026-12-14/](docs/snapshots/v4_4_2026-12-14/) / [docs/snapshots/v4_3_2026-12-14/](docs/snapshots/v4_3_2026-12-14/) / [docs/snapshots/v4_2_2026-12-14/](docs/snapshots/v4_2_2026-12-14/)
- **最新実験統合レポート (v3 / v3.1)**: [docs/REPORT_OVERNIGHT_v3.md](docs/REPORT_OVERNIGHT_v3.md)
- **厳格探索仕様・知識境界**: [docs/PLAN_STRICT_DISCOVERY.md](docs/PLAN_STRICT_DISCOVERY.md) / [docs/RESEARCH_PROTOCOL.md](docs/RESEARCH_PROTOCOL.md)

---

## 知識遮断の3重防御（厳格条件）

すべての現行実験（`strict` / `Reality-C` / `Grounded Worlds` / `Overnight Suite v3` / `Audit Suite v3.2`）は以下の不変条件を強制し、常駐 Lean 4.24.0 カーネルで **公理依存 `0`・偽課題受理 `0`** を確認しています。別プロセスの `lean` CLI による独立再検証は、`overnight_v3` で評価実行 `1,783 / 3,683` 件（`48.4%`、Track 1/2/4 は `100%`、Track 3A/3B は `16.7%` 標本）、`v3.2` 監査スイートで `471 / 871` 件（Track 1/2/文法感度/準同型パイロットは `100%`、Track 3 ベースラインは `33.3%` 標本）を実施し、**再検証対象すべてが `100.0% PASS`** しています。

1. **環境隔離**: Lean 4.24.0 の常駐カーネルは `prelude` ビルド済みの `F0`（定数ゼロ）または `F1`（最小論理結合子・等号のみ、`Nat`・群・順序なし）のみを読み込み、`Init` / `Std` / `Mathlib` を完全遮断。
2. **構文制限**: 探索器とカーネル間は制限付き Core Term AST（JSON）のみを受け渡し、`axiom` / `sorry` / `import` / `partial` / `unsafe` / タクティクは AST スキーマ上に存在しない。
3. **後段監査と評価隔離**: 全受理宣言の公理依存を `Lean.CollectAxioms` で監査し、純粋な `.lean` ファイルへエクスポートして別プロセスの `lean` CLI で独立再検証する。現代数学カタログや 3 値モデル論的含意監査器（`evaluator/`）は探索器・報酬・学習データへ一切フィードバックしない。

*(注: 「完全に無前提」とは主張しません。`F1` の論理帰納型、等号補助規則、探索文法、列挙順、予算上限は明示的な帰納バイアスとして論文 §2.2 および実行マニフェストへ開示しています。)*

---

## 主要な実証結果（v4.4 Claim-to-Theorem Lean 認証・2×2+1 要因実験反映）

| 実験トラック | 検証内容 | 主な定量結果（全条件：`used_axioms == []`・偽受理 `0`・独立 `lean` CLI `100% PASS`） |
|---|---|---|
| **v4.4 Claim-to-Theorem 商代数認証・層化統計・All-Candidate Exact 0-1 MDL** | `36`スキーマ・`355`二項演算（**全`9,700`宣言＝ライブラリ`8,357`＋全評価証明`1,343`＋多相一般持ち上げ定理 `MG.Lift.FactorL_OpIdem` を独立`lean` CLI `100% PASS`**）。サンプル入力ゼロの Lean 定理のみ代数分類、10,000回 Cluster Bootstrap 95% CI、LOGO 感度分析、全候補保持 Exact 0-1 MDL | 厳密 3 状態分類で **`98`件の両側商代数**（`82/98` が Lean 認証非退化、`16/98` が `ImgR` による Lean 認証右射影）。サンプル入力ゼロの Lean 定理分類で、非退化 82 件を **Lean 認証モノイド `23` 件**（非冪等 `15`・冪等 `7`・非可換非冪等 `1`）、**Lean 反証済み非結合左単位マグマ `54` 件**、未分類非退化 `5` 件に厳密分類（観測的可換 `22` 件・閉部分代数表 `4` 類は未証明メモとして分離）。重複除去 Clean held-out (`2,951` 問) は `1,040 → 1,059 (+19; +0.64 pp, Cluster Bootstrap 95% CI [0.03, 1.49]; 非退化 +3, CI [0.00, 0.27])`。**All-Candidate Exact 0-1 MDL (`is_exact_over_retained_candidates=True`, 最大 59,049 通り)** で **`0/305` 概念 (`152,146` AST, vs Greedy `152,682`)** が保持候補上の厳密最適。 |
| **v4.4 2×2+1 要因 `Q0–Q4` 商発見アブレーション** | `12`スキーマ・`115`演算・7条件（`Q0`, `Q1`, `Q2_weak/factor` 5シード, `Q3_weak/factor`, `Q4`）・失敗時リトライ＆統一候補/時間計測（**全`15/15` runs 独立`lean` CLI `PASS`**） | **`Q1` 定数写像が `115/115` 両側商 (`115/115` `proved_constant_phi`, `0/115` 非退化)** で理論期待値と 100% 一致。左因子化要求を追加した `Q2_factor (+2.0 ± 0.0, 非退化 +0.0)`・`Q3_factor (+2, 非退化 +0)` でも `Q4` (`+19`, 非退化 `+3` / 右射影 `+16`, 最速 `319.0s`) の Clean held-out 利得は再現できず、全4比較で Cluster Bootstrap 95% CI 下限が $> 0$。一方、商発見数では `Q3_factor` (`61` 非退化商・`68` 昇格) が `Q4` (`35`・`40`) を大きく上回る ($p < 0.0001$) トレードオフを実証。 |
| **v4.3 事後無公理同型ケーススタディ (`BinTree / ~_phi ≅ (Nat, +, 0)`) & 多相持ち上げ定理** | 自律発見された非結合二分木商 (`MG.Op.0403`) に対し、ケーススタディ専用写像・証明で $(\mathbb{N}, +, 0)$ との同型性を `F1` 認証＋多相 `MG.Lift.FactorL_OpIdem` を無公理証明 | 5 つの同型・準同型定理＋非退化 4 定理＋非結合反証＋商結合律を **`3.78s`・独立 `lean` CLI `PASS`** で完全証明（同型写像・証明構成はケーススタディ専用コードであることを明記）。`MG.Lift.FactorL_OpIdem` が非退化 Clean 利得 `+3` の一般法則を形式化。 |
| **v4.2 抽象転移 (`D1–D4`) & `QuickSpec`-inspired 比較** | `210`独立未見目標（`1.5s`予算）＋`60`スキーマ異種 3 文法（`1,160`等式、`20.0s`統一予算） | `D2` (`8.1%`) は `D1` (`0%`) を改善（$p=1.53\times 10^{-5}$）する一方、`D3/D4` (`42.4%`) は `B` (`42.4%`) に対し `(0,0)` で未超過（実行時間 `+16.9%` 増）。`QuickSpec`-inspired baseline (`60.52%`) と `MG_v4_Concept` (`60.43%`) は汎用等式証明率で差なし（$p=1.0$）。 |
| **Appendix A/B (Track 2 CEGAR/BFS & Track 3 1,100 世界階層統計)** | 有限グラフ CEGAR vs 厳密 BFS＋`1,100`独立世界の 2 段階階層ブートストラップ＋Holm–Bonferroni 補正 | 厳密 BFS は `100%` 解くが `BFS_Cached` で Lean 証明時間 `-49%〜-54%`・MDL `-41%〜-52%`。Track 3 は `MLP/Linear > Random/Static`（Holm $p=0.0020$）が有意な一方、`MLP vs Linear`（$p=0.107$）・`MPNN vs Random`（$p=0.369$）は不確定。 |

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
# 1) v4.4 Claim-to-Theorem 商代数認証・層化統計・All-Candidate Exact 0-1 MDL（36 スキーマ）
uv run python experiments/run_v44_quotient_and_mdl.py --max-schemas 36 --out-dir runs/v44_quotient_and_mdl --time-budget-sec 1400

# 2) v4.4 2×2+1 要因 Q0–Q4 商発見アブレーション（12 スキーマ・7 条件・5 シード）
uv run python experiments/run_v44_q0_q4_factorial.py --schemas 12 --seeds 4401,4402,4403,4404,4405 --workers 3 --out-dir runs/v44_q0_q4_factorial

# 3) v4.3 事後無公理同型ケーススタディ (BinTree / ~_phi ≅ (Nat, +, 0))
uv run python experiments/run_v43_case_study_iso.py --out-dir runs/v43_case_study_iso

# 4) 有限厳格ベースライン（F1 / F0 対照）
uv run python experiments/run_strict.py --foundation F1 --seed 0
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
