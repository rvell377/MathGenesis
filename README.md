# Project MathGenesis

**Lean 4.24.0 + Python による、数学ライブラリ非依存（Library-Free）の自律的代数理論形成・構造間転移フレームワーク**

Project MathGenesis は、既存の数学ライブラリ（`Init` / `Std` / `Mathlib`）・事前学習済みモデルを与えず、`prelude` のみの最小依存型理論カーネル（`Foundation-0` / `Foundation-1`）の上で、**帰納的データ型と演算の合成・商代数構造の自動発見と無公理形式認証（非退化性・3状態分類・同型性）・厳密 0-1 MDL と抽象化の限界実証**を行う実験基盤です。

- **統合論文ドラフト (v4.5 — Hardened Claim-to-Theorem Certification, Causal Attribution & Verifiable Artifact Edition)**: [docs/PAPER_DRAFT.md](docs/PAPER_DRAFT.md)
- **v4.5 外部監査対応・設計記録**: [docs/AUDIT_v45_PLAN.md](docs/AUDIT_v45_PLAN.md)（v4.4: [docs/AUDIT_v44_PLAN.md](docs/AUDIT_v44_PLAN.md) / v4.3: [docs/AUDIT_RESPONSE_AND_DIAGNOSTIC_PLAN_v43.md](docs/AUDIT_RESPONSE_AND_DIAGNOSTIC_PLAN_v43.md)）
- **スナップショット（1対1証明書マニフェスト & `.lean.gz` 同梱）**: [docs/snapshots/v4_5_2026-12-14/](docs/snapshots/v4_5_2026-12-14/) / [docs/snapshots/v4_4_2026-12-14/](docs/snapshots/v4_4_2026-12-14/) / [docs/snapshots/v4_3_2026-12-14/](docs/snapshots/v4_3_2026-12-14/)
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

## 主要な実証結果（v4.5 厳密 Claim-to-Theorem・5条件非退化・因果分離・公開マニフェスト反映）

| 実験トラック | 検証内容 | 主な定量結果（全条件：`used_axioms == []`・偽受理 `0`・独立 `lean` CLI `100% PASS`） |
|---|---|---|
| **v4.5 厳密 Claim-to-Theorem 商認証・4条件因果分離・All-Candidate Exact AST コスト** | `36`スキーマ・`355`二項演算（**全`10,005`宣言を独立`lean` CLI `100% PASS`**）。Lean 定理名必須ガード・5条件非退化 (`CertNonIdentityPhi` 含む)・`B`/`B+C`/`B+Q`/`B+C+Q` 分離・1対1マニフェスト (`2,301` 行) & `v45_quotient_export.lean.gz` (`321 KiB`) 公開 | **`98`件の両側商インスタンス**のうち **`82/98` が5条件すべて無公理 Lean 認証非退化**（Lean 認証モノイド `23` 件・Lean 反証済み非結合左単位マグマ `54` 件・未分類 `5` 件）、`16/98` が `ImgR` による Lean 認証右射影。Clean held-out (`2,951` 問): **`B=1,040` / `B+C=1,056 (+16)` / `B+Q=1,059 (+19)` / `B+C+Q=1,059`**（非退化商由来 `+3` は 3/3 = 100% が Quotient 単独でのみ証明；スキーマ単位ペア置換検定 $p_\text{perm}=0.1296$ 全利得 / $0.5075$ 非退化）。**All-Candidate Exact 0-1 AST コスト (`is_exact_over_retained_candidates=True`)** で **`0/305` 概念 (`152,146` AST, vs Greedy `152,682`)** が厳密最適。 |
| **v4.5 `2×2` 要因 (`{Random, Enum} × {weak, factor}`) + 参照3条件 (`Q0, Q1, Q4`)** | `12`スキーマ・`115`演算・全`15/15` runs 独立`lean` CLI `PASS`・5条件非退化・`Q4` 再走査時間 (`1.015s`) 計測分離・スキーマ単位ペア置換検定 & 2段階階層ブートストラップ | **`Q1` が `115/115` 両側商 (`115/115` `proved_constant_phi`, `0/115` 非退化)**。非退化商発見数では `Q3_factor` (`61`, $p_\text{perm}=0.0041$)・`Q2_factor` (`60.4 ± 0.9`, $p_\text{perm}=0.0021$, 階層 95% CI `[-41.4, -11.8]`) が `Q4` (`35`) を有意に上回る。一方、Clean 利得件数では `Q4` (`+19`, 非退化 `+3`, 最速探索 `59.6s`) が `Q2_factor`/`Q3_factor` (`+2`, 非退化 `+0`) を上回る（階層 95% CI `[+2.0, +37.0]`、ペア置換 $p_\text{perm}=0.1174$–$0.1287$）。 |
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
# 1) v4.5 厳密 Claim-to-Theorem 商認証・因果分離・1対1マニフェスト（36 スキーマ）
uv run python experiments/run_v45_quotient_and_mdl.py --max-schemas 36 --out-dir runs/v45_quotient_and_mdl --time-budget-sec 1500

# 2) v4.5 2×2 要因 + 参照3条件 Q0–Q4 比較実験（12 スキーマ・7 条件・5 シード）
uv run python experiments/run_v45_q0_q4_factorial.py --schemas 12 --seeds 4401,4402,4403,4404,4405 --workers 3 --out-dir runs/v45_q0_q4_factorial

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
