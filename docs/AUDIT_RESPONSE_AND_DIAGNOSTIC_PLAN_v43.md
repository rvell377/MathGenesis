# MathGenesis v4.2 外部監査記録・一次検証・v4.3 診断計画

- **作成日**: 2026-12-14
- **対象コミット**: `43a3df546cf8188a41f224514851b67ccc18ee58` (v4.2.1)
- **対象論文ドラフト**: [PAPER_DRAFT.md](PAPER_DRAFT.md)

---

## 1. 外部監査の総合判定と要点

- **判定**: Major Revision（厳格な国際会議基準では現状 Weak Reject 寄り）
- **定性スコア**: 論文全体 `64/100`（研究テーマ `85`、技術実装 `80`、形式厳密性 `77`、再現性 `68`、新規性 `55`、概念発見自律性 `53`、実験公平性 `48`、主張の適切性 `46`）
- **核心的批判**: 形式的概念生成・補助定理発見・抽象化・無公理形式証明を統合した研究システムとしての価値は認める一方、論文の主張が実測成果を上回っており、特に以下の実験設計・実装上の不整合がある。

---

## 2. コード・スナップショットによる一次検証結果（全件一致）

1. **`+71` 定理への条件付き問題（`lifted_goals`）混入 [P0]**
   - `experiments/run_v42_quotient_and_mdl.py` (L499–542) で、発見法則から生成した `lifted_goals`（89 問、商 89 vs ベースライン 31、差 58 問）を通常の `heldout` と同じ `goals_eval` に追加している。
   - さらに `docs/snapshots/v4_2_2026-12-14/quotient_mdl_summary.json` の `baseline.dep_closure_names` に `MG.Concept.Phi_*` が混入しており、ベースライン MDL 集計自体が条件付き目標に汚染されていることも確認。
   - 条件付き 89 問を差し引いた純粋 held-out 増加は最大 `13` 件（`1255 → 1268`）。

2. **held-out の `exclude_keys` 未渡し（データリーク懸念） [P0]**
   - `experiments/run_v42_quotient_and_mdl.py` (L399) で `generate_heldout_equations(schema, op, max_equations=max_heldout_per_op)` を呼ぶ際、`exclude_keys` が渡されていない。

3. **MDL「大域最適」の未証明 [P0]**
   - `engine/quotient_algebra.py` (L1629–1707) は前向き/後ろ向き貪欲＋単一追加削除（`<= 64` 概念時のみ 1-swap）であり、`Pareto frontier` (L1434–1488) も貪欲限界コスト最小化。大域最適性は未証明。

4. **商分類の論理バグ [P0]**
   - `engine/quotient_algebra.py` (L706–711) で未証明 135 件を `non_idempotent_normalizer` に分類しており、右側合同のみでも `left_congruence_only` に分類される。`Proved / Refuted / Unknown` の 3 状態分離と左右合同の区別が必要。

5. **代数法則テンプレートの明示埋め込み**
   - `engine/quotient_algebra.py` (L744–816) の `law_specs` に `assoc` / `comm` / `idem_op` / 左右単位元 / 左右吸収元が直接記述されており、Abstract の `without ... named algebraic law templates` と不整合。

6. **`two_sided_resynthesis_count == 0`**
   - `quotient_mdl_summary.json` (L22) で `0` を確認。

7. **動的 HO の入力バイアス [P1]**
   - `experiments/run_v42_dynamic_ho.py` (L132–205) は専用準同型・単調写像生成器からの 140 定理を入力プールとしている。

8. **`K*=47` の順列計算・CLI 再検証母集団**
   - `experiments/run_v42_d1_d4_transfer.py` (L639–688) は同一 100 スキーマの 20 順列であり、共通 `base_time_sec` の加算は marginal と数学的に同値。
   - `run_v42_quotient_and_mdl.py` の評価証明は `commit=False` で、最終 `.lean` エクスポートの独立 CLI 検証対象に含まれない。

9. **予備調査で見つかった商代数の重要事実**
   - `runs/v42_quotient_and_mdl/v42_quotient_export.lean` の予備解析で、14 件の `assoc` 昇格のうち 13 件は `ImgR`（右射影 $\bar{f}(x,y)=\phi(y)$）への退化であった一方、1 件（`MG.T004` 二分木上の `MG.Op.0403` × `MG.Concept.Phi_0022`）は**非結合な二分木演算から左背骨長モノイド $(\mathbb{N}, +, 0)$ への無限非退化商モノイド**であることが確認された。

---

## 3. 再考による戦略的論点整理

1. **評価指標の数学的ミスマッチ**: 商写像 $\phi$ は情報を捨てるため、元の演算 $f$ の純粋等式証明率や共有目標 MDL だけで商代数の価値を測るのは構造的に無理がある。`Q0–Q5` アブレーションを行う場合も、(a) 非退化商代数の発見数・効率、(b) 非退化商上での法則昇格、(c) 独立 held-out / 厳密 MDL への影響、の 3 軸で評価すべき。
2. **労力対効果の低い罠の回避**: HR / IsaScheme の Lean 4 独自再実装比較は `QuickSpec_2_Faithful` と同じ「本物ではない」批判を招くため、Related Work での厳密な位置づけに留める。v4.3 は新機能追加ではなく、反証・厳密化・引き算に徹する。
3. **3 つの論文路線（診断後に決定）**:
   - **路線 1（焦点化）**: Library-Free 帰納的理論探索における商構造の自動発見・形式認証・退化性解析・`Q0–Q5` アブレーション。
   - **路線 2（実証・反証研究）**: 無公理 Lean 4 環境で何が成立し何が限界か（商認証・構造縮約 vs 短期的 MDL=0、`D3/D4` vs `B`、QuickSpec 互角）をバイアスゼロで境界付けする実証研究。
   - **路線 3（統合技術報告 v4.3）**: プロジェクト全体の網羅的記録を維持しつつ全 P0 修正と過剰主張撤回を行う。

---

## 4. 方針決定前の 4 つの読み取り専用診断（実施予定）

コード改変・再実験の前に、既存データ（`runs/v42_quotient_and_mdl/`）から以下の 4 点を確定させる。

1. **診断 1（商代数の全数解剖）**: 全 98 件（および 72 / 135 件）の像サイズ $|\text{Im}(\phi)|$・定数性・左右射影性・非退化性・代数構造（同型類・無限/有限商）を全数集計し、非自明例をすべて洗い出す。
2. **診断 2（リークと `+13` 件の正体）**: 旧版 held-out と `baseline_lemmas` の重複件数、および純粋 held-out 上で concept/quotient のみが解いた定理の中身を特定する。
3. **診断 3（MDL 依存グラフの構造診断）**: 305 概念間の依存共有構造（連結成分サイズ）と厳密 0-1 最適化の可解性・真の最適値を確認する。
4. **診断 4（`two_sided_resynthesis == 0` の原因特定）**: サンプル検査を通過したのか、再合成探索が空振りしたのかを定量的に切り分ける。

---

## 5. 4 つの読み取り専用診断の確定結果（2026-12-14 実施完了）

`runs/v42_quotient_and_mdl/v42_quotient_mdl.db` から全 36 スキーマ・696 `RecursiveOp`・2,204 `baseline_lemmas`・305 概念/商代数を 100% AST ラウンドトリップ検証付きで復元し、旧版レポートの全指標（Baseline MDL `204,684`、Greedy MDL `205,162`、Pareto `1,286 / 1,357`、Lifted `89/89` vs `31/89`）と完全一致することを確認した上で、以下 4 点を確定した。

### 診断 1：全 305 商代数の退化性・構造分類・3 状態検証
- **定数写像（`|Im(phi)| == 1`）・定数演算・左射影は全 305 件中 `0` 件**。
- **`two_sided_quotient_algebra` 98 件の内訳**: **非退化（`non_degenerate`）82 件（83.7%）**＋右射影（`right_projection`, $\bar{f}(x,y)=\phi(y)$）16 件（16.3%）。
- **非退化 82 件の 4 つの代数的構造族**（うち Law Elevation あり 59 件・延べ 116 法則）:
  1. **無限可換モノイド族 `(Nat, +)` 型**: **15 件**（全件 Elevation あり。うち `MG.T004 (0,2)` 二分木上の `MG.Op.0403 / MG.Concept.Phi_0022` が唯一の真の非退化 `assoc` 昇格）
  2. **無限非可換モノイド族（自由モノイド/リスト連結型）**: **1 件**（`MG.T010 (0,0,1,1)`, `MG.Op.1005 / Phi_0078`, `|Im|=15->31`）
  3. **2 元ブール半束族（OR/AND 型, `|Im|=2`）**: **7 件**（全件 Elevation あり）
  4. **非結合マグマ族（リセット付き射影/条件分岐型）**: **59 件**（`|Im|=2`: 34 件、`|Im|=3..4`: 4 件、`|Im|>=6`: 21 件）
- **結合律昇格 14 件の真実**: 13 件は右射影（`right_projection`）由来、真の非退化結合律昇格は `MG.Op.0403 / Phi_0022` の **1 件のみ**。
- **3 状態分類の真実**:
  - `non_idempotent_normalizer` (135 件) = 真の非冪等（サンプル反例あり）**112 件** ＋ 未証明 `Unknown`（反例なし）**23 件**。
  - `left_congruence_only` (72 件) = 両側合同サンプル通過・未証明 `Unknown` **70 件** ＋ 真の左合同のみ **2 件**（右合同のみ 0 件）。

### 診断 2：held-out データリーク実測と `+13` 件の正体
- 純粋 held-out 総数 **3,015 件** のうち、**657 件（21.79%）** が探索済み `baseline_lemmas`（`MG.VLem.*` 43 + `MG.VT.*` 614）と一致するデータリークであった。
- リーク 657 件は **100%（657/657）が baseline で解けており**、旧版純粋 held-out の baseline 解決数 1,255 件の **52.35%** を占めていた。
- **Clean 非リーク held-out（2,358 件）上の真の性能**:
  - Baseline: **598 / 2,358 (25.36%)**
  - Augmented: **611 / 2,358 (25.91%)**（**`+13` 件すべてがリーク 0 件で残存**）
- **`+13` 件の内訳（診断 1 とのクロス照合）**:
  - 10 件（`MG.Op.0206` 5 件 + `MG.Op.1006` 5 件）は右射影商由来（`concept` / `quotient` 両方で証明可能）。
  - **3 件（`MG.Op.0604`, `MG.Op.0606`, `MG.Op.0906`）は非退化「2 元ブール半束」商由来**で、`concept_rewriting` では解けず **`prove_by_quotient_lifting` 単独でのみ証明可能**な純粋な商冪等性持ち上げ例（`f(f(x,x), y) = f(x, y)`）。

### 診断 3：MDL 依存グラフ構造と厳密 0-1 最適化
- 305 概念間の依存グラフは全条件（旧版 Mixed / 純粋 Held-Out / Clean 非リーク、および `v4.2_rule` / `relaxed`）で **完全に孤立点（最大連結成分サイズ = 1, `{1: 305}`）**。
- 連結成分ごとの**厳密 0-1 最適化（数学的に大域最適性が証明された Exact Solver）**の結果、全条件で **採用概念数 0（削減量 `+0 AST`）が真の大域最適解**であり、貪欲法との差は `0` であった。
  - Clean 非リーク held-out（598 共有目標）の厳密大域最適 MDL: `99,722 AST`（0 概念）。
- 理由: 短縮可能な 2 概念（`concept_0079`, `concept_0006`）の共有目標が各 2 件しかなく、証明短縮（`-132〜-152 AST`）に対して依存閉包オーバーヘッド（`+402〜+418 AST`）を償却できない。
- 現構造では外部 MILP ソルバ（`scipy` 等）は不要であり、連結成分分解＋厳密探索をエンジンに組み込むだけで追加依存ゼロの大域最適保証が得られる。

### 診断 4：`two_sided_resynthesis_count == 0` の原因特定（漏斗分析）
- 305 件中、174 件は `_phi_passes_cong2_sample == True` でスキップ、131 件が再合成に突入し、**131/131（100%）が `bi_part.triggered == False` で脱落**。
- **根本原因 ①（数学的欠陥）**: 131 件すべてに左単位元（`f(c0, s) = s`）が存在するため、`detect_two_sided_behavioral_partition` が生の項等号で `sig_r = (f(p, s))` を比較すると $f(c_0, a)=f(c_0, b) \iff a=b$ が強制され、常に自明な離散分割（$k=n$）になる。
- **根本原因 ②（実装バグ）**: `discover_quotient_algebra` の `ops_map` に `nested_rec` の基底単項演算 `uop`（`MG.Op.XX00`）が渡されておらず、`nested_rec` 全 61 件（本来 51 件が `cong2` サンプル通過、うち `left_congruence_only` 24 件）が未簡約のまま誤って失敗判定されていた。

---

## 6. 先行研究調査と 7 つの補完点（v4.3 確定ロードマップ）

### 6.1 先行研究との厳密な位置づけ
- **商構造の自動発見**:
  - **HR (Colton 1999–2002)**: 有限モデル＋一階論理 ATP による概念発明（商群・剰余類は難所）。無限帰納型上の再帰的正規化写像 $\phi$ 合成と無公理依存型証明は未実施。
  - **QuickSpec / HipSpec / Hipster / TheSy**: 帰納型上の既存関数間の等式補題発見（ランダムテストまたは e-graph + SyGuE）。新規正規化写像 $\phi$ の自律合成や生演算反証付き Law Elevation 認証は行わない。
  - **IsaScheme (2012) / RoughSpec / Lemmanaid (2024)**: テンプレートベースの法則探索。MathGenesis の `law_specs` は検証プローブ側でこの系譜に当たるため、論文から `without named algebraic law templates` を撤回し正直に位置づける。
  - **Isabelle `quotient_package` / Lean `Quot` / Coq Setoids**: 人間が与えた同値関係からのリフト支援であり、正規化写像自体の自動発見ではない。
- **抽象化・MDL 圧縮の限界実証**:
  - **DreamCoder (2021) / Stitch (2023) / Babble (2023)** および **2025–2026 Lean 4 圧縮・ライブラリ学習研究（LeanLean, DreamProver, VeriBase, Compression Debt 分析）** に対し、MathGenesis は **LLM なし・Mathlib なしの完全制御 Library-Free 環境＋厳密 0-1 最適化（大域最適証明付き）** により、短期的共有目標 MDL の償却限界をヒューリスティック誤差ゼロで定量証明できる点が差別化点。

### 6.2 計画に組み込む 7 つの補完点
1. **非退化性（非定数・非左射影・非右射影）の Lean 4 無公理形式認証**（サンプル推定からの脱却）
2. **3 状態分類の `Refuted`（非冪等・非両側合同）の Lean 4 無公理反証**
3. **代表ケーススタディ `MG.T004` 二分木 `Op.0403 / Phi_0022` $\cong (\mathbb{N}, +, 0)$ の同型性の Lean 4 無公理形式証明**
4. **公平設計の `Q0–Q4` アブレーション**（`Q2`/`Q3` にも `Q4` と同一の `recursor` 構文空間と同一予算を与え、`Q3` を強い直接冪等列挙ベースラインとする）
5. **生成文法バイアス（左単位元・左吸収元の頻度）と法則昇格 80% 偏りの因果分析**
6. **MDL = 0 の償却閾値（Amortization Threshold: 共有目標 $M$ 件で正の圧縮に転じる条件）の定量導出**
7. **Clean held-out の成功評価証明を含む独立 `lean` CLI 100% 検証と完全再現マニフェスト**

---

## 7. v4.3 実装・実験・論文改訂 完了サマリー（2026-12-14）

- **Phase A（P0 厳密化＋形式認証強化）完了**:
  - `engine/quotient_algebra.py`: 3 状態分類（`Proved / Refuted / Unknown`＋全 `Refuted` の Lean 4 無公理否定定理）、4 定理による非退化性 Lean 無公理認証、有限 Cayley 同型キー、`collect_lemma_exclude_keys`、連結成分分解 Exact 0-1 Global MDL (`is_exact_global_opt=True`)＋償却閾値、`extra_ops` (`uop` 欠落バグ修正) を実装。
  - `experiments/run_v43_quotient_and_mdl.py` (36 スキーマ・355 演算・1,014.22s): 全 9,051 宣言（ライブラリ 7,708 + 評価証明 1,343）独立 `lean` CLI 100% `PASS`。98 両側商中 **82 件 (83.7%)** が Lean 認証済み非退化（4 構造族・有限 Cayley 同型類 4 類）、非退化両側 Law Elevation **116 件**（`assoc` 1 件）。Clean 非リーク held-out (2,951 問) `1,040 → 1,059 (+19; 非退化 +3)`、条件付き lifted は分離 (`89/89` vs `31/89`)。Exact 0-1 MDL `152,146 AST` (`0/305` 概念、償却閾値 `6–7` 共有目標)。文法バイアス `352/355 (99.2%)` が左単位元を持つことを定量確認。
- **Phase B（査読突破の核実験）完了**:
  - `experiments/run_v43_case_study_iso.py` (3.78s, CLI `PASS`): `MG.BinTree` 上の非結合演算の商代数 $\cong (\mathbb{N}, +, 0)$ を 5 つの無公理同型・準同型定理＋非退化 4 定理で完全形式証明。
  - `experiments/run_v43_q0_q4_ablation.py` (12 スキーマ・115 演算・933 Clean held-out・5/5 CLI `PASS`): 弱合同直接探索（`Q2`: 46 非退化商 / 5 族 / 3 `assoc` 昇格、`Q3`: 38 / 42 昇格 / 44.9s）が商多様性で優位な一方、Clean held-out 書換増分では `Q4` (`+19`) が `Q2 (+2)`・`Q3 (+4)`・`Q0/Q1 (+0)` を 4.75×–9.5× 上回るトレードオフを発見。全条件 Exact 0-1 MDL `45,586 AST` (`0` 概念)。
- **Phase C（論文・README・スナップショット）完了**:
  - `docs/PAPER_DRAFT.md` と `README.md` を v4.3 へ全面改訂（全過剰主張撤回、HR/IsaScheme/RoughSpec/TheSy/QuickSpec/DreamCoder/Stitch/LeanLean 位置づけ強化）。
  - スナップショット一式を `docs/snapshots/v4_3_2026-12-14/` に保存。
