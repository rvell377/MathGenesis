# MathGenesis v4.3 第二次外部監査記録 & v4.4 設計・実行計画

- **作成日**: 2026-12-14
- **対象コミット**: `065de98e2cc7316044aad43d3eaee8ea789c92e9` (v4.3)
- **前回監査からの推移**: `64 / 100` (v4.2) → **`74 / 100` (+10 pt, 技術実装 `85 / 100`, 形式厳密性 `82 / 100`, 主張適切性 `75 / 100`)**

---

## 1. 第二次外部監査で確定した P0/P1 課題と DB 追加調査結果

| 監査指摘 | コード・DB 照合で確定した実態 | v4.4 での解決方針 |
|---|---|---|
| **§3 代数分類・退化分類の有限サンプル依存 [P0]** | `v43_quotient_mdl.db` 照合により、実は **16/16 の `right_projection` はすでに `MG.Concept.ImgR_*` で Lean 普遍証明済み**、**23/82 の非退化両側商はすべて `Assoc` + `LeftId` + `RightId` が Lean 証明済みの真の Monoid**（うち 7 件は `OpIdem` も Lean 証明済み）だった。唯一未証明は `Comm` (`0/22`) と有限台集合サイズ網羅性のみ。 | **Claim-to-Theorem 不変条件**: 分類器は Lean 証明済み・反証済み定理のみを入力にする（サンプル変数排除）。`f_bar` の `Assoc`/`Comm`/`OpIdem` にも Lean 反証 (`QuotRefute_*`) を付与し、23 Monoids / 7 Idempotent Monoids / 16 Non-Idempotent Monoids / 1 Non-Commutative Monoid / 59 Non-Associative Left-Unital Magmas / 16 Proved Right-Projections を 100% Lean 認証ベースで確定。未証明項目は `observational_notes` に厳密分離。 |
| **§4 `Q1`（定数写像 `c0`）の `0 / 115` 異常 [P0]** | `ablation_Q1.db` 照合により、`Idem` は `115/115`、`CongR` は `91/115` だったが、`∀ x, phi x = c0` 補題を使わず帰納法に任せたため `CongL`/`Cong2` が `0/115` になっていた。 | 定数写像 `∀ x, phi x = c0` 補題（1 ステップ帰納法＋`Eq.refl c0`）を追加し、`Q1` が **115/115 両側商・115/115 `proved_constant_phi`・0/115 非退化** になることを単体テストで強制。 |
| **§5 Exact MDL の事前縮約（`c_info` vs `q_info`） [P0]** | `quotient_algebra.py` L1891–1904 で AST が短い方だけ残していたため、証明はやや長いが依存閉包が圧倒的に小さい候補を落とす反例が存在。 | 事前縮約を撤廃し、各目標 $i$ の取得済み全候補 $P_i \subseteq \{\text{Baseline}, \text{Concept}, \text{Quotient}\}$ を丸ごと保持して連結成分ごとの厳密 0-1 最適化（$\prod_{i \in C} |P_i|$）を実行。監査 §5.1 反例を単体テストで永久保証。 |
| **§7 `Q0–Q4` の交絡・単一シード・打ち切り・計測不統一 [P1]** | `Q2/Q3` は `Cong2` のみ、`Q4` は `FactorL` を要求しており探索方式と要求性質が交絡。`Q2` は単一シード、`Q2/Q3` は最初の 1 候補で打ち切り、`Q4` の候補評価数が未計測。 | **2×2+1 要因分離（7 条件）**: `Q0` / `Q1` / `Q2_weak` (3 seeds) / `Q3_weak` / `Q2_factor` (3 seeds) / `Q3_factor` / `Q4`（すべて同一構文空間・予算内で Lean 認証成功まで retry・候補評価数と時間を全条件統一計測）。 |
| **§6.1 / §8.1 / §12 表現厳格化・一般持ち上げ定理 [P0]** | `Zero-leakage`、`Exact global optimum`、右射影 2 概念からの損益分岐一般化、同型ケーススタディの手動/自動境界に曖昧表現が残存。 | §12 の 9 表現を全修正。`BinTree ≅ (Nat,+)` の同型写像構築が事例専用コードによる事後形式認証であることを明記。一般持ち上げ定理 `FactorL ∧ OpIdem(f_bar) ⇒ f(f(x,x), y) = f(x, y)` を多相 Lean 4 無公理定理として形式化し、非退化 +3 件がその具体化であることを位置づける。 |

---

## 2. v4.4 と v5.0 の明確なスコープ分離

- **v4.4（本論文の完全厳密化・クローズ）**:
  - 上記 5 項目の完遂のみに集中し、技術報告・ワークショップ・CICM / AITP 水準で実験・形式厳密性の欠陥ゼロ（目標 83–88/100）を確定させる。
- **v5.0（次期フェーズへ分離 — v4.4 には混ぜない）**:
  - $P_1 \dots P_5$ の一階論理含意網・有限反例探索（Prover9/Mace4 との重複リスク回避）
  - 左単位元なし新演算文法、複数演算の同時商、同型写像の自動合成探索、長大等式での MDL 圧縮実証。

---

## 3. v4.4 実行ステップと所要時間見積もり（計 約 60〜80 分）

1. **Step 1（約 15 分）**: `engine/quotient_algebra.py` の 3 不変条件改修（100% Lean 認証ベース分類＋`f_bar` 反証＋定数写像補題＋Exact MDL 3 択全候補保持）＋一般持ち上げ多相 Lean 定理＋`tests/test_v44_audit_rigor.py` 追加＆単体テスト通過。
2. **Step 2（約 17 分）**: 36 スキーマ完全再現実験（`run_v44_quotient_and_mdl.py`、全評価証明コミット＋独立 `lean` CLI 100% PASS）。
3. **Step 3（約 25〜35 分）**: 2×2+1 交絡解消アブレーション（`run_v44_q0_q4_factorial.py`、12 スキーマ、`Q2` 3 シード、retry-on-failure、候補数統一計測、全条件独立 `lean` CLI 100% PASS）。
4. **Step 4（約 15 分）**: `docs/PAPER_DRAFT.md`・`README.md` の厳格改訂（§12 全表現修正＋スナップショット `docs/snapshots/v4_4_2026-12-14/` 保存）＋全テストスイート PASS＋GitHub プッシュ＋Supermemory 同期。

---

## 4. 追加統計強化（監査 §10・§7 対応）

1. **スキーマ単位 Cluster Bootstrap 95% CI (10,000 回) ＋ 演算単位 Exact Paired Sign Test**（36 スキーマおよび 2×2+1 アブレーション）
2. **3 文法層別集計 (`left_rec` / `shallow_case` / `nested_rec`) ＋ Leave-One-Grammar-Out (LOGO) 感度表**
3. **`standard (6)` vs `fresh (30)` 一般化層別比較**
4. **`Q2_weak` / `Q2_factor` の 5 シード化 (`[4401..4405]`) ＋ 全条件での非退化/右射影増分分解 ＋ 要因間ペアワイズ検定**


---

## 6. v4.4 完了サマリー（2026-12-14 実施・検証済み）

すべての Step 1〜4 が完了し、全実験で独立 Lean 4 CLI `PASS` (`used_axioms == []`, `false_accepted == 0`) を確認しました。

- **Step 1 (エンジン不変条件 & 単体テスト)**:
  - `engine/quotient_algebra.py`: `Q1` 定数正規化写像の `MG.Quot.ConstPhi_*` 証明、$\bar{f}$ 法則の Lean 反証定理 `QuotRefute_*`、サンプル入力ゼロの `classify_quotient_algebra_from_lean_theorems`、Lean 定理ベースの退化分類（`proved_constant_phi`, `proved_right_projection`, `proved_left_projection`, `certified_non_degenerate`）、多相一般持ち上げ定理 `MG.Lift.FactorL_OpIdem`、全候補保持（`Baseline`/`Concept`/`Quotient` 事前剪定なし）Exact Connected-Component 0-1 MDL を実装。
  - `tests/test_v44_audit_rigor.py` を追加。
- **Step 2 (36 スキーマ完全再現実験 + 層化統計)**:
  - `docs/snapshots/v4_4_2026-12-14/quotient_mdl_v44_report.md` / `quotient_mdl_v44_summary.json`
  - **9,700 宣言**（ライブラリ 8,357 + 評価証明 1,343 + `MG.Lift.FactorL_OpIdem`）すべて独立 Lean 4 CLI `PASS`（924.46s）。
  - Lean 認証代数分類（サンプル入力ゼロ）: 非退化 82 件 = **Lean 認証モノイド 23 件**（非冪等 15・冪等 7・非可換非冪等 1）+ **Lean 反証済み非結合左単位マグマ 54 件** + 未分類非退化 5 件。退化 16 件 = 全件 `proved_right_projection`（`ImgR` 証明済み）。
  - Clean Held-Out (`2,951` 問): `1,040 -> 1,059 (+19; +0.64 pp, 10k Cluster Bootstrap 95% CI [0.03, 1.49]; 非退化 +3, CI [0.00, 0.27])`。
  - All-Candidate Exact 0-1 MDL (`is_exact_over_retained_candidates=True`, 最大 59,049 通り): Baseline `152,146` vs Greedy `152,682` vs Exact Optimal **`152,146` (`selected=0`)**。
- **Step 3 (2×2+1 要因 Q0–Q4 アブレーション、12 スキーマ・115 演算・15 runs)**:
  - `docs/snapshots/v4_4_2026-12-14/q0_q4_factorial_v44_report.md` / `q0_q4_factorial_v44_summary.json`
  - 全 `15/15` runs 独立 Lean 4 CLI `PASS`。
  - **`Q1` 理論期待値 100% 一致**: `115/115` `two_sided_quotient_algebra`, `115/115` `proved_constant_phi`, `0/115` `certified_non_degenerate`, `+0` Clean Gain。
  - **要因分離結果**: `Q2_factor` (5 seeds: `+2.0 ± 0.0`, 非退化 `+0.0`)・`Q3_factor` (`+2`, 非退化 `+0`) でも `Q4` (`+19`, 非退化 `+3` / 右射影 `+16`, 最速 `319.0s`) の Clean Gain は再現されず、全4比較で Cluster Bootstrap 95% CI 下限が $> 0$。一方、商発見数では `Q3_factor` (`61` 非退化商・`68` 昇格) が `Q4` (`35`・`40`) を大きく上回る ($p < 0.0001$)。
- **Step 4 (論文・README 改訂)**:
  - `docs/PAPER_DRAFT.md` および `README.md` を v4.4 へ改訂（監査 §12 の 9 表現修正、同型ケーススタディ自動性境界の明記、6〜7 償却閾値の一般化撤回をすべて反映）。
