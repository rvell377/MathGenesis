# MathGenesis v4.5 実行計画（第三次外部監査対応・1本目論文の完全クローズ）

作成日: 2026-12-14  
対象ベースライン: MathGenesis v4.4 (`60cd62c`, 第三次外部監査 `76/100`)

## 1. 背景と位置づけ

原点プロトコル (`docs/RESEARCH_PROTOCOL.md`) の3段階（段階 A：検証可能な生成、段階 B：抽象化の効用、段階 C：継続的発展）に照らし、v4系は **「段階 A（商構造の自律発見・無公理認証）＋ 段階 B（局所抽象化の限界実証）」を1本目の独立論文として穴ゼロで完結させるフェーズ** と位置づける。  
第三次外部監査（`76/100`）で指摘された P0/P1 のうち、実データ検証で判明した事実：
- 実データ上は非退化82件・モノイド23件の Lean 反証定理 (`QuotRefute_*`) は **1件の漏れもなく 100% 一致**していたが、コード上で `ref_thm is not None` を強制するガードが抜けていた（§4.1, §4.2）。
- `v44_quotient_export.lean` から `MG.EvalClean.{B,C,Q}_*` を分解したところ、`B=1040`, `B+C=1056 (+16)`, `B+Q=1059 (+19)`, `B+C+Q=1059 (+19)` であり、**非退化商由来の `+3` 問は 3/3 (100%) が `Concept` 単独では解けず `Quotient` でのみ解けていた**（§5.2 の懸念を実データで反証）。

v4.5 ではこれらをコード・テスト・CI・公開スナップショット（1対1マニフェスト＋圧縮 `.lean.gz`）・論文表記のすべてで構造的に保証し、1本目の論文を完成させる。v5.0（再帰的抽象化・同型自動合成・$P_1 \dots P_5$ メタ理論探索・文法多様化）は v4.5 完了後の独立フェーズへ明確に分離する。

## 2. 実行ステップ

1. **Step 1（エンジン厳密化・単体テスト・CI 統合）**:
   - `engine/quotient_algebra.py`:
     - `property_statuses`, `quot_status`, `is_elevation` すべてで Lean 定理の非 `None` を必須化（失敗時は `"unknown"`、有限サンプル反例は `observational_counterexample` へ隔離）。
     - `classify_quotient_algebra_from_lean_theorems` でも定理名の非空性を二重防御。
     - 5つ目の非退化証明書 **`CertNonIdentityPhi`**（$\neg(\forall x : T, \phi(x) = x)$、冪等性と合わせて等号関係でも全関係でもない真の非自明合同を無公理 Lean 証明）を追加。
   - `tests/test_v45_audit_rigor.py` を新設し、反証失敗時のガード・`CertNonIdentityPhi`（恒等写像除外＋非退化5証明書 CLI PASS）を単体テスト化。
   - `.github/workflows/ci.yml` に `test_v43_audit_rigor.py`, `test_v44_audit_rigor.py`, `test_v45_audit_rigor.py` を統合。
2. **Step 2（36スキーマ v4.5 実行＋因果分離＋1対1証明書マニフェスト）**:
   - `experiments/run_v45_quotient_and_mdl.py`: `B` / `B+C` / `B+Q` / `B+C+Q` 分離集計、+19 問の推移的依存定理ログ、スキーマ単位ペア置換検定、`certificates_manifest.jsonl`（全主張 ↔ Lean 定理名 ↔ `used_axioms` の1対1対応）、圧縮全宣言 `v45_quotient_export.lean.gz` を `docs/snapshots/v4_5_2026-12-14/` に公開。
3. **Step 3（12スキーマ Q0–Q4 比較実験 v4.5）**:
   - `experiments/run_v45_q0_q4_factorial.py`: `Q4` 候補再走査を計測時間外に分離（`search_time_sec` / `wall_time_sec` 分離）、5条件非退化 (`CertNonIdentityPhi`) で全 15 runs 再実行・CLI `PASS`、スキーマ単位ペア置換検定＋スキーマ×シード2段階階層ブートストラップ追加、`(5s)` → `(5 seeds)` 修正。
4. **Step 4（論文・README 改訂・全テスト・プッシュ・記憶同期）**:
   - `docs/PAPER_DRAFT.md`, `README.md` を v4.5 へ改訂（82 instances 明記、`S_Aug` の構造的非負性、`MG.Lift.FactorL_OpIdem` の事後手動構築、MDL-inspired dependency-aware AST cost、Zero-Axiom の正確な定義、マニフェスト＆`.lean.gz` 参照）。
   - `uv run pytest tests/ -q` 全件 PASS、`git push origin main`、Supermemory 同期。


---

## 3. v4.5 完了サマリー（2026-12-14 実施・検証済み）

全工程が完了し、全実験で独立 Lean 4 CLI `PASS` (`used_axioms == []`, `false_accepted == 0`) を確認しました。

- **Step 1**: `engine/quotient_algebra.py` に `ref_thm is not None` 二重防御と 5つ目の非退化無公理証明書 `CertNonIdentityPhi` を実装、`tests/test_v45_audit_rigor.py` 新設、`.github/workflows/ci.yml` に v4.3/v4.4/v4.5 テストを統合。
- **Step 2 (36 スキーマ本実験, `1,406.48s`)**: **10,005 宣言**独立 Lean 4 CLI `PASS`。5条件非退化 `82/98`（Lean モノイド `23`・非結合マグマ `54`・未分類 `5`・右射影 `16`）。4条件分離 `B=1,040` / `B+C=1,056` / `B+Q=1,059` / `B+C+Q=1,059`（非退化 `+3` は 3/3 が `Q` 単独）。スキーマ単位ペア置換検定 $p_\text{perm}=0.1296$ (all) / $0.5075$ (non-deg)。1対1マニフェスト `certificates_manifest.jsonl` (`2,301` 行, `missing_in_lean=0`) と `v45_quotient_export.lean.gz` (`328,961 B`) を `docs/snapshots/v4_5_2026-12-14/` へ公開。
- **Step 3 (12 スキーマ Q0–Q4, 全 `15/15` runs CLI `PASS`)**: `Q1=115/115` 認証、`Q4` 候補再走査時間 (`1.015s`) 計測分離 (`search 59.6s / wall 328.9s`)、スキーマ単位ペア置換検定＋2段階階層ブートストラップ 95% CI を追加。
- **Step 4**: `docs/PAPER_DRAFT.md` と `README.md` を v4.5 へ改訂。
