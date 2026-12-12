# MathGenesis 実験統合レポート：Stage 1〜4（2026-12-12）

本レポートは、[RESEARCH_PROTOCOL.md](RESEARCH_PROTOCOL.md)、[PLAN_STRICT_DISCOVERY.md](PLAN_STRICT_DISCOVERY.md)、および [PLAN_GROUNDED_OPEN_ENDEDNESS.md](PLAN_GROUNDED_OPEN_ENDEDNESS.md) に基づき実施した **Stage 1（H1 比較）〜 Stage 4（Utility × Novelty 監査）** の実測結果をまとめたものである。

**共通の厳格条件**：
- 論理基盤は `Foundation-1`（`prelude` のみ、`Nat`/群/順序/既存数学ライブラリゼロ、公理依存ゼロ）
- すべての比較実験で**偽課題受理 0件**・**公理依存 0**・**独立 `lean` CLI 再検証 100% PASS**
- 開発用 seed（`0, 1, 2`）は評価用世界群と厳格に分離し、新規評価 seed は事前固定

---

## Stage 1：H1 保留課題比較（`B0` vs `B1` vs `B2`）と計算崖の相図

- 実装：[evaluator/holdout_bank.py](../evaluator/holdout_bank.py)（全置換 $S_n$ による同型重複排除、3種の保留分割、ラベル隔離）、[engine/concrete_rewriter.py](../engine/concrete_rewriter.py)、[experiments/run_h1_benchmark.py](../experiments/run_h1_benchmark.py)
- 事前固定した新規10世界（`seeds: 100..109`）での比較結果：

### 1.1 主実験（`max_exhaustive_cases = 16`：`n=3` の 2変数=$9$・`n=4` の 2変数=$16$ は公理証明可能、3変数=$27, 64$ は計算崖）
成果物：`runs/h1_exploratory_10worlds_v1/h1_report.md`

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0`（具体全ケースのみ） | 83.1% | 82.3% | 72.8% | 94.9% | 0 | 0.592 | 1.642 | 2.234 | 18292 | PASS |
| `B1`（具体補題再利用） | 91.4% | **94.9%** | 72.8% | 94.9% | 0 | 2.713 | 3.142 | 5.854 | 33012 | PASS |
| `B2`（抽象理論＋転送＋公理書換） | **92.0%** | **94.9%** | **76.7% (+3.9pt)** | 94.9% | 0 | 5.827 | 5.912 | 11.739 | 49351 | PASS |

### 1.2 感度分析（`max_exhaustive_cases = 8`：公理自体が計算崖に阻まれる厳しい予算）
成果物：`runs/h1_sensitivity_cliff8_10worlds_v1/h1_report.md`

| Condition | All True Solve% | Unseen Props% | Unseen Ops% | Out-of-Size (n=4)% | False Accepted | Mean Form(s) | Mean Util(s) | Mean Total(s) | Mean Lib AST | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `B0` | 49.7% | 57.4% | 29.8% | 39.4% | 0 | 0.404 | 0.745 | 1.149 | 9572 | PASS |
| `B1` | **72.0%** | **91.3% (+33.9pt)** | 29.8% | 39.4% | 0 | 2.479 | 2.342 | 4.821 | 27655 | PASS |
| `B2` | **72.0%** | **91.3%** | 29.8% | 39.4% | 0 | 5.280 | 3.785 | 9.065 | 40483 | PASS |

### Stage 1 の科学的結論（正の結果と負の知見）
1. **具体補題再利用（B1 vs B0）**: 計算崖がある領域（`cliff=16` で +12.6pt、`cliff=8` で +33.9pt）で既知演算の未見高変数命題を大幅に突破。
2. **抽象理論の追加効果（B2 vs B1）**: `cliff=16` において、**探索期のどの演算とも非同型な未見演算（`Unseen Ops`）で `72.8% -> 76.7%`（+3.9pt、10世界で 3勝0敗7分）** の解答率向上を観測。
3. **重要な負の知見（費用面のトレードオフ）**: 小さい有限演算表の範囲では、適合しない抽象理論まで総当たりで Lean 公理検査する現実装のオーバーヘッドが大きく、**総費用・利用費用・総ライブラリ AST 符号長ともに `B2 > B1 > B0`** となり、形成費用は回収できなかった。これは「どの抽象構造が適合しそうかを予測する誘導機構」および「総当たりでは原理的に解けない無限ステップ課題（Stage 2）」の必要性を明確に示している。

---

## Stage 2：人工現実世界（離散状態遷移系）での無限ステップ到達不能性と中間概念発明

- 実装：[engine/grounded_worlds.py](../engine/grounded_worlds.py)、[experiments/run_stage2_grounded.py](../experiments/run_stage2_grounded.py)
- 外生的な状態遷移世界 $(S, T_0, \dots, T_{k-1})$ 上に帰納的到達関係 `MG.Reach.*` を定義し、**有界ステップ展開（`G0`）では原理的に証明不能な無限ステップ到達不能性 `Reach s0 s_bad -> False`** を課す。
- 探索器は中間概念（不変量述語 `MG.Inv.* : S -> Prop`）を自力定義し、`S.rec` で遷移保存則を証明した上で汎用帰納 `Reach.rec` を適用する。

### 2.1 8状態・2行動（10世界：`seeds 200..209`）
成果物：`runs/stage2_grounded_10worlds_v1/stage2_report.md`

| Condition | All True Solve% | Unreach (∞-step) Solve% | False Accepted | Mean Inv Invented | Mean Lean Calls | Mean Lean ms | Mean Lib AST (MDL) | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `G0`（有界展開のみ） | 47.0% | **0.0%** | 0 | 0.00 | 4.0 | 0.44 | 190 | PASS |
| `G1`（中間概念発明・再利用なし） | **100.0%** | **100.0%** | 0 | 6.30 | 29.2 | 5.36 | 2435 | PASS |
| `G2`（中間概念発明＋再利用） | **100.0%** | **100.0%** | 0 | **2.00 (-68.3%)** | **16.3 (-44.2%)** | **2.82 (-47.4%)** | **1395 (-42.7%)** | PASS |

### 2.2 スケーリング検証：16状態・3行動（10世界：`seeds 210..219`）
成果物：`runs/stage2_grounded_16st_10worlds_v1/stage2_report.md`

| Condition | All True Solve% | Unreach (∞-step) Solve% | False Accepted | Mean Inv Invented | Mean Lean Calls | Mean Lean ms | Mean Lib AST (MDL) | CLI Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `G0` | 60.0% | **0.0%** | 0 | 0.00 | 4.0 | 0.49 | 312 | PASS |
| `G1` | **100.0%** | **100.0%** | 0 | 4.80 | 28.0 | 7.11 | 3266 | PASS |
| `G2` | **100.0%** | **100.0%** | 0 | **0.70 (-85.4%)** | **11.6 (-58.6%)** | **2.50 (-64.8%)** | **1356 (-58.5%)** | PASS |

**Stage 2 の結論**: 外生課題に「無限ステップ到達不能性」を課すことで、**中間概念の自力発明が必須となり（`0.0% -> 100.0%`）、さらに発明した概念の再利用（`G2`）が総ライブラリ符号長（MDL）・Lean 呼出回数・検証時間すべてを大規模になるほど強く圧縮する（16状態で MDL `-58.5%`、Lean 時間 `-64.8%`）**ことを実証した。

---

## Stage 3：外生教師信号のみによる自己学習（ハック不能なニューラル誘導）

- 実装：[models/exogenous_neural.py](../models/exogenous_neural.py)、[experiments/run_stage3_exogenous_neural.py](../experiments/run_stage3_exogenous_neural.py)
- **内発的代理スコアを完全廃止**。事前学習ゼロ・ランダム初期化の小型ニューラルネットを、**「外生課題に対して Lean カーネルが証明を受理したか（0/1）」というバイナリ外生信号のみ**で訓練（局所 2-hop 以内の置換不変・サイズ不変特徴量のみを入力とし、全到達 BFS は一切実行しない）。
- 訓練後に重みを完全凍結し、**未見の8状態世界**および**訓練時に一度も見ていないサイズ外12状態世界**で、同一予算（`6試行/世界`）のランダム選択（`N0_random`）と比較。

### 3.1 大規模検証（32訓練世界 → 20未見8状態世界 + 20サイズ外12状態世界）
成果物：`runs/stage3_exogenous_neural_32x20_v1/stage3_report.md`

| Eval Split（重み凍結・完全未見） | Mode | Worlds | Attempted | Proved | Hit Rate | Paired W-L-T | CLI Verify |
|---|---|---:|---:|---:|---:|---|---|
| Unseen 8-state | `N0_random` | 20 | 120 | 27 | 22.5% | - | PASS |
| Unseen 8-state | `N1_neural` | 20 | 120 | **95** | **79.2% (+56.7pt)** | **20W - 0L - 0T** | PASS |
| Out-of-Size 12-state | `N0_random` | 20 | 120 | 30 | 25.0% | - | PASS |
| Out-of-Size 12-state | `N1_neural` | 20 | 120 | **80** | **66.7% (+41.7pt)** | **18W - 0L - 2T** | PASS |

*(参考：16訓練世界→10評価世界版 `runs/stage3_exogenous_neural_v1` でも Unseen 8-state `25.0% -> 76.7%` [10W-0L-0T]、Out-of-Size 12-state `30.0% -> 63.3%` [7W-0L-3T] であり、訓練世界数の増加に伴い両スプリットで単調向上を確認。)*

---

## Stage 4：オフライン事後監査（Utility × Structural Novelty パレート分析）

- 実装：[evaluator/novelty_pareto.py](../evaluator/novelty_pareto.py)（探索器から隔離された read-only SQLite 監査）
- Stage 1（10世界 `runs/h1_exploratory_10worlds_v1`）で自律抽出された全 33 個の `MG.Theory.*` を、既知標準等式カタログ（対合・冪等・周期・結合・交換・吸収・自己分配等）と照合した結果：
  - 既知標準法則（`unary_involution`, `unary_period4`, `commutativity`, `binary_idempotence` 等）を含む束に加え、標準カタログに含まれない非標準な高次等式束が多数生成され、保留演算へインスタンス化されていることを確認（詳細は `runs/h1_exploratory_10worlds_v1/novelty_pareto_report.md`）。
  - 今後の課題として、単なる「標準カタログ不一致」を超えて、**既知公理系からの論理的帰結・相互解釈（bi-interpretability）の有無まで自動検査する厳密な非還元性チェッカー**の整備が次のマイルストーンとなる。
