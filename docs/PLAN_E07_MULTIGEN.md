# Project MathGenesis — E07 多世代ニューラルガイド付き探索ループ計画書

## 1. 目的と現状からのギャップ

現在の `E07`（[E07_neural.yaml](file:///C:/Users/rechu/Downloads/mTes/MathGenesis/experiments/configs/E07_neural.yaml)）は「探索 → 抽象化 → 1回だけ自己教師あり学習」という **片道パイプライン** である。
研究計画における **実験C（ゼロからの自己学習AI）** を成立させるには、ランダム初期化された AST Transformer が **世代 $g = 0, 1, \dots, G-1$** にわたって自身の探索結果から学習し、次世代の探索効率・抽象化到達速度を自律的に高める **閉ループ（Expert Iteration / AlphaZero 型反復自己改善）** へ発展させる必要がある。

---

## 2. 多世代閉ループのアーキテクチャ

```mermaid
flowchart TD
    INIT["Gen 0: ランダム初期化 Transformer (外部データ0 / 事前学習重み0)"]
    INIT --> GEN_LOOP

    subgraph GEN_LOOP["世代ループ g = 0, 1, ..., G-1 (固定計算予算 B_g)"]
        S1["1. 候補生成: 定義・命題・反単一化ペアを列挙"]
        S2["2. ニューラルガイド選択: Value Head (予測R) + LM Head + UCBボーナスで上位 B_g 件を選抜"]
        S3["3. Lean 4.24 カーネル検証 + 抽象化 + 報酬 R(d) 算出"]
        S4["4. 自己学習更新: RWR (報酬重み付きLM学習) + 正例/負例 Value 学習"]
        S1 --> S2 --> S3 --> S4 --> S1
    end

    S3 -.->|"読み取り専用エクスポート (片方向)"| EVAL["隔離評価層 evaluator/ (人間数学再現率・世代曲線)"]
```

### 各世代 $g$ の 4 ステージ詳細

1. **増分候補生成（Incremental Frontier Expansion）**
   - 既存の `KnowledgeDB` に蓄積された定義・定理・抽象構造を土台に、次世代の新規定義候補・新規命題候補・抽象化／構造合成候補を生成する。
   - 反例フィルタ（`is_def_eq` / 真理値表）で棄却された命題は **負例（Negative Examples）** としてリプレイバッファへ記録する。

2. **ニューラルガイドによる探索資源配分（Neural-Guided Prioritization）**
   - すべての候補を網羅するのではなく、各世代に **厳密な計算予算**（例：証明試行上限 $B_{\text{prove}} = 15$ 件／世代）を課す。
   - モデルによる候補スコア：
     $$\text{Score}(c) = (1 - \varepsilon)\left(\alpha\,\hat{R}_{\theta}(c) + (1-\alpha)\,\text{norm}(\log p_{\theta}(c))\right) + \beta_{\text{ucb}}\,\text{Novelty}(c)$$
     - $\hat{R}_{\theta}(c)$：`Value Head` が予測する期待価値（証明成功確率 × 報酬 $R$）
     - $\log p_{\theta}(c)$：`LM Head` による形式ASTの対数尤度
     - $\text{Novelty}(c)$：探索の局所収束（モード崩壊）を防ぐ UCB / 新規性ボーナス
     - $\varepsilon$-greedy（例：$\varepsilon = 0.15 \to 0.05$ へ減衰）により未知領域の探索も維持
   - **証明探索のガイド（第2段階）**: 帰納法変数（どの引数で `Nat.rec` を適用するか）や書換補題の適用優先度にもモデルスコアを導入し、平均探索ノード数 $K$ を削減する。

3. **報酬重み付き自己学習（RWR + 正負 Value 学習）**
   - **LM Head（生成分布の更新）**: 成功した定義・証明・抽象構造のみを教師データとし、報酬 $R(d)$ に応じた重み $w(d) = \exp(\tau \cdot R(d))$ で重み付きクロスエントロピー損失を最小化（**Reward-Weighted Regression**）。これにより高抽象・高圧縮な構造の表現を優先的に学習する。
   - **Value Head（価値関数の更新）**:
     - 正例（受理宣言）：ターゲット $y = R(d) > 0$
     - 負例（反例棄却命題・証明タイムアウト命題）：ターゲット $y = 0$（または小さな負値）
     - MSE 損失で更新し、「偽命題や低価値・証明不能命題を事前に見抜く力」を獲得させる。
   - **動的語彙の安定運用**: 現在の [ASTTokenizer](file:///C:/Users/rechu/Downloads/mTes/MathGenesis/models/tokenizer.py) はあらかじめ `max_vocab_size=1024` の固定 Embedding テーブルを確保しているため、新世代で `MG.D.*` / `MG.Abs.*` / `MG.Comp.*` が増えても既存トークンの重みを破壊せずそのまま継続学習（warm-start）できる。

4. **世代ごとのチェックポイントと知識遮断の維持**
   - 各世代末に `runs/<exp>/gen_g/` へ `checkpoint/model.pt`, `metrics.json`, `exported_theory.lean` を保存。
   - `evaluator/` は全世代完了後にオフラインで読み取り専用実行し、学習ループへは一切情報を戻さない。

---

## 3. 科学的な検証設計（3群アブレーション比較）

「モデルが本当に自己学習によって探索を改善したか」を厳密に判定するため、**同一の計算予算（総証明試行回数 $B_{\text{total}}$）**・**複数シード（例：`seed = 1, 2, 3, 4, 5`）** で以下の 3 群を比較する。

| 実験群 | 内容 | 役割 |
|---|---|---|
| **`E06_budget`** | 非学習型探索（固定ヒューリスティック順） | 非学習ベースライン（実験B） |
| **`E07_frozen`** | ランダム初期化 Transformer で順位付けするが **学習を更新しない** | 「モデル構造・ランダム性の偶然効果」を除外するアブレーション対照群 |
| **`E07_multigen`** | 毎世代 RWR + Value 学習で重みを更新しながら探索をガイド | 本実験群（実験C） |

### 主要評価指標（世代 $g$ ごとの推移曲線）
1. **証明ヒット率（Proof Hit Rate）**: 世代あたりの「証明成功数 / 証明試行数」
2. **累積報酬 $R_{\text{total}}(g)$**: 同一予算での獲得価値の推移
3. **高次概念への到達コスト**: 半群（`MG.Abs.*`）・モノイド（`MG.Comp.*`）・分配律・乗法結合律に到達するまでの総証明試行数
4. **オフライン再現率（`evaluator/`）**: 隔離された人間数学概念再現率の世代推移
5. **計算コスト $K$**: 1定理あたりの平均カーネル検証回数・探索ノード数

---

## 4. ローカル CPU での計算量見積もり

実測値（Ryzen 9 7940HS・RAM 32GB・`torch==2.6.0+cpu`・Lean カーネル 4,000件/秒）に基づく試算：

| モデル規模 | パラメータ数 | 1世代学習 (5 epoch) | 6世代 × 1シード合計 | 用途 |
|---|---:|---:|---:|---|
| **Lite（検証用）** `2L / 128d / 4H` | ~44万 | 約 5〜8 秒 | 約 1 分 | アルゴリズム検証・CI テスト・5シード比較 |
| **Standard（本番）** `6L / 256d / 8H` | ~516万 | 約 30〜60 秒 | 約 5〜7 分 | 本格的な `E07` vs `E06` 論文相当比較 |

ローカル CPU のみで追加費用 0 円のまま、複数シードの比較実験まで十分実行可能な規模である。

---

## 5. 実装ステップ（3段階）

1. **Step A（増分探索フックの追加）**:
   - `engine/search.py` に、世代バジェット制限（`max_proof_attempts`）と外部候補スコアラ `conjecture_scorer(ast) -> float` を受け取る増分実行メソッドを追加。
   - 反例棄却・証明失敗した命題ASTを負例リストとして返却できるようにする。
2. **Step B（RWR + 正負 Value 継続学習の実装）**:
   - `models/train.py` にリプレイバッファ、報酬重み付き LM 損失、正例/負例 Value 損失、既存モデルからの継続学習（`continue_training`）を追加。
3. **Step C（多世代ランナー＆3群比較ベンチマーク）**:
   - `experiments/run_multigen.py` と `experiments/configs/E07_multigen.yaml` を作成し、`E06_budget` / `E07_frozen` / `E07_multigen` の世代推移表・Markdown レポートを自動出力。
   - 自動テスト `tests/test_e07_multigen.py` を追加して再現性・CLI 再検証・学習損失低下・隔離性を検証。
