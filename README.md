# Project MathGenesis

数学体系の自律的再構築実験（Lean 4.24.0 + Python）。

- 現行計画・参考研究・知識の境界: [docs/PLAN_STRICT_DISCOVERY.md](docs/PLAN_STRICT_DISCOVERY.md)
- 研究課題・比較条件・評価方法: [docs/RESEARCH_PROTOCOL.md](docs/RESEARCH_PROTOCOL.md)
- 旧設計: [docs/DESIGN_v0.1.md](docs/DESIGN_v0.1.md)

現行の入口は `experiments/run_strict.py` です。数学分野固有の演算・定理テンプレートを使わず、有限型、関数表、項の文法から探索し、Lean で証明を検査します。
「完全に無前提」ではありません。F1 は等号などの論理基盤を与える実験、F0 は初期定数ゼロの対照実験です。
従来の `run_v02_*` 等は専用テンプレートを含む歴史的な比較用実装であり、事前知識なしの証拠には使いません。

## Quick Start (Windows Native)

```powershell
# Python 環境同期
uv sync

# Lean バックエンドのビルド
cd lean_backend
lake build
cd ..

# 全テスト
uv run pytest

# 論理基盤のみを供給する有限探索（結果は新しい runs/strict_* に保存）
uv run python experiments/run_strict.py --foundation F1 --seed 0

# 初期定数ゼロの対照実験（等号は供給しないので等式探索は実行しない）
uv run python experiments/run_strict.py --foundation F0 --seed 0
```

各実行は `manifest.json`（初期定数・探索上限・コードハッシュ）、`report.json`、知識DB、`exported.lean`、独立検証ログを保存します。既存の実験フォルダーは上書きしません。
