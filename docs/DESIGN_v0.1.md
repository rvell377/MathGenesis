# Project MathGenesis — 詳細設計仕様書 (v0.1)

本ドキュメントは、**Project MathGenesis（数学体系の自律的再構築実験）** の実装に向けた詳細設計仕様を定義する。
対象環境は **Windows ネイティブ（Lean 4.24.0 + `uv` 管理 Python 3.12+ / Ryzen 9 7940HS・RAM 32GB）** を初期基準とし、後続フェーズでの Rust 高速化・WSL2 / GPU 拡張を妨げない疎結合設計とする。

---

## 1. 全体アーキテクチャと知識遮断の3重防御

### 1.1 2層分離アーキテクチャ

Lean のプロセスを1件ごとに起動すると Windows 上では 100〜300ms 程度のオーバーヘッドが発生し、探索スループットが数件/秒に制限される。これを回避しつつ厳密な検証を担保するため、以下の **2層分離・常駐カーネル構成** を採用する。

```mermaid
flowchart LR
    subgraph Engine["探索・制御層 (Python / uv)"]
        GEN["AST生成器 / 探索エンジン"]
        ABS["概念抽象化エンジン"]
        REW["報酬計算器"]
        DB[("SQLite 知識DB + JSONLログ")]
    end

    subgraph Kernel["信頼カーネル層 (Lean 4.24.0 常駐プロセス)"]
        RPC["JSON-RPC Bridge (stdio)"]
        CONV["AST -> Lean.Expr 変換器"]
        ENV["ターゲット Environment (prelude のみ)"]
        AUDIT["依存定数・公理監査器"]
    end

    subgraph Offline["独立監査・評価層 (実験AIから隔離)"]
        CLI["lean --stdin / 独立 .lean 再検証"]
        EVAL["evaluator/ (現代数学との対応評価)"]
    end

    GEN <-->|"制限付きAST (JSON)"| RPC
    RPC --> CONV --> ENV --> AUDIT
    Engine <--> DB
    DB -.->|"エクスポートのみ (片方向)"| CLI
    DB -.->|"読み取り専用 (片方向)"| EVAL
```

- **常駐ワーカーの利点**: Lean 4 の `Environment` は永続（不変）データ構造であるため、ベース環境から候補宣言を分岐・検証して破棄する操作がメモリ上でミリ秒未満〜数ミリ秒で完了する。これにより **1ワーカーあたり 100〜1,000+ 件/秒**、8コア並列での高スループット検証を狙える。
- **オフライン独立再検証**: 受理された知識ベースは常に `prelude` 付きの純粋な `.lean` ファイルとしてエクスポートでき、標準の `lean` コマンド単体で独立に再検証可能とする。

### 1.2 数学知識遮断の3重防御（Defense in Depth）

| 防御層 | 仕組み | 防ぐリスク |
|---|---|---|
| **第1層：環境隔離** | ターゲット `Environment` は `prelude` ビルド済みの Foundation `.olean` のみ読み込み、`Init` / `Std` / `Mathlib` を一切含めない | 既存の自然数・論理・タクティク・定理の意図しない参照 |
| **第2層：構文制限** | AI との入出力は **制限付きコアAST（JSON）** のみ。`axiom` / `sorry` / `import` / `partial` / `unsafe` / タクティク / マクロは AST スキーマ上に存在しない | 任意コード注入、公理の勝手な追加、未証明項の混入 |
| **第3層：カーネル後段監査** | 受理された全宣言に対し `Lean.CollectAxioms` と定数依存グラフ走査を実行し、許可リスト外の公理・定数への依存を検出したら即座に拒否 | 隠れた公理依存、カーネル拡張の抜け道 |

> [!IMPORTANT]
> `evaluator/` 配下の現代数学データベースおよび評価結果は、実験AI・報酬計算・探索エンジンのいずれにも一切フィードバックしない（物理的に別プロセス・別モジュールとして隔離する）。

---

## 2. Foundation 仕様（初期環境の厳密定義）

すべての Foundation はファイル先頭に `prelude` を宣言し、Lean 4.24.0 の標準 `Init` を完全に遮断した状態で構築する。名前衝突と既存知識の混入を防ぐため、独自名前空間 `MG.*` 配下に隔離する。

### 2.1 初期環境の3段階

| 環境ID | 許可される要素 | 含まれる定義 | 公理数 |
|---|---|---|---|
| **Foundation-0** (`F0`) | 純粋な依存型理論（CIC）の基本規則のみ：`Sort u`（`Prop` = `Sort 0`, `Type u` = `Sort (u+1)`）、`∀`/`→`（Pi型）、`λ`（関数抽象）、適用（App）、`let`、帰納型宣言（`inductive`）およびカーネルが自動生成するリカーサ（`*.rec`） | なし（空の `Environment`） | 0 |
| **Foundation-1** (`F1`) | `F0` + 最小限の論理結合子と等号（すべて `prelude` 上で帰納型として自作） | `MG.F1.Eq`, `MG.F1.True`, `MG.F1.False`, `MG.F1.And`, `MG.F1.Or`, `MG.F1.Not`, `MG.F1.Exists` | 0（構成的） |
| **Foundation-2** (`F2`) | `F1` + 自然数型とその基本リカーサのみ | `MG.F2.Nat`（コンストラクタ `zero`, `succ` と `MG.F2.Nat.rec` のみ。**加法・乗法・順序は含めない**） | 0（構成的） |

> [!NOTE]
> `Foundation-2` に加法・乗法を含めないのは、「`Nat.rec` から加法・乗法を自力で定義し、結合律・交換律を発見し、さらに抽象的な半群・モノイドへ引き上げる」プロセス自体を実験対象にするためである。

### 2.2 古典的拡張オプション（比較実験用）

構成的数学と古典的数学の発展経路を比較するため、実験設定フラグ `classical_axioms` により以下の公理を個別に有効化可能とする（デフォルトはすべて無効）：

- `MG.Axiom.propext` : 命題の外延性 `∀ {a b : Prop}, (a → b) → (b → a) → MG.F1.Eq a b`
- `MG.Axiom.funext` : 関数の外延性
- `MG.Axiom.em` : 排中律 `∀ (p : Prop), MG.F1.Or p (MG.F1.Not p)`
- `MG.Axiom.choice` : 選択公理（`Nonempty α → α` 相当）

すべての受理済み定理には **依存公理集合（`used_axioms`）** を自動記録し、実験後に構成的証明と古典的証明を厳密に区別できるようにする。

---

## 3. 限定API と 構文木（AST）スキーマ仕様

### 3.1 Core Term AST 仕様（de Bruijn インデックス採用）

式の表現には **de Bruijn インデックス** を採用する。

- **採用理由**:
  1. 変数名に依存しない正規表現（α同値な式が完全に同一のJSON・ハッシュになる）
  2. 重複排除・定理検索・共通部分式抽出（Phase 3）が高速かつ正確になる
  3. Phase 4 の小型 Transformer 向けトークン列への変換が単純になる

```json
// Term AST の全ノード種別（これ以外は不正として拒否）
{ "tag": "sort",   "level": 0 }                              // Prop = 0, Type 0 = 1, ... またはレベル変数 ["param", "u"]
{ "tag": "bvar",   "idx": 0 }                                // de Bruijn index (0 = 最も内側の束縛変数)
{ "tag": "const",  "name": "MG.F1.Eq", "levels": [1] }       // 許可済み・発見済み定数への参照
{ "tag": "app",    "fn": "<Term>", "arg": "<Term>" }         // 関数適用
{ "tag": "lam",    "binderType": "<Term>", "body": "<Term>" }// λ抽象（変数名は表示用メタデータのみ）
{ "tag": "forall", "binderType": "<Term>", "body": "<Term>" }// ∀ / 依存関数型 (→ は body で bvar 0 未使用の特殊形)
{ "tag": "let",    "type": "<Term>", "val": "<Term>", "body": "<Term>" } // 局所束縛
```

- **帰納型（`inductive`）宣言スキーマ**:
  ```json
  {
    "op": "inductive",
    "name": "MG.D.0001",
    "levelParams": ["u"],
    "numParams": 1,
    "type": "<Term>",
    "ctors": [
      { "name": "MG.D.0001.mk", "type": "<Term>" }
    ]
  }
  ```
  - 構造体（`structure` 相当、例：半群 `(A, op, assoc)`）も **1コンストラクタの帰納型** として統一的に表現する。これにより抽象概念の導入と通常のデータ型定義を同一カーネル機構で扱える。
- **定義（`define`）および定理（`prove`）宣言スキーマ**:
  ```json
  {
    "op": "define", // または "prove"（type が Prop であることを要求）
    "name": "MG.T.0042",
    "levelParams": ["u"],
    "type": "<Term>",
    "value": "<Term>"
  }
  ```

### 3.2 8つの限定操作 API

| API | 入力 | カーネル動作・検証 | 出力 |
|---|---|---|---|
| `define` | 名前, レベル変数, 型AST, 本体AST | カーネル型検査・停止性検査・依存監査 | 受理ID / エラー詳細 / 依存グラフ |
| `inductive` | 名前, パラメータ数, 型AST, コンストラクタ群 | 正出現性（positivity）検査・宇宙検査 | 受理ID + 自動生成リカーサ名 |
| `conjecture` | 命題型AST（`Prop` 型であること） | `type : Prop` の型検査のみ（証明なし） | 命題ID（未証明キューへ登録） |
| `prove` | 対象命題ID（または型AST）, 証明項AST | カーネル型検査・`sorry`/公理監査 | 受理ID / 報酬スコア / 依存グラフ |
| `check` | 任意の宣言または式AST（非永続） | `Environment` を変更せずに型検査・型推論 | `ok` + 推論型 / エラー |
| `search` | 型パターン / 構造ハッシュ / 依存キーワード | 自力で発見した知識DBのみを検索 | 一致する定義・定理のリスト |
| `generalize` | 複数の定義・定理IDリスト | 反単一化による共通構造抽出（Phase 3） | 抽象構造候補 + インスタンス証明候補 |
| `evaluate` | 定義・定理ID（または候補宣言） | 報酬関数 $R$ の各項を計算 | `{N, C, U, G, F, K, R_total}` |

### 3.3 Python ↔ Lean カーネルブリッジ（JSON-RPC over stdio）

- Lean 側実行ファイル `mathgenesis-kernel.exe`（`lake build` でビルド）を Python 側がサブプロセス（並列数 $W$、初期値 $W=4$〜$8$）として常駐起動する。
- 1行1JSON（NDJSON）で同期リクエスト／レスポンスをやり取りする：
  - `init`: Foundation 指定 + 既存知識ベースのリプレイ読み込み
  - `check_batch`: 複数の候補宣言を一括で並列／連続検証（IPC往復コストを削減）
  - `commit`: 受理決定した宣言をワーカーのベース `Environment` に確定反映
  - `snapshot` / `restore`: 発展性 $F$ の分岐ロールアウト用に、メモリ上の `Environment` ハンドルを切り替え
  - `export_lean`: 現在の知識ベースを独立検証可能な `prelude` 付き `.lean` ファイルへ書き出し

---

## 4. 知識データベース（SQLite）と再現性設計

実験AIの記憶はローカル SQLite（`runs/<run_id>/knowledge.db`）に保存し、全操作履歴を追記型 JSONL（`runs/<run_id>/events.jsonl`）に記録する。

### 4.1 主要テーブル

- **`runs`**: `run_id`, `created_at`, `foundation_id`, `classical_axioms_json`, `seed`, `reward_weights_json`, `git_commit`, `lean_version`
- **`declarations`**: `decl_id`, `kind` (`inductive` / `def` / `theorem`), `name`, `level_params_json`, `type_ast_json`, `value_ast_json`, `ast_hash`（SHA-256）, `ast_size`（ノード数）, `used_axioms_json`, `step_discovered`, `origin` (`foundation` / `search` / `abstraction` / `llm_pilot`)
- **`dependencies`**: `(src_decl_id, dst_decl_id, relation)` — `type_uses`, `proof_uses`, `instance_of`, `generalizes`
- **`conjectures`**: `conj_id`, `type_ast_json`, `ast_hash`, `status` (`open` / `proved` / `refuted` / `pruned`), `priority_score`, `proved_by_decl_id`
- **`reward_logs`**: `decl_id`, `step`, `N`, `C`, `U`, `G`, `F`, `K`, `R_total`, `metadata_json`

### 4.2 完全再現性の保証

- 乱数生成器は `seed` から明示的に分岐させ、並列ワーカーでも「候補生成順 → 検証結果の決定論的ソート → コミット」とすることで、同じ `seed`・同じ設定から同一の知識ベースが再構築されるようにする。

---

## 5. 非学習型探索（Phase 2）と概念発見機構（Phase 3）

### 5.1 Phase 2：非学習型探索アルゴリズム

初期段階ではニューラルネットワークを用いず、以下の3コンポーネントのループで探索する。

1. **項・定義生成（Bottom-up + Type-directed Synthesis）**:
   - 利用可能な型・関数・リカーサから、サイズ制限 $s \le S_{\max}$ の型付き項をボトムアップに列挙する。
   - **構造的・観測的等価性による枝刈り**: 同一の型を持ち、小さなテスト入力（帰納型のサイズ2〜3の閉項）で完全に同じ正規形に簡約される関数定義は重複候補として枝刈りする。
2. **命題生成（Conjecture Generation）**:
   - 発見済み関数 $f, g$ に対し、型適合する等式（`Eq (f ...) (g ...)`）や含意（`P → Q`）のテンプレートを生成する。
   - **高速反例フィルタ**: 変数に小さな閉項を代入してカーネルで正規形比較（WHNF / `isDefEq`）し、1つでも反例が出た命題は証明探索に回さず即座に棄却する。
3. **証明探索（Proof Search）**:
   - ゴール型に対するトップダウン型駆動探索（幅優先 / ビームサーチ / MCTS）。
   - 操作集合：`intro`（`lam` 導入）、`apply`（既知定理・仮定の適用）、`refl`（定義的等価性 `MG.F1.Eq.refl`）、`elim`（帰納型リカーサ `*.rec` の適用による場合分け・帰納法）、`rewrite`（等式リカーサによる置換）。
   - 生成された証明は常に純粋な Core Term AST としてカーネルへ渡される。

### 5.2 Phase 3：概念発見・抽象化機構（最重要コア）

人間の数学知識（半群・群などの定義）を一切ハードコードせず、**構文と依存関係の構造的パターン**のみから抽象概念を抽出する4つのオペレータを実装する。

#### オペレータ1：高階反単一化による構造抽出（Structure Abstraction）
複数の証明済み定理 $T_1, T_2, \dots, T_k$（または定義群）の間で **反単一化（Anti-unification / Least General Generalization）** を実行する。

- **具体例（半群相当の自律発見）**:
  - 発見済み定理1: `∀ x y z : Nat, add (add x y) z = add x (add y z)`
  - 発見済み定理2: `∀ x y z : Nat, mul (mul x y) z = mul x (mul y z)`
  - 反単一化結果の共通テンプレート:
    - 抽象パラメータ: 型 $X : \text{Type } u$、二項演算 $\mathrm{op} : X \to X \to X$
    - 共通公理（性質）: $\mathrm{law} : \forall x\ y\ z : X,\ \mathrm{op}\ (\mathrm{op}\ x\ y)\ z = \mathrm{op}\ x\ (\mathrm{op}\ y\ z)$
  - **自動生成される抽象概念（1コンストラクタの `inductive`）**:
    ```lean
    inductive MG.Abs.0001 : Type (u + 1) where
      | mk (carrier : Type u) (op : carrier → carrier → carrier)
           (law : ∀ x y z, MG.F1.Eq (op (op x y) z) (op x (op y z))) : MG.Abs.0001
    ```
  - **自動インスタンス化**: `(Nat, add, add_assoc)` と `(Nat, mul, mul_assoc)` を `MG.Abs.0001.mk` のインスタンスとして自動登録し、以降はこの抽象構造 `MG.Abs.0001` に対する一般的な定理（例：4項の結合律、反復適用の性質など）を探索対象に加える。

#### オペレータ2：共通部分式抽出（Library Refactoring / DreamCoder型圧縮）
- 複数の定義・証明ASTに繰り返し現れる部分木 $e$ を頻出部分木マイニングで抽出し、自由変数を `lam` で束縛した補助定義・補題として切り出す。
- 元の複数箇所を新定義の呼び出しに置換した際に、知識ベース全体の記述長（MDL）が厳密に減少する場合のみ受理する。

#### オペレータ3：仮定削減・型一般化（Premise Minimization & Generalization）
- 証明項ASTを走査し、命題の前提仮定のうち証明本体で一度も参照されていない `bvar` を自動削除してより強い定理へ一般化する。
- 証明本体で具体的な型（例：`Nat`）のコンストラクタやリカーサを一切使っていない場合、その型を全称量化された型変数 $\alpha : \text{Type } u$ に昇格させる（多相化）。

#### オペレータ4：定義合成（Composition）
- 既存の2つの抽象構造が同じ台型 `carrier` 上に同時にインスタンスを持つ場合（例：結合律構造 + 単位元構造）、それらを統合した複合構造（モノイド相当）を候補として生成する。

---

## 6. 報酬関数 $R$ の具体的計算仕様

各受理済み宣言（定義・帰納型・定理）$d$ に対し、以下の線形結合で価値 $R(d)$ を算出する。

$$R(d) = w_1 \tilde{N}(d) + w_2 \tilde{C}(d) + w_3 \tilde{U}(d) + w_4 \tilde{G}(d) + w_5 \tilde{F}(d) - w_6 \tilde{K}(d)$$

### 6.1 各指標の実装可能な厳密定義

| 指標 | 定義（生スコア） | 設計意図 |
|---|---|---|
| **$N(d)$ 新規性** | $N(d) = \min_{d' \in \mathcal{K}} \text{TreeDist}(\text{type}(d), \text{type}(d')) \times \mathbb{I}[\text{not\_1step\_derivable}(d)]$ | 既存の型・命題と構文的に離れており、既存定理の自明な1ステップ適用でないものほど高い |
| **$C(d)$ 圧縮率** | $C(d) = \frac{L(\mathcal{K}) - \left(L(\mathcal{K}_{\text{rewritten with } d}) + L(d)\right)}{L(\mathcal{K})}$（$L$ は知識ベース全体のASTノード数） | ライブラリ全体（証明・定義の総記述量）を短くできる抽象概念・補題ほど高い（MDL基準） |
| **$U(d)$ 再利用性** | $U(d) = \log(1 + \text{in\_deg}_{\text{non-trivial}}(d)) + \alpha \cdot \text{PageRank}_{\mathcal{K}}(d)$ | 他の多くの非自明な定義・証明から引用される基盤的概念ほど高い（探索進行に伴い動的更新） |
| **$G(d)$ 抽象性** | $G(d) = \frac{\text{num\_type\_params}(d) + \text{num\_instances}(d)}{1 + \text{num\_concrete\_ctors\_used}(d)}$ | 具体型に依存せず、多相的で多くの具体構造を包含する概念ほど高い |
| **$F(d)$ 発展性** | **2段階評価**：<br>① **高速近似（全候補）**: $d$ 導入により新たに生成可能な型適合スキーマ数 $\Delta |\mathcal{S}_{\text{frontier}}|$<br>② **分岐ロールアウト（上位上位 $k$ 件のみ）**: $d$ を導入した世界と導入しない世界で各 $T$ ステップ探索し、獲得した新規有用定理の累積スコア差 $\Delta V_T(d)$ | 計算爆発を抑えつつ、「今すぐは圧縮しなくても将来的に理論を広げる概念」を評価する |
| **$K(d)$ 計算コスト** | $K(d) = \beta_1 \log(1 + t_{\text{check\_ms}}) + \beta_2 \log(1 + \text{search\_nodes}) + \beta_3 \text{ast\_size}(d)$ | 過度に肥大・低速な式や証明を抑制する |

### 6.2 正規化と実験群の重みプリセット

- **正規化（$\tilde{X} \in [0, 1]$）**: 指標ごとにスケールが異なるため、直近 $M$ 件（初期値 $M=500$）のローリング平均・標準偏差を用いた Z-score にシグモイド $\sigma(z)$ を適用して $[0, 1]$ へ正規化する（初期コールドスタート時は固定スケール定数を使用）。
- **重みプリセット（YAML設定で切り替え）**:
  - `E00`（無作為探索）: 重みなし（一様選択）
  - `E01`（証明数重視）: 全受理定理に定数報酬
  - `E02`（抽象化重視）: $w_4 = 0.60$、他を均等配分
  - `E03`（圧縮重視）: $w_2 = 0.60$、他を均等配分
  - `E04`（発展性重視）: $w_5 = 0.60$、他を均等配分
  - `E05`（統一重視）: $w_2 = 0.35, w_4 = 0.35, w_3 = 0.30$
  - `E06`（標準バランス・ユーザー提案初期値）: $w_1=0.105,\ w_2=0.211,\ w_3=0.158,\ w_4=0.263,\ w_5=0.263$（+$w_6$ ペナルティ別途調整）
  - `E07`（E06 + 小型Transformer自己学習）: Phase 4 で導入

---

## 7. v0.1 実装ロードマップと最初の成功基準

### 7.1 リポジトリ初期構成（Windows ネイティブ版）

```text
MathGenesis/
├── docs/
│   └── DESIGN_v0.1.md          # 本設計書
├── lean_backend/               # Lake プロジェクト (Lean 4.24.0)
│   ├── lakefile.toml
│   ├── lean-toolchain          # leanprover/lean4:v4.24.0
│   ├── Foundations/
│   │   ├── F0.lean             # prelude のみ
│   │   ├── F1.lean             # prelude + 基本論理・等号
│   │   └── F2.lean             # prelude + 自然数型
│   └── MathGenesisKernel/
│       ├── Ast.lean            # JSON <-> Core Term AST
│       ├── Validator.lean      # Environment 分岐検証・型検査
│       ├── Audit.lean          # 公理・定数依存グラフ監査
│       └── Main.lean           # stdio JSON-RPC 常駐ワーカー
├── engine/                     # uv 管理 Python パッケージ
│   ├── ast_types.py            # AST データ構造・ハッシュ・正規化
│   ├── kernel_client.py        # Lean 常駐ワーカー管理（並列プール）
│   ├── knowledge_db.py         # SQLite + JSONL 永続化
│   ├── search.py               # Phase 2: 非学習型探索・反例フィルタ
│   ├── abstraction.py          # Phase 3: 反単一化・構造抽出・圧縮
│   └── reward.py               # 報酬関数 R の計算・正規化
├── experiments/
│   ├── configs/                # E00〜E06 の YAML 設定
│   └── run.py                  # CLI エントリポイント
├── evaluator/                  # 隔離された評価モジュール（AIから非参照）
├── tests/                      # Phase 1〜3 の自動テストスイート
└── pyproject.toml              # uv プロジェクト定義
```

### 7.2 v0.1 合格テスト（Phase 1 完了基準）

1. **初期知識遮断テスト**: `F0` 上で `Nat` や `Eq` を参照する AST が拒否されること。
2. **不正項・不正証明拒否テスト**: 型不整合、未定義定数、非正出現な帰納型がカーネルに拒否されること。
3. **公理監査テスト**: 未承認公理や `sorry` を含む宣言が第2層（AST）および第3層（Audit）の双方で拒否されること。
4. **独立再検証テスト**: カーネルが受理した宣言群を `.lean` ファイルに書き出し、`lean` コマンド単体でエラー 0 で通ること。
5. **スループット計測テスト**: 常駐ワーカー経由で単一ワーカー 50件/秒以上の検証速度を確認すること。
6. **再現性テスト**: 同一シード・同一設定で2回実行し、SQLite の `ast_hash` 列が完全一致すること。

### 7.3 v0.1 の最終成功シナリオ（Phase 2〜3 マイルストーン）

- `Foundation-2`（自然数型とリカーサのみ）から開始し、非学習型探索が加法・乗法相当の二項演算とそれぞれの結合律を発見する。
- 概念発見機構（反単一化）が、人間の「半群」知識なしに **共通の抽象構造 `MG.Abs.*` を自動定義** し、2つの演算をインスタンスとして登録する。
- さらにその抽象構造 `MG.Abs.*` を用いた新しい一般定理（例：4項結合律や演算の結合的合成に関する定理）を1つ以上証明し、抽象化なしの対照群と比較して圧縮率 $C$ と探索効率の差を定量観測する。
