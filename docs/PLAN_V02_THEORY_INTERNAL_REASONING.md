# MathGenesis v0.2 設計書：抽象理論の内部推論（Theory-Internal Reasoning）

> 2026-12-12: 本書は旧計画です。知識遮断の定義・実装状況・参考研究は [現行の再設計](PLAN_STRICT_DISCOVERY.md) を参照してください。旧経路には数学分野固有のテンプレートが含まれます。

## 1. 背景と課題：なぜ「抽象化」の次に「理論内部推論」が必要か

現在の MathGenesis（v0.2-Step 1）は、データ型ゼロの `Foundation-1` から自律的に以下を達成している：
1. 複数の帰納型 `MG.Type.XXXX`（有限型・単項鎖・二分木・文字列など）を創発
2. 各型の上で演算 `MG.Op.XXXX` と因子関係 `MG.Rel.XXXX` を定義し、等式・$\forall\exists$ 可逆性・ホーン節（前順序律）を証明
3. 異なる型をまたぐ共通法則を anti-unification で抽出し、型横断抽象構造 `MG.XAbs.XXXX` として Lean カーネルに登録

しかし、現状はまだ **Stage 1（ボトムアップ抽象化）** に留まっている：
- 抽象構造 `MG.XAbs.XXXX`（例：半群、前順序、$\forall\exists$ 可逆構造、あるいは人間が名付けていない独自構造）を発見しても、次の世代の探索は再び「具体型 `MG.Type.*` 上の具体定理」を中心に回っている。
- 人間の数学では、群・位相空間・圏・幾何公理系などの構造がいったんまとまると、**具体例を離れてその抽象構造の内部に入り、「任意の群 $G$ において…」「任意の圏 $\mathcal{C}$ において…」「2つの構造の間の準同型 $\varphi: M_1 \to M_2$ において…」と議論を深め、得られた抽象定理をすべての具体例へ一斉に適用する**。

本設計書では、2024–2026年の最新研究（**DreamCoder / DreamProver** の Wake-Sleep ライブラリ学習、**Enumo / E-graph 飽和**による理論探索、**FERMAT** の概念駆動型発見、**LeanConjecturer / LeanNavigator** の形式推論ループ）の知見を、MathGenesis の厳格な条件（**`prelude` のみ・ゼロ事前知識・ランダム初期化小型 Transformer**）に適合させた **Stage 2：理論内部推論（Theory-Internal Reasoning）** のアーキテクチャを定義する。

---

## 2. 全体アーキテクチャ：Stage 1 と Stage 2 の双方向サイクル

```mermaid
flowchart TD
    S1["Stage 1: 具体世界での探索<br/>MG.Type.* / MG.Op.* / MG.Rel.*"]
    B["構造バンドル化 (Structure Bundling)<br/>共起する複数法則を束ねて MG.Theory.* へ昇格"]
    S2["Stage 2: 理論内部モード (Theory-Internal Mode)<br/>(A : Type, ops/rels, axioms) を第一級コンテキストとして開く"]
    E1["2A. 抽象演繹エンジン<br/>E-graph等式飽和 + ホーン節チェイニング + ∃消去"]
    E2["2B. 内部概念・部分構造の発明<br/>Center / Fix / Substructure / 派生演算"]
    E3["2C. 普遍的な射(Morphism)の自動生成<br/>任意の MG.Theory.* から Hom(M1, M2) と圏構造を機械生成"]
    TR["1ステップ一斉転送 (Universal Transfer)<br/>抽象定理を全具体インスタンスへ 1ステップ適用"]
    NN["ランダム初期化 Transformer (Wake-Sleep)<br/>1) 理論選択 2) 内部予想ランク付け 3) 理論間推論転移"]

    S1 --> B
    B -->|"成熟トリガー達成"| S2
    S2 --> E1
    S2 --> E2
    S2 --> E3
    E1 --> TR
    E2 --> TR
    E3 --> TR
    TR -->|"圧縮C・再利用U・横断倍率Xの爆発"| NN
    NN -->|"予算配分・候補スコアリング"| S1
    NN -->|"深掘り理論選択・内部予想提案"| S2
```

**重要原則**：この全体サイクルのどこにも「群」「圏」「幾何」といった人間数学の名称や専用ルールを埋め込まない。すべての操作は任意の `MG.Theory.XXXX` の型シグネチャ（Core Term AST）に対して完全にドメイン非依存に働く。

---

## 3. 4つのコアメカニズム

### 3.1 構造バンドル化（Structure Bundling）と成熟トリガー

単一の法則（例：結合律のみ）だけでは内部から導ける非自明な定理は少ない。豊かな内部理論が生まれるのは、**複数の法則が同一のキャリアと演算/関係の組上で同時に成立するとき**である（例：結合律＋右単位元＋$\forall\exists$ 右逆元 $\Rightarrow$ 群；反射律＋推移律 $\Rightarrow$ 前順序；2つの演算の分配律 $\Rightarrow$ 半環/束；未知の法則ペア $\Rightarrow$ 独自構造）。

1. **共起クラスタリング（Co-occurrence Bundling）**：
   - 各具体組 `(T, f, e, R, ...)` 上で証明済みの単一法則の集合を二部グラフで表す。
   - 異なる2つ以上の型 $T_1 \neq T_2$ で共通して成立する**極大法則束（Maximal Co-occurring Axiom Bundle）** $\{L_1, \dots, L_m\}$（$m \ge 2$）を抽出し、複合構造 `MG.Theory.XXXX`（単一コンストラクタ帰納型）として Lean カーネルに登録する。
   ```lean
   -- 例：AIが自力で束ねた複合構造（名称はMG.Theory.0001、人間には群に見える）
   inductive MG.Theory.0001 : Type 1 where
   | mk : (A : Type 0) → (f : A → A → A) → (e : A) →
          (h_assoc : ∀ x y z, Eq A (f (f x y) z) (f x (f y z))) →
          (h_rid   : ∀ x, Eq A (f x e) x) →
          (h_rinv  : ∀ x, Exists A (fun y => Eq A (f x y) e)) →
          MG.Theory.0001
   ```
2. **理論成熟トリガー（Theory Maturation Trigger）**：
   - 以下の条件を満たした `MG.Theory.XXXX`（または高インスタンス数の `MG.XAbs.XXXX`）を「内部推論対象（Active Theory）」へ昇格させる：
     - 異なる具体型にまたがるインスタンス数 $\ge 2$
     - 非退化性 $D(d)$ の平均が閾値以上（定数写像だけの自明束を排除）
     - 未探索の内部推論予算が残っている

---

### 3.2 理論内部モード（First-Class Abstract Context）と3つの普遍的推論エンジン

`MG.Theory.XXXX` が Active Theory になると、システムはそのコンストラクタ引数
`Γ_M = [A : Type 0, f₀ : ..., ..., h₁ : Law₁, ..., h_m : Law_m]`
を**抽象コンテキスト（Abstract Context）**として開き、具体型 `T.rec` を使わずに「`Γ_M` の公理だけから導ける命題」を探索する。

ここで重要になるのが、**等式代数だけでなく、順序・幾何・圏・独自構造すべてに通用する3つの普遍的推論エンジン**である：

#### (A) E-graph 等式飽和＋証明復元エンジン（Equational Saturation / Congruence Closure）
- **根拠**：Enumo や現代の等式理論探索（2024–2026）が示す通り、ランダムな書き換え探索は組み合わせ爆発するが、**E-graph（合同閉包グラフ）**上で公理 $h_1, \dots, h_m$ を飽和させると、同じ同値類（e-class）に落ちた2つの項 `(lhs, rhs)` から**非自明な抽象等式定理が自動湧出**する。
- **具体例**：
  - 群の公理束 `MG.Theory.0001` を E-graph に投入すると、
    - 単位元の一意性：`∀ e', (∀ x, f x e' = x) → e' = e`
    - 消去律：`f x z = f y z → x = y`
    - 逆元の対合性・積の逆元公式：`(f x y)⁻¹ = f y⁻¹ x⁻¹`
    などが、群論の知識ゼロで自動的に発見される。
  - 独自構造（例：自己分配律 $f(x, f(y,z)) = f(f(x,y), f(x,z))$ を持つカンドル/ラック様構造）を入れれば、その独自構造特有の恒等式が自動的に湧き出す。
- **Lean カーネル検証**：E-graph の union 操作に「どの公理をどの向き・どの位置で適用したか（proof trace）」を持たせておけば、`Eq.trans`, `Eq.symm`, `congrArg` のみからなる純粋な Core Term AST 証明項へ決定論的に変換でき、Lean カーネルで100%検証できる。

#### (B) ホーン節・存在量化チェイニング（Relational / Logical Deduction）
- 等式以外の枠組み（前順序、距離/幾何関係、到達可能性、$\forall\exists$ 可逆性、圏の射の合成）に対応するため、抽象コンテキスト内の公理 `∀ ..., P₁ → ... → P_k → Q` と `∀ x, ∃ y, P x y` を前方連鎖（Forward Chaining / Resolution）する。
- 例：
  - `R` が反射律・推移律を持つ抽象前順序なら、同値関係 `Equiv_R(x, y) := R x y ∧ R y x` の反射律・対称律・推移律を内部定理として自動証明。
  - `∀ x, ∃ y, f x y = e` と結合律・右単位元から、存在量化子 `Exists.rec` を展開して「右逆元が左逆元でもある」や「任意の $a, b$ に対し $f(a, x) = b$ が解を持つ（群の方程式可解性）」を導出。

#### (C) 内部概念・部分構造の自動発明（Internal Concept & Substructure Invention）
- 抽象理論の中で「新しい対象」を定義する操作を文法化する：
  1. **部分述語（Sub-objects / Predicates `A → Prop`）**：
     - 全称量化による特性述語：`P(x) := ∀ y, Law(x, y)`（例：中心 `Center(x) := ∀ y, f x y = f y x`、極小元 `Min(x) := ∀ y, R y x → R x y`、単位元候補 `IsId(x) := ∀ y, f x y = y`）
     - 等式による固定点述語：`Fix(x) := u x = x`、`Idem(x) := f x x = x`
  2. **派生演算・派生関係（Derived Ops / Rels）**：
     - 既存演算の合成（2乗 `sq x := f x x`、反復 `u (u x)`）、関係の対称化 `R x y ∧ R y x`・逆関係 `R y x`・合成関係 `∃ z, R x z ∧ R z y`。
  - こうして定義した内部概念に対して、再び (A)(B) を走らせることで、「中心は演算 $f$ に関して閉じている」「固定点集合は部分構造をなす」といった**2階層の理論発展**が起きる。

---

### 3.3 普遍的な「射（Morphism）」の自動生成：任意の理論の上に圏を立ち上げる

群における「群準同型」、順序における「単調写像」、幾何における「等長写像/変換」、圏における「関手」は、すべて**「ある構造 `MG.Theory.XXXX` の2つのインスタンス `M₁, M₂` の間で、構造の演算・関係を保存する写像 $\varphi: M_1.A \to M_2.A$」**という単一のメタ規則から機械的に生成できる。

任意の `MG.Theory.XXXX`（フィールド型 $(k_0, \dots, k_{p-1})$）に対し、システムは以下の `MG.Hom.XXXX` を**完全にドメイン非依存で自動生成**する：

- `c0`（定数 `e : A`）に対する保存条件：$\varphi(M_1.e) = M_2.e$
- `u1`（単項演算 `u : A → A`）に対する保存条件：$\forall x, \varphi(M_1.u\ x) = M_2.u\ (\varphi\ x)$
- `b2`（二項演算 `f : A → A → A`）に対する保存条件：$\forall x\ y, \varphi(M_1.f\ x\ y) = M_2.f\ (\varphi\ x)\ (\varphi\ y)$
- `rel2`（二項関係 `R : A → A → Prop`）に対する保存条件：$\forall x\ y, M_1.R\ x\ y \to M_2.R\ (\varphi\ x)\ (\varphi\ y)$

さらに、任意の `MG.Hom.XXXX` に対して以下を自動証明テンプレートとして試行する：
1. **恒等射** `id_Hom M : MG.Hom.XXXX M M`（`fun x => x`）
2. **射の合成** `comp_Hom : MG.Hom.XXXX M₁ M₂ → MG.Hom.XXXX M₂ M₃ → MG.Hom.XXXX M₁ M₃`
3. **自己同型 / 核（Kernel） / 像（Image）**：
   - `End(M) := MG.Hom.XXXX M M` 上の合成演算は自動的にモノイドをなす！（これにより、幾何的構造や独自構造の「対称性・変換群」が自然発生する）
   - 異なる2つの具体型 $T_1, T_2$ が同じ `MG.Theory.XXXX` のインスタンスを持つとき、具体射 $\varphi : T_1 \to T_2$ を探索することで**「異なる帰納型間の同型・表現定理」**（例：2元有限型と単項鎖の偶奇の間の準同型）まで視野に入る。

---

### 3.4 なぜAIは自律的に「抽象理論の内部」を選びたくなるのか（報酬構造とニューラル学習）

#### (1) 1ステップ一斉転送（Universal Transfer）による圧倒的な報酬勾配
抽象理論 `M : MG.Theory.XXXX` の内部で証明した定理 `Thm_abs` は、$k$ 個の具体インスタンス `M₁, ..., M_k` に対して、たった1ステップの適用 `Thm_abs M_i` で**$k$ 個の具体定理へ一斉転送**できる。
- v0.2 報酬関数において、抽象定理の利得は：
  - **圧縮率 $C$**：具体証明を $k$ 回書く代わりに1つの抽象証明で $k$ 個を生成（高圧縮）
  - **型横断倍率 $X(d) = 1 + 0.6(m_{\text{types}} - 1)$**：$m_{\text{types}}$ 個の異なる型すべてに効くため倍率が跳ね上がる
  - **論理的深度 $L_{\text{depth}}$**：抽象公理や内部概念を経由するほど深い DAG になる
  - **発展性 $F$（新規追加指標）**：その `MG.Theory.XXXX` 内部で過去 $W$ ステップに生み出された新規内部定理・転送定理の総報酬

結果として、人間が「群論を優先せよ」と指示しなくても、**「具体探索で共通構造を見つける → 構造を束ねる → その内部に入って定理を量産し全具体型へ転送する」**戦略が自然に最大報酬を獲得する。

#### (2) ランダム初期化小型 Transformer の役割拡張（Wake-Sleep 理論条件付きモデル）
現在の `MathGenesisTransformer`（ASTトークン列を入力する Decoder-only Transformer + Value Head）を、以下のように段階的に拡張する：

1. **理論コンテキスト条件付け（Theory-Conditioned Input）**：
   - 入力列を `[<BOS>, <CTX_THEORY>, (公理AST要約...), <GOAL>, (予想命題AST), <EOS>]` に統一する。
   - 具体型探索のときは `<CTX_CONCRETE>`、理論内部探索のときは `<CTX_THEORY>` を先頭に置くだけで、**同一の小型 Transformer が具体世界と抽象世界をシームレスに扱える**。
2. **二段階スケジューリング（Meta-Bandit + Neural Scorer）**：
   - **上位選択（どこで考えるか）**：具体探索プールと各 Active Theory `MG.Theory.XXXX` の間で、各理論の Value Head 平均予測＋発展性 $F$（UCB / MAP-Elites クォータ付き）により、各世代の計算予算を配分する。
   - **下位選択（その中で何を考えるか）**：選ばれた理論の内部で E-graph / 文法 / 内部概念生成器が出した候補予想・候補定義を Transformer がスコア付けし、上位を証明試行する。
3. **DreamProver 型 Wake-Sleep サイクル**：
   - **Wake（探索）**：具体探索＋選択された抽象理論の内部推論＋1ステップ一斉転送を実行。
   - **Sleep-Abstract（統合）**：新しい具体定理を型横断抽象化・構造バンドル化し、成熟した理論を Active Theory へ昇格・`MG.Hom.*` を自動生成。
   - **Sleep-Train（自己学習）**：成功した具体証明・抽象内部定理・内部概念定義を $R_{\text{v0.2}}$ 重み付き RWR で学習し、失敗予想を負例として Value Head を更新。これにより、**ある抽象理論で学んだ「証明できそうな構造パターン」が、別の抽象理論（や独自理論）の内部推論へ転移する**。

---

## 4. 段階的実装ロードマップ（v0.2-Step 2）

現在のコードベース（`engine/`, `models/`, `experiments/`）を壊さず、以下の4ステップで着実に実装・検証できる：

| ステップ | 実装モジュール | 到達目標（検証基準） |
|---|---|---|
| **Step 2A** | `engine/theory_bundler.py` | 複数型にまたがる共起法則束を自動検出し、複合構造 `MG.Theory.XXXX` を Lean カーネルへ登録（例：半群＋単位元＋$\forall\exists$逆元、前順序など） |
| **Step 2B** | `engine/abstract_prover.py` | 抽象コンテキスト `Γ_M` 上での **E-graph 等式飽和＋Lean証明項復元** と **ホーン節/∃チェイニング** を実装。抽象理論の内部から「単位元一意性」「逆元法則」「消去律」「前順序から同値関係の構成」などを自力証明し、全具体インスタンスへ1ステップ転送（独立 `lean` CLI `PASS`） |
| **Step 2C** | `engine/morphism_synth.py` | 任意の `MG.Theory.XXXX` から `MG.Hom.XXXX`（構造保存写像）・`id_Hom`・`comp_Hom`・内部部分述語（`Center` 等）をドメイン非依存で自動生成・証明 |
| **Step 2D** | `models/train.py` + `experiments/run_v02_theory.py` | `[<CTX_THEORY>, 公理, <GOAL>, 命題]` 形式の理論条件付き Transformer と二段階予算配分を接続し、「理論内部推論あり vs なし」の多世代比較実験を実施 |

---

## 5. 期待される長期的帰結（多様な分野と独自理論の創発）

この Stage 2 が動き出すと、同じ単一の仕組みの上で以下のすべてが自然に射程に入る：
- **代数学**：結合律＋単位元＋可逆性の束 $\Rightarrow$ 群の内部定理（一意性・消去律・中心・準同型・正規性様述語）へ自律発展
- **順序・位相・幾何様理論**：因子関係 $R_f$ の前順序束・対称関係・二項/三項関係の束 $\Rightarrow$ 同値類・極小元・単調写像・自己同型変換群 `End(M)` へ自律発展
- **圏論的構造**：任意の `MG.Theory.XXXX` に対して `MG.Hom.XXXX` と `comp_Hom` が機械生成されることで、「対象＋射＋合成＋恒等射」という圏の原型が**あらゆる理論の上層に自然発生**し、さらにそれらを束ねて「圏そのものの抽象理論」へ昇格しうる
- **完全独自理論（Alien Theories）**：人間が名前を付けていない非標準な法則束（例：非結合だが特殊な対合と可逆性を持つ束）であっても、E-graph 飽和・内部述語発明・`MG.Hom.*` 生成がそのまま動くため、**人間には馴染みのない独自数学体系が自律的に深掘りされる**現象を直接観察できる
