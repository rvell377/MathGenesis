# MathGenesis v5.0 研究・実装計画（再考版）

作成日: 2026-12-15  
ベースライン: **MathGenesis v4.5 (`ba2f63b`)** — 第四次ゼロベース外部監査 **`82 / 100`**（Soundness `4/4`, 形式証明 `94/100`, 数学的妥当性 `91/100`, 再現可能性 `91/100`, arXiv `94/100`, Workshop `90/100`, ITP/CICM `77/100`）。Paper 1 (`docs/PAPER_DRAFT.md`) は v4.5 で凍結完了。

---

## 1. v5.0 の中心的な研究課題（1本のストーリー）

原点プロトコル (`docs/RESEARCH_PROTOCOL.md`) の **段階 C（継続的・再帰的な理論成長）** へ移行する。  
v4.5 が「単一演算の商構造発見・無公理認証と局所抽象化の限界」を実証したのに対し、v5.0 は以下の1つの問いを中心に据える：

> **「多様な代数世界（非左単位元文法・2演算同時商を含む）で発見された代数構造群を、『同型写像の自動合成による横の統合（定理輸送）』と『複数構造を跨ぐ再帰的抽象理論抽出による縦の階層化』で再帰的に結合したとき、単一構造では達成できなかった (1) 未証明法則（例：可換律 `comm`）の新規無公理証明 と (2) All-Candidate Exact 0-1 AST コストにおける圧縮の相転移 は実際に起こるか？」**

### 先行研究に対する独自性（空白地帯）
- **Pumpkin Pi (POPL '21) / Trocq (POPL '24) / Isabelle Transfer**：人間が与えた同型・関係に沿った自動輸送。MathGenesis v5.0 は **探索器自身が発見した帰納的商代数同士の同型写像 $(h, g)$ そのものを自動合成**し、無公理 Lean 4 (`F1`) で証明して定理を輸送する。
- **HR / IsaScheme / TheSy / Ruler-Enumo**：単一の型・演算群の理論探索。MathGenesis v5.0 は **発見済み複数商構造からラベル非依存で多相抽象理論 `MG.QTheory.*` を自動合成**し、深い派生定理を一括移送して Exact 0-1 AST 圧縮の相転移境界 $(K^*, D^*)$ を測る。
- **既存資産の活用**：`engine/theory_bundler.py`（`MG.Theory.*`）および `engine/abstract_prover.py`（1ステップ移送）を `engine/quotient_algebra.py` と1本の再帰ループへ統合する。

---

## 2. 設計時に織り込む5つの厳格化（過去の監査教訓の先取り）

1. **ターゲットのハードコード禁止（統一プール）**：`Nat` を特別扱いせず、**「素の帰納的代数 ($\phi = \mathrm{id}$) $\cup$ 発見された非退化商代数 ($\phi \ne \mathrm{id}$)」の統一プール**上で All-pairs 同型探索を行い、ASTサイズ最小の構造を自律的に代表元とする。これにより `MG.T001` (`Nat`) の既証明 `comm` を `MG.T002`〜`MG.T036` の商モノイド 22 件へ自動輸送し、`comm = unknown` の一挙突破を狙う。
2. **異型リカーサ合成の探索空間縮約**：
   - $\phi_A$ が消去する再帰引数を事前解析して $h : T_A \to T_B$ の探索空間から剪定。
   - 有限商同士 ($|\mathrm{Im}(\phi)| \le 6$) は正準 Cayley 表の bijection からコンストラクタ値表を決定的に逆算して構成。
3. **圧縮相転移実験の無バイアス性**：評価問題は法則を知らない汎用ランダム等式生成器（サイズ/深さ $D$ パラメータ化・既存補題重複除去済み）のみから生成し、`B` / `B+Q` / `B+IsoTransport` / `B+Q+CrossTheory` を同一の All-Candidate Exact 0-1 AST コストで比較。
4. **独立 Lean 検証監査器（Verifier-Side Reconstruction）**：最終分類・同型判定を Python ステータスではなく、エクスポートされた `.lean` 環境の定理型から独立に再構築する監査スクリプトを導入。
5. **再現性・統計基盤の初日組み込み**：共通モジュール `engine/stats_rigor.py`（$n \le 16$ の厳密符号反転検定・Holm–Bonferroni 補正・交差型 `schema × seed` ブートストラップ）、**本実験前のコードコミット徹底**（`git_commit` 完全一致＋`git_dirty`・ソース SHA-256 記録）、構造反証 `MG.Quot.Refute_*` を含む完全マニフェスト。

---

## 3. 4フェーズ実行ロードマップ

| Phase | モジュール | 反証可能なマイルストーン（完了条件） |
|---|---|---|
| **Phase 5.0（基盤）** | `engine/stats_rigor.py`, `engine/lean_independent_auditor.py` | ① 厳密符号反転検定・Holm–Bonferroni 補正・交差型ブートストラップの単体テスト PASS。<br>② `.lean` エクスポートから分類・同型を再構築する独立監査器の単体テスト PASS。 |
| **Phase 5.1（横の統合）** | `engine/isomorphism_synthesis.py` | ① 統一プール（素の代数 $\cup$ 商代数）上で `BinTree / ~_phi ≅ (Nat, +, 0)` の同型写像 $(h, g)$ と 5 定理を **100% 自動合成・無公理 CLI PASS**。<br>② 36スキーマの 82 非退化商インスタンスを同型類に縮約し、実質的な非同型構造数を確定。<br>③ 同型輸送 (`MG.Iso.Transport_*`) により、v4.5 で `comm = unknown` だった可換モノイド群から新規に `lean_certified_commutative_monoid` を無公理証明。 |
| **Phase 5.2（縦の統合）** | `engine/recursive_abstraction.py` | ① 発見済み商構造群からラベル非依存で多相抽象理論 `MG.QTheory.*`（および忘却射による2階層目抽象化）を自動合成し、深い派生定理を一括移送。<br>② 汎用ランダム等式生成器による $(K, D)$ グリッド上で All-Candidate Exact 0-1 AST コストを測定し、**圧縮相転移境界 $(K^*, D^*)$ の有無を厳密検証**。 |
| **Phase 5.3（世界拡張）** | `engine/multi_op_quotient.py` | ① 左単位元率 `< 50%` の非左単位元・対称再帰文法 (`G4_non_unital`, `G5_symmetric`) と正規化後観測同値（$\bmod\, 2$ 型有限指数合同）を独立ベンチマークで認証。<br>② 同一型上の2演算 $(f, g)$ を同時保存する非退化商代数（分配律・格子吸収律の認証含む）を無公理 Lean 認証。 |

---

## 4. 次セッション開始時のアクション
1. `docs/PLAN_v50.md` を確認し、**Phase 5.0（`engine/stats_rigor.py` & 独立 Lean 監査器）** から着手。
2. 続けて **Phase 5.1（`engine/isomorphism_synthesis.py`：統一プール同型自動合成・`BinTree ≅ Nat` 完全自動化・82件非同型分類・`comm` 同型輸送）** のプロトタイプと単体テストを構築・検証する。
