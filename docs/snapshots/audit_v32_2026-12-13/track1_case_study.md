# Audit v3.2 Track 1 End-to-End Case Study

- **Source Run**: `runs/audit_v32_track1_ablation/R2c_full_abstraction` (`exported.lean`, `knowledge.db`)
- **Foundation**: `F1` (ZERO `Nat`, ZERO axioms, ZERO domain templates)
- **Independent Lean 4 CLI Verification**: `PASS` | **All Declarations Zero Axioms**: `True`

## Discovery Chain Overview

```text
MG.Type.0003 (0,1,1)  ──►  MG.Op.0014 (binary recursive op)
                              │
                              ├──► MG.VLem.0003_0001 (auto subgoal lemma: c1 distributes)
                              ├──► MG.VLem.0003_0002 (generalized auto-lemma: op (op x y) z = op y z)
                              │
                              ├──► MG.VT.0068 (proved via MG.VLem.0003_0002)
                              └──► MG.VT.0075 (left-commutativity, induction + MG.VLem.0003_0001)
                                      │
                                      ▼  (cross-type bundling across 3 types / 5 instances)
                              MG.Theory.0006  ◄── MG.TInst.0006_1
                                      │
                                      ▼  (purely abstract equational proof, zero induction)
                              MG.TThm.0021
                                      │
                                      ▼  (1-step transfer to UNSEEN type MG.UType.0008 (0,1,1,2))
                              MG.UInst.0002  ──►  MG.UXfer.0005 := (@MG.TThm.«0021» @MG.UInst.«0002»)
```

## Exact Lean 4 Declarations

### 1. Exploration Inductive Type (`MG.Type.0003`, signature `(0, 1, 1)`)

- **DB Name**: `MG.Type.0003` | **Kind**: `inductive` | **Origin**: `search` | **AST Size**: `8` | **Axioms**: `[]` | **Lines**: `exported.lean:373-376`
- **Role**: A zero-prior infinite inductive type with one nullary constructor `c0` and two unary constructors `c1, c2 : T -> T` (isomorphic to binary strings / two-successor trees), declared directly in Foundation-1 with zero axioms.

```lean
inductive MG.Type.«0003» : (Sort 1) where
  | c0 : @MG.Type.«0003»
  | c1 : (∀ (x0 : @MG.Type.«0003»), @MG.Type.«0003»)
  | c2 : (∀ (x0 : @MG.Type.«0003»), @MG.Type.«0003»)
```

### 2. Grammar-Synthesized Recursive Binary Operation (`MG.Op.0014`)

- **DB Name**: `MG.Op.0014` | **Kind**: `def` | **Origin**: `search` | **AST Size**: `32` | **Axioms**: `[]` | **Lines**: `exported.lean:390-391`
- **Role**: A binary recursive operation `T -> T -> T` synthesized from the generic structural recursor `MG.Type.0003.rec`: on `c0` it returns `x1`; on `c1 x` it discards the `c1` and recurses (`ih`); on `c2 x` it wraps the recursive result in `c1`.

```lean
noncomputable def MG.Op.«0014» : (∀ (x0 : @MG.Type.«0003»), (∀ (x1 : @MG.Type.«0003»), @MG.Type.«0003»)) :=
  (fun (x0 : @MG.Type.«0003») => (fun (x1 : @MG.Type.«0003») => (@MG.Type.«0003».rec.{1} (fun (x2 : @MG.Type.«0003») => @MG.Type.«0003») x1 (fun (x2 : @MG.Type.«0003») => (fun (x3 : @MG.Type.«0003») => x3)) (fun (x2 : @MG.Type.«0003») => (fun (x3 : @MG.Type.«0003») => (@MG.Type.«0003».c1 x3))) x0)))
```

### 3. Auto-Subgoal Lemma (`MG.VLem.0003_0001`)

- **DB Name**: `MG.VLem.0003_0001` | **Kind**: `theorem` | **Origin**: `abstraction` | **AST Size**: `132` | **Axioms**: `[]` | **Lines**: `exported.lean:444-445`
- **Role**: Automatically synthesized subgoal lemma `∀ x0 x1, c1 (op14 x0 x1) = op14 x0 (c1 x1)`, proved by structural induction on `x0` using `MG.Type.0003.rec` and `MG.H.congr_arg`. Required to close the `c2` inductive step of left-commutativity laws.

```lean
theorem MG.VLem.«0003_0001» : (∀ (x0 : @MG.Type.«0003»), (∀ (x1 : @MG.Type.«0003»), (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Type.«0003».c1 (@MG.Op.«0014» x0 x1)) (@MG.Op.«0014» x0 (@MG.Type.«0003».c1 x1))))) :=
  (fun (x0 : @MG.Type.«0003») => (fun (x1 : @MG.Type.«0003») => (@MG.Type.«0003».rec.{0} (fun (x2 : @MG.Type.«0003») => (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Type.«0003».c1 (@MG.Op.«0014» x2 x1)) (@MG.Op.«0014» x2 (@MG.Type.«0003».c1 x1)))) (@MG.F1.Eq.refl.{1} @MG.Type.«0003» (@MG.Type.«0003».c1 x1)) (fun (x2 : @MG.Type.«0003») => (fun (x3 : (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Type.«0003».c1 (@MG.Op.«0014» x2 x1)) (@MG.Op.«0014» x2 (@MG.Type.«0003».c1 x1)))) => x3)) (fun (x2 : @MG.Type.«0003») => (fun (x3 : (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Type.«0003».c1 (@MG.Op.«0014» x2 x1)) (@MG.Op.«0014» x2 (@MG.Type.«0003».c1 x1)))) => (@MG.H.congr_arg.{1, 1} @MG.Type.«0003» @MG.Type.«0003» @MG.Type.«0003».c1 (@MG.Type.«0003».c1 (@MG.Op.«0014» x2 x1)) (@MG.Op.«0014» x2 (@MG.Type.«0003».c1 x1)) x3))) x0)))
```

### 4. Generalized Auto-Lemma (`MG.VLem.0003_0002`)

- **DB Name**: `MG.VLem.0003_0002` | **Kind**: `theorem` | **Origin**: `abstraction` | **AST Size**: `114` | **Axioms**: `[]` | **Lines**: `exported.lean:447-448`
- **Role**: Automatically generalized lemma `∀ x0 x1 x2, op14 (op14 x0 x1) x2 = op14 x1 x2`. Generalizing repeated variables (`op (op x x) x = op x x`) makes the induction hypothesis strong enough for `MG.Type.0003.rec` to close in one pass; this explains the jump from R2a (no generalization) to R2b (+generalization).

```lean
theorem MG.VLem.«0003_0002» : (∀ (x0 : @MG.Type.«0003»), (∀ (x1 : @MG.Type.«0003»), (∀ (x2 : @MG.Type.«0003»), (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» (@MG.Op.«0014» x0 x1) x2) (@MG.Op.«0014» x1 x2))))) :=
  (fun (x0 : @MG.Type.«0003») => (fun (x1 : @MG.Type.«0003») => (fun (x2 : @MG.Type.«0003») => (@MG.Type.«0003».rec.{0} (fun (x3 : @MG.Type.«0003») => (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» (@MG.Op.«0014» x3 x1) x2) (@MG.Op.«0014» x1 x2))) (@MG.F1.Eq.refl.{1} @MG.Type.«0003» (@MG.Op.«0014» x1 x2)) (fun (x3 : @MG.Type.«0003») => (fun (x4 : (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» (@MG.Op.«0014» x3 x1) x2) (@MG.Op.«0014» x1 x2))) => x4)) (fun (x3 : @MG.Type.«0003») => (fun (x4 : (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» (@MG.Op.«0014» x3 x1) x2) (@MG.Op.«0014» x1 x2))) => x4)) x0))))
```

### 5a. Proved Concrete Theorem via Generalized Lemma (`MG.VT.0068`)

- **DB Name**: `MG.VT.0068` | **Kind**: `theorem` | **Origin**: `search` | **AST Size**: `30` | **Axioms**: `[]` | **Lines**: `exported.lean:468-469`
- **Role**: Concrete theorem `∀ x0, op14 (op14 x0 x0) x0 = op14 x0 x0`, proved in a single instantiation step `(@MG.VLem.«0003_0002» x0 x0 x0)`.

```lean
theorem MG.VT.«0068» : (∀ (x0 : @MG.Type.«0003»), (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» (@MG.Op.«0014» x0 x0) x0) (@MG.Op.«0014» x0 x0))) :=
  (fun (x0 : @MG.Type.«0003») => (@MG.VLem.«0003_0002» x0 x0 x0))
```

### 5b. Proved Concrete Theorem via Induction + Subgoal Lemma (`MG.VT.0075`)

- **DB Name**: `MG.VT.0075` | **Kind**: `theorem` | **Origin**: `search` | **AST Size**: `208` | **Axioms**: `[]` | **Lines**: `exported.lean:489-490`
- **Role**: Left-commutativity `∀ x0 x1 x2, op14 x1 (op14 x2 x0) = op14 x2 (op14 x1 x0)`, proved by structural induction on `x1` using `MG.VLem.0003_0001` inside the `c2` step.

```lean
theorem MG.VT.«0075» : (∀ (x0 : @MG.Type.«0003»), (∀ (x1 : @MG.Type.«0003»), (∀ (x2 : @MG.Type.«0003»), (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» x1 (@MG.Op.«0014» x2 x0)) (@MG.Op.«0014» x2 (@MG.Op.«0014» x1 x0)))))) :=
  (fun (x0 : @MG.Type.«0003») => (fun (x1 : @MG.Type.«0003») => (fun (x2 : @MG.Type.«0003») => (@MG.Type.«0003».rec.{0} (fun (x3 : @MG.Type.«0003») => (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» x3 (@MG.Op.«0014» x2 x0)) (@MG.Op.«0014» x2 (@MG.Op.«0014» x3 x0)))) (@MG.F1.Eq.refl.{1} @MG.Type.«0003» (@MG.Op.«0014» x2 x0)) (fun (x3 : @MG.Type.«0003») => (fun (x4 : (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» x3 (@MG.Op.«0014» x2 x0)) (@MG.Op.«0014» x2 (@MG.Op.«0014» x3 x0)))) => x4)) (fun (x3 : @MG.Type.«0003») => (fun (x4 : (@MG.F1.Eq.{1} @MG.Type.«0003» (@MG.Op.«0014» x3 (@MG.Op.«0014» x2 x0)) (@MG.Op.«0014» x2 (@MG.Op.«0014» x3 x0)))) => (@MG.H.eq_trans.{1} @MG.Type.«0003» (@MG.Type.«0003».c1 (@MG.Op.«0014» x3 (@MG.Op.«0014» x2 x0))) (@MG.Type.«0003».c1 (@MG.Op.«0014» x2 (@MG.Op.«0014» x3 x0))) (@MG.Op.«0014» x2 (@MG.Type.«0003».c1 (@MG.Op.«0014» x3 x0))) (@MG.H.congr_arg.{1, 1} @MG.Type.«0003» @MG.Type.«0003» @MG.Type.«0003».c1 (@MG.Op.«0014» x3 (@MG.Op.«0014» x2 x0)) (@MG.Op.«0014» x2 (@MG.Op.«0014» x3 x0)) x4) (@MG.VLem.«0003_0001» x2 (@MG.Op.«0014» x3 x0))))) x1))))
```

### 6. Cross-Type Abstract Theory (`MG.Theory.0006`)

- **DB Name**: `MG.Theory.0006` | **Kind**: `inductive` | **Origin**: `abstraction` | **AST Size**: `274` | **Axioms**: `[]` | **Lines**: `exported.lean:1642-1643`
- **Role**: Abstract 1-op binary algebraic theory (`field_kinds = ['b2']`) automatically bundled by `TheoryBundler` across 5 concrete instances spanning 3 distinct exploration types: `MG.Type.0003` `(0,1,1)`, `MG.Type.0004` `(0,1,2)`, and `MG.Type.0006` `(0,1,1,1)`. Packages a carrier `Sort 1`, a binary op `x0 -> x0 -> x0`, and 10 shared equational laws.

```lean
inductive MG.Theory.«0006» : (Sort 2) where
  | mk : (∀ (x0 : (Sort 1)), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), x0))), (∀ (x2 : (∀ (x2 : x0), (@MG.F1.Eq.{1} x0 (x1 (x1 x2 x2) x2) (x1 x2 x2)))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (@MG.F1.Eq.{1} x0 (x1 x3 (x1 x4 x4)) (x1 x4 (x1 x3 x4)))))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (@MG.F1.Eq.{1} x0 (x1 x4 (x1 x5 x4)) (x1 x5 (x1 x4 x4)))))), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (@MG.F1.Eq.{1} x0 (x1 (x1 x6 x5) x6) (x1 x5 x6))))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (@MG.F1.Eq.{1} x0 (x1 (x1 x6 x6) x7) (x1 x6 x7))))), (∀ (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (@MG.F1.Eq.{1} x0 (x1 (x1 x8 x8) x7) (x1 x8 x7))))), (∀ (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (@MG.F1.Eq.{1} x0 (x1 (x1 x8 x9) x8) (x1 x9 x8))))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (@MG.F1.Eq.{1} x0 (x1 x9 (x1 x10 x11)) (x1 x10 (x1 x9 x11))))))), (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (@MG.F1.Eq.{1} x0 (x1 x10 (x1 x12 x11)) (x1 x12 (x1 x10 x11))))))), (∀ (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (@MG.F1.Eq.{1} x0 (x1 x12 (x1 x13 x11)) (x1 x13 (x1 x12 x11))))))), @MG.Theory.«0006»))))))))))))
```

### 7. Exploration Theory Instance (`MG.TInst.0006_1`)

- **DB Name**: `MG.TInst.0006_1` | **Kind**: `def` | **Origin**: `abstraction` | **AST Size**: `26` | **Axioms**: `[]` | **Lines**: `exported.lean:1645-1646`
- **Role**: Concrete witness packing `MG.Type.0003`, `MG.Op.0014`, and the 10 proved laws `MG.VT.0068`..`MG.VT.0077` into an inhabitant of `MG.Theory.0006`.

```lean
noncomputable def MG.TInst.«0006_1» : @MG.Theory.«0006» :=
  (@MG.Theory.«0006».mk @MG.Type.«0003» @MG.Op.«0014» @MG.VT.«0068» @MG.VT.«0069» @MG.VT.«0070» @MG.VT.«0072» @MG.VT.«0074» @MG.VT.«0071» @MG.VT.«0073» @MG.VT.«0077» @MG.VT.«0076» @MG.VT.«0075»)
```

### 8. Abstract Internal Theorem (`MG.TThm.0021`)

- **DB Name**: `MG.TThm.0021` | **Kind**: `theorem` | **Origin**: `abstraction` | **AST Size**: `1398` | **Axioms**: `[]` | **Lines**: `exported.lean:1948-1949`
- **Role**: Derived purely from the abstract axioms of `MG.Theory.0006` (zero structural induction on any concrete type!): `∀ (M : MG.Theory.0006), ∀ x, f x (f x (f x x)) = f x (f (f x (f x x)) (f x x))`, proved via `MG.Theory.0006.rec` and equational rewriting (`eq_trans`, `congr_arg2`, `eq_symm`).

```lean
theorem MG.TThm.«0021» : (∀ (x0 : @MG.Theory.«0006»), ((fun (x1 : @MG.Theory.«0006») => (@MG.Theory.«0006».rec.{1} (fun (x2 : @MG.Theory.«0006») => (Sort 0)) (fun (x2 : (Sort 1)) => (fun (x3 : (∀ (x3 : x2), (∀ (x4 : x2), x2))) => (fun (x4 : (∀ (x4 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x4 x4) x4) (x3 x4 x4)))) => (fun (x5 : (∀ (x5 : x2), (∀ (x6 : x2), (@MG.F1.Eq.{1} x2 (x3 x5 (x3 x6 x6)) (x3 x6 (x3 x5 x6)))))) => (fun (x6 : (∀ (x6 : x2), (∀ (x7 : x2), (@MG.F1.Eq.{1} x2 (x3 x6 (x3 x7 x6)) (x3 x7 (x3 x6 x6)))))) => (fun (x7 : (∀ (x7 : x2), (∀ (x8 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x8 x7) x8) (x3 x7 x8))))) => (fun (x8 : (∀ (x8 : x2), (∀ (x9 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x8 x8) x9) (x3 x8 x9))))) => (fun (x9 : (∀ (x9 : x2), (∀ (x10 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x10 x10) x9) (x3 x10 x9))))) => (fun (x10 : (∀ (x10 : x2), (∀ (x11 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x10 x11) x10) (x3 x11 x10))))) => (fun (x11 : (∀ (x11 : x2), (∀ (x12 : x2), (∀ (x13 : x2), (@MG.F1.Eq.{1} x2 (x3 x11 (x3 x12 x13)) (x3 x12 (x3 x11 x13))))))) => (fun (x12 : (∀ (x12 : x2), (∀ (x13 : x2), (∀ (x14 : x2), (@MG.F1.Eq.{1} x2 (x3 x12 (x3 x14 x13)) (x3 x14 (x3 x12 x13))))))) => (fun (x13 : (∀ (x13 : x2), (∀ (x14 : x2), (∀ (x15 : x2), (@MG.F1.Eq.{1} x2 (x3 x14 (x3 x15 x13)) (x3 x15 (x3 x14 x13))))))) => (∀ (x14 : x2), (@MG.F1.Eq.{1} x2 (x3 x14 (x3 x14 (x3 x14 x14))) (x3 x14 (x3 (x3 x14 (x3 x14 x14)) (x3 x14 x14))))))))))))))))) x1)) x0)) :=
  (fun (x0 : @MG.Theory.«0006») => (@MG.Theory.«0006».rec.{0} (fun (x1 : @MG.Theory.«0006») => (@MG.Theory.«0006».rec.{1} (fun (x2 : @MG.Theory.«0006») => (Sort 0)) (fun (x2 : (Sort 1)) => (fun (x3 : (∀ (x3 : x2), (∀ (x4 : x2), x2))) => (fun (x4 : (∀ (x4 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x4 x4) x4) (x3 x4 x4)))) => (fun (x5 : (∀ (x5 : x2), (∀ (x6 : x2), (@MG.F1.Eq.{1} x2 (x3 x5 (x3 x6 x6)) (x3 x6 (x3 x5 x6)))))) => (fun (x6 : (∀ (x6 : x2), (∀ (x7 : x2), (@MG.F1.Eq.{1} x2 (x3 x6 (x3 x7 x6)) (x3 x7 (x3 x6 x6)))))) => (fun (x7 : (∀ (x7 : x2), (∀ (x8 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x8 x7) x8) (x3 x7 x8))))) => (fun (x8 : (∀ (x8 : x2), (∀ (x9 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x8 x8) x9) (x3 x8 x9))))) => (fun (x9 : (∀ (x9 : x2), (∀ (x10 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x10 x10) x9) (x3 x10 x9))))) => (fun (x10 : (∀ (x10 : x2), (∀ (x11 : x2), (@MG.F1.Eq.{1} x2 (x3 (x3 x10 x11) x10) (x3 x11 x10))))) => (fun (x11 : (∀ (x11 : x2), (∀ (x12 : x2), (∀ (x13 : x2), (@MG.F1.Eq.{1} x2 (x3 x11 (x3 x12 x13)) (x3 x12 (x3 x11 x13))))))) => (fun (x12 : (∀ (x12 : x2), (∀ (x13 : x2), (∀ (x14 : x2), (@MG.F1.Eq.{1} x2 (x3 x12 (x3 x14 x13)) (x3 x14 (x3 x12 x13))))))) => (fun (x13 : (∀ (x13 : x2), (∀ (x14 : x2), (∀ (x15 : x2), (@MG.F1.Eq.{1} x2 (x3 x14 (x3 x15 x13)) (x3 x15 (x3 x14 x13))))))) => (∀ (x14 : x2), (@MG.F1.Eq.{1} x2 (x3 x14 (x3 x14 (x3 x14 x14))) (x3 x14 (x3 (x3 x14 (x3 x14 x14)) (x3 x14 x14))))))))))))))))) x1)) (fun (x1 : (Sort 1)) => (fun (x2 : (∀ (x2 : x1), (∀ (x3 : x1), x1))) => (fun (x3 : (∀ (x3 : x1), (@MG.F1.Eq.{1} x1 (x2 (x2 x3 x3) x3) (x2 x3 x3)))) => (fun (x4 : (∀ (x4 : x1), (∀ (x5 : x1), (@MG.F1.Eq.{1} x1 (x2 x4 (x2 x5 x5)) (x2 x5 (x2 x4 x5)))))) => (fun (x5 : (∀ (x5 : x1), (∀ (x6 : x1), (@MG.F1.Eq.{1} x1 (x2 x5 (x2 x6 x5)) (x2 x6 (x2 x5 x5)))))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x1), (@MG.F1.Eq.{1} x1 (x2 (x2 x7 x6) x7) (x2 x6 x7))))) => (fun (x7 : (∀ (x7 : x1), (∀ (x8 : x1), (@MG.F1.Eq.{1} x1 (x2 (x2 x7 x7) x8) (x2 x7 x8))))) => (fun (x8 : (∀ (x8 : x1), (∀ (x9 : x1), (@MG.F1.Eq.{1} x1 (x2 (x2 x9 x9) x8) (x2 x9 x8))))) => (fun (x9 : (∀ (x9 : x1), (∀ (x10 : x1), (@MG.F1.Eq.{1} x1 (x2 (x2 x9 x10) x9) (x2 x10 x9))))) => (fun (x10 : (∀ (x10 : x1), (∀ (x11 : x1), (∀ (x12 : x1), (@MG.F1.Eq.{1} x1 (x2 x10 (x2 x11 x12)) (x2 x11 (x2 x10 x12))))))) => (fun (x11 : (∀ (x11 : x1), (∀ (x12 : x1), (∀ (x13 : x1), (@MG.F1.Eq.{1} x1 (x2 x11 (x2 x13 x12)) (x2 x13 (x2 x11 x12))))))) => (fun (x12 : (∀ (x12 : x1), (∀ (x13 : x1), (∀ (x14 : x1), (@MG.F1.Eq.{1} x1 (x2 x13 (x2 x14 x12)) (x2 x14 (x2 x13 x12))))))) => (fun (x13 : x1) => (@MG.H.eq_trans.{1} x1 (x2 x13 (x2 x13 (x2 x13 x13))) (x2 x13 (x2 x13 (x2 (x2 x13 (x2 x13 x13)) x13))) (x2 x13 (x2 (x2 x13 (x2 x13 x13)) (x2 x13 x13))) (@MG.H.eq_trans.{1} x1 (x2 x13 (x2 x13 (x2 x13 x13))) (x2 x13 (x2 x13 (x2 (x2 x13 x13) x13))) (x2 x13 (x2 x13 (x2 (x2 x13 (x2 x13 x13)) x13))) (@MG.H.congr_arg2.{1, 1, 1} x1 x1 x1 x2 x13 x13 (x2 x13 (x2 x13 x13)) (x2 x13 (x2 (x2 x13 x13) x13)) (@MG.F1.Eq.refl.{1} x1 x13) (@MG.H.congr_arg2.{1, 1, 1} x1 x1 x1 x2 x13 x13 (x2 x13 x13) (x2 (x2 x13 x13) x13) (@MG.F1.Eq.refl.{1} x1 x13) (@MG.H.eq_symm.{1} x1 (x2 (x2 x13 x13) x13) (x2 x13 x13) (x3 x13)))) (@MG.H.congr_arg2.{1, 1, 1} x1 x1 x1 x2 x13 x13 (x2 x13 (x2 (x2 x13 x13) x13)) (x2 x13 (x2 (x2 x13 (x2 x13 x13)) x13)) (@MG.F1.Eq.refl.{1} x1 x13) (@MG.H.congr_arg2.{1, 1, 1} x1 x1 x1 x2 x13 x13 (x2 (x2 x13 x13) x13) (x2 (x2 x13 (x2 x13 x13)) x13) (@MG.F1.Eq.refl.{1} x1 x13) (@MG.H.eq_symm.{1} x1 (x2 (x2 x13 (x2 x13 x13)) x13) (x2 (x2 x13 x13) x13) (x6 (x2 x13 x13) x13))))) (@MG.H.congr_arg2.{1, 1, 1} x1 x1 x1 x2 x13 x13 (x2 x13 (x2 (x2 x13 (x2 x13 x13)) x13)) (x2 (x2 x13 (x2 x13 x13)) (x2 x13 x13)) (@MG.F1.Eq.refl.{1} x1 x13) (@MG.H.eq_symm.{1} x1 (x2 (x2 x13 (x2 x13 x13)) (x2 x13 x13)) (x2 x13 (x2 (x2 x13 (x2 x13 x13)) x13)) (x4 (x2 x13 (x2 x13 x13)) x13))))))))))))))))) x0))
```

### 9. Unseen Infinite Inductive Type (`MG.UType.0008`, signature `(0, 1, 1, 2)`)

- **DB Name**: `MG.UType.0008` | **Kind**: `inductive` | **Origin**: `search` | **AST Size**: `13` | **Axioms**: `[]` | **Lines**: `exported.lean:2024-2028`
- **Role**: A brand-new 4-constructor infinite inductive type (nullary `c0`, two unary `c1, c2`, and one binary branching constructor `c3`) never seen during exploration or bundling.

```lean
inductive MG.UType.«0008» : (Sort 1) where
  | c0 : @MG.UType.«0008»
  | c1 : (∀ (x0 : @MG.UType.«0008»), @MG.UType.«0008»)
  | c2 : (∀ (x0 : @MG.UType.«0008»), @MG.UType.«0008»)
  | c3 : (∀ (x0 : @MG.UType.«0008»), (∀ (x1 : @MG.UType.«0008»), @MG.UType.«0008»))
```

### 10. Unseen Recursive Binary Operation (`MG.Op.0046`)

- **DB Name**: `MG.Op.0046` | **Kind**: `def` | **Origin**: `search` | **AST Size**: `42` | **Axioms**: `[]` | **Lines**: `exported.lean:2042-2043`
- **Role**: A recursive binary operation on the unseen type `MG.UType.0008` synthesized by the same generic recursor grammar.

```lean
noncomputable def MG.Op.«0046» : (∀ (x0 : @MG.UType.«0008»), (∀ (x1 : @MG.UType.«0008»), @MG.UType.«0008»)) :=
  (fun (x0 : @MG.UType.«0008») => (fun (x1 : @MG.UType.«0008») => (@MG.UType.«0008».rec.{1} (fun (x2 : @MG.UType.«0008») => @MG.UType.«0008») x1 (fun (x2 : @MG.UType.«0008») => (fun (x3 : @MG.UType.«0008») => x3)) (fun (x2 : @MG.UType.«0008») => (fun (x3 : @MG.UType.«0008») => x3)) (fun (x2 : @MG.UType.«0008») => (fun (x3 : @MG.UType.«0008») => (fun (x4 : @MG.UType.«0008») => (fun (x5 : @MG.UType.«0008») => (@MG.UType.«0008».c1 x4))))) x0)))
```

### 11. Unseen Theory Instance (`MG.UInst.0002`)

- **DB Name**: `MG.UInst.0002` | **Kind**: `def` | **Origin**: `abstraction` | **AST Size**: `26` | **Axioms**: `[]` | **Lines**: `exported.lean:2330-2331`
- **Role**: Packages `MG.UType.0008`, `MG.Op.0046`, and its 10 proved laws (`MG.VT.0229`..`MG.VT.0238`) into an inhabitant of the previously discovered abstract theory `MG.Theory.0006`.

```lean
noncomputable def MG.UInst.«0002» : @MG.Theory.«0006» :=
  (@MG.Theory.«0006».mk @MG.UType.«0008» @MG.Op.«0046» @MG.VT.«0229» @MG.VT.«0230» @MG.VT.«0231» @MG.VT.«0233» @MG.VT.«0235» @MG.VT.«0232» @MG.VT.«0234» @MG.VT.«0238» @MG.VT.«0237» @MG.VT.«0236»)
```

### 12. Unseen 1-Step Transfer (`MG.UXfer.0005`)

- **DB Name**: `MG.UXfer.0005` | **Kind**: `theorem` | **Origin**: `abstraction` | **AST Size**: `44` | **Axioms**: `[]` | **Lines**: `exported.lean:2333-2334`
- **Role**: Transfers `MG.TThm.0021` to the unseen type `MG.UType.0008` and op `MG.Op.0046` in a **single function application**: `(@MG.TThm.«0021» @MG.UInst.«0002»)`, verified axiom-free by the independent Lean 4 CLI.

```lean
theorem MG.UXfer.«0005» : (∀ (x0 : @MG.UType.«0008»), (@MG.F1.Eq.{1} @MG.UType.«0008» (@MG.Op.«0046» x0 (@MG.Op.«0046» x0 (@MG.Op.«0046» x0 x0))) (@MG.Op.«0046» x0 (@MG.Op.«0046» (@MG.Op.«0046» x0 (@MG.Op.«0046» x0 x0)) (@MG.Op.«0046» x0 x0))))) :=
  (@MG.TThm.«0021» @MG.UInst.«0002»)
```
