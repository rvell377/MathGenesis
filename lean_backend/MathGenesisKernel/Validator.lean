import Lean
import MathGenesisKernel.Ast
import MathGenesisKernel.Audit

namespace MathGenesisKernel

open Lean

structure KernelState where
  foundation : String
  classicalAxioms : List Name
  env : Environment
  allowedAxioms : NameSet
  allowedConstants : NameSet
  committedDecls : Array DeclSpec := #[]
  snapshots : Std.HashMap String (Environment × NameSet × Array DeclSpec) := {}

def envAllNames (env : Environment) : NameSet :=
  let s1 := env.constants.map₁.fold (init := ({} : NameSet)) fun acc n _ => acc.insert n
  env.constants.map₂.foldl (init := s1) fun acc n _ => acc.insert n

def kernelExceptionToString (e : Kernel.Exception) : IO String := do
  let opts : Options := {}
  let md := e.toMessageData opts
  md.toString

def addClassicalAxiom (env : Environment) (axName : Name) : IO (Except String (Environment × List Name)) := do
  let u := Name.mkSimple "u"
  let v := Name.mkSimple "v"
  let eqConst (lvl : Level) := Expr.const `MG.F1.Eq [lvl]
  let orConst := Expr.const `MG.F1.Or []
  let notConst := Expr.const `MG.F1.Not []
  let prop := Expr.sort Level.zero
  match axName with
  | `MG.Axiom.propext =>
    -- ∀ (a b : Prop), (a → b) → (b → a) → MG.F1.Eq a b
    let ty :=
      Expr.forallE `a prop (
        Expr.forallE `b prop (
          Expr.forallE `h1 (Expr.forallE `_ (Expr.bvar 1) (Expr.bvar 1) .default) (
            Expr.forallE `h2 (Expr.forallE `_ (Expr.bvar 1) (Expr.bvar 3) .default) (
              Expr.app (Expr.app (Expr.app (eqConst (Level.succ Level.zero)) prop) (Expr.bvar 3)) (Expr.bvar 2)
            ) .default
          ) .default
        ) .implicit
      ) .implicit
    let decl := Declaration.axiomDecl { name := axName, levelParams := [], type := ty, isUnsafe := false }
    match env.addDeclCore 0 decl none with
    | .ok env' => return Except.ok (env', [axName])
    | .error e => return Except.error s!"Failed to add propext: {← kernelExceptionToString e}"
  | `MG.Axiom.em =>
    -- ∀ (p : Prop), MG.F1.Or p (MG.F1.Not p)
    let ty :=
      Expr.forallE `p prop (
        Expr.app (Expr.app orConst (Expr.bvar 0)) (Expr.app notConst (Expr.bvar 0))
      ) .default
    let decl := Declaration.axiomDecl { name := axName, levelParams := [], type := ty, isUnsafe := false }
    match env.addDeclCore 0 decl none with
    | .ok env' => return Except.ok (env', [axName])
    | .error e => return Except.error s!"Failed to add em: {← kernelExceptionToString e}"
  | `MG.Axiom.funext =>
    -- ∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}, (∀ x, Eq (f x) (g x)) → Eq f g
    let su := Expr.sort (Level.param u)
    let sv := Expr.sort (Level.param v)
    let piTy := Expr.forallE `x (Expr.bvar 1) (Expr.app (Expr.bvar 1) (Expr.bvar 0)) .default
    let eqLvl := Level.imax (Level.param u) (Level.param v)
    let ty :=
      Expr.forallE `α su (
        Expr.forallE `β (Expr.forallE `_ (Expr.bvar 0) sv .default) (
          Expr.forallE `f piTy (
            Expr.forallE `g (Expr.forallE `x (Expr.bvar 2) (Expr.app (Expr.bvar 2) (Expr.bvar 0)) .default) (
              Expr.forallE `h (
                Expr.forallE `x (Expr.bvar 3) (
                  Expr.app (Expr.app (Expr.app (eqConst (Level.param v)) (Expr.app (Expr.bvar 3) (Expr.bvar 0)))
                    (Expr.app (Expr.bvar 2) (Expr.bvar 0)))
                    (Expr.app (Expr.bvar 1) (Expr.bvar 0))
                ) .default
              ) (
                Expr.app (Expr.app (Expr.app (eqConst eqLvl)
                  (Expr.forallE `x (Expr.bvar 4) (Expr.app (Expr.bvar 4) (Expr.bvar 0)) .default))
                  (Expr.bvar 2))
                  (Expr.bvar 1)
              ) .default
            ) .implicit
          ) .implicit
        ) .implicit
      ) .implicit
    let decl := Declaration.axiomDecl { name := axName, levelParams := [u, v], type := ty, isUnsafe := false }
    match env.addDeclCore 0 decl none with
    | .ok env' => return Except.ok (env', [axName])
    | .error e => return Except.error s!"Failed to add funext: {← kernelExceptionToString e}"
  | `MG.Axiom.choice =>
    let su := Expr.sort (Level.param u)
    let neName := `MG.Axiom.Nonempty
    let neIntro := `MG.Axiom.Nonempty.intro
    let neInd := Declaration.inductDecl [u] 1 [{
      name := neName
      type := Expr.forallE `α su prop .default
      ctors := [{
        name := neIntro
        type := Expr.forallE `α su (Expr.forallE `val (Expr.bvar 0) (Expr.app (Expr.const neName [Level.param u]) (Expr.bvar 1)) .default) .default
      }]
    }] false
    let env1 ← match env.addDeclCore 0 neInd none with
      | .ok e => pure e
      | .error e => return Except.error s!"Failed to add Nonempty: {← kernelExceptionToString e}"
    let choiceTy :=
      Expr.forallE `α su (
        Expr.forallE `_ (Expr.app (Expr.const neName [Level.param u]) (Expr.bvar 0)) (Expr.bvar 1) .default
      ) .implicit
    let choiceDecl := Declaration.axiomDecl { name := axName, levelParams := [u], type := choiceTy, isUnsafe := false }
    match env1.addDeclCore 0 choiceDecl none with
    | .ok env2 => return Except.ok (env2, [neName, neIntro, `MG.Axiom.Nonempty.rec, axName])
    | .error e => return Except.error s!"Failed to add choice: {← kernelExceptionToString e}"
  | other => return Except.error s!"Unknown classical axiom: {other}"

def initKernelState (foundation : String) (classicalAxioms : List Name) : IO (Except String KernelState) := do
  let envRes : Except String Environment ←
    match foundation with
    | "F0" =>
      let env ← mkEmptyEnvironment
      pure (Except.ok env)
    | "F1" =>
      try
        let env ← importModules #[{ module := `Foundations.F1 }] {}
        pure (Except.ok env)
      catch e => pure (Except.error s!"Failed to import Foundations.F1: {e}")
    | "F2" =>
      try
        let env ← importModules #[{ module := `Foundations.F2 }] {}
        pure (Except.ok env)
      catch e => pure (Except.error s!"Failed to import Foundations.F2: {e}")
    | other =>
      pure (Except.error s!"Unknown foundation: {other}. Expected F0, F1, or F2.")
  match envRes with
  | Except.error err => return Except.error err
  | Except.ok baseEnv =>
    let mut env := baseEnv
    let mut allowedAxioms : NameSet := {}
    let mut errOpt : Option String := none
    if !classicalAxioms.isEmpty && foundation == "F0" then
      return Except.error "Classical axioms require Foundation F1 or F2 (MG.F1.Eq / MG.F1.Or)."
    for ax in classicalAxioms do
      match ← addClassicalAxiom env ax with
      | Except.ok (env', _) =>
        env := env'
        allowedAxioms := allowedAxioms.insert ax
      | Except.error e =>
        errOpt := some e
        break
    match errOpt with
    | some e => return Except.error e
    | none =>
      let allowedConstants := envAllNames env
      return Except.ok {
        foundation := foundation
        classicalAxioms := classicalAxioms
        env := env
        allowedAxioms := allowedAxioms
        allowedConstants := allowedConstants
      }

structure CheckDeclResponse where
  ok : Bool
  committed : Bool := false
  error : Option String := none
  usedAxioms : Array Name := #[]
  usedConstants : Array Name := #[]
  generatedNames : Array Name := #[]
  checkTimeMs : Float := 0.0

def checkDecl (st : KernelState) (spec : DeclSpec) (commit : Bool) : IO (CheckDeclResponse × KernelState) := do
  let t0 ← IO.monoNanosNow
  let name := spec.name
  if isForbiddenPrefix name then
    return ({ ok := false, error := some s!"Declaration name uses forbidden prefix: {name}" }, st)
  let kdecl := spec.toKernelDecl
  match st.env.addDeclCore 0 kdecl none with
  | .error kerr =>
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1_000_000.0
    let msg ← kernelExceptionToString kerr
    return ({ ok := false, error := some msg, checkTimeMs := ms }, st)
  | .ok newEnv =>
    -- Collect newly generated names (e.g. constructors and recursor for inductive)
    let mut generated : Array Name := #[name]
    let mut candidateAllowed := st.allowedConstants.insert name
    match spec with
    | .inductive _ _ _ _ ctors =>
      for c in ctors do
        generated := generated.push c.name
        candidateAllowed := candidateAllowed.insert c.name
      let recName := Name.str name "rec"
      if (newEnv.find? recName).isSome then
        generated := generated.push recName
        candidateAllowed := candidateAllowed.insert recName
      let recOnName := Name.str name "recOn"
      if (newEnv.find? recOnName).isSome then
        generated := generated.push recOnName
        candidateAllowed := candidateAllowed.insert recOnName
    | _ => pure ()
    let audit := auditDeclaration newEnv name st.allowedAxioms candidateAllowed
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1_000_000.0
    if !audit.ok then
      return ({
        ok := false
        error := audit.error
        usedAxioms := audit.usedAxioms
        usedConstants := audit.usedConstants
        checkTimeMs := ms
      }, st)
    else
      let st' :=
        if commit then
          { st with
            env := newEnv
            allowedConstants := candidateAllowed
            committedDecls := st.committedDecls.push spec }
        else st
      return ({
        ok := true
        committed := commit
        usedAxioms := audit.usedAxioms
        usedConstants := audit.usedConstants
        generatedNames := generated
        checkTimeMs := ms
      }, st')

/-- Verify that a conjecture expression is well-typed and has type `Prop` (`Sort 0`). -/
def checkConjecture (st : KernelState) (lparams : List Name) (propExpr : Expr) : IO (Bool × Option String × Float) := do
  let t0 ← IO.monoNanosNow
  let probeName := `_mg_conj_probe
  let probeDecl := Declaration.defnDecl {
    name := probeName
    levelParams := lparams
    type := Expr.sort Level.zero
    value := propExpr
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe
  }
  match st.env.addDeclCore 0 probeDecl none with
  | .error kerr =>
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1_000_000.0
    let msg ← kernelExceptionToString kerr
    return (false, some msg, ms)
  | .ok newEnv =>
    let audit := auditDeclaration newEnv probeName st.allowedAxioms (st.allowedConstants.insert probeName)
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1_000_000.0
    if !audit.ok then
      return (false, audit.error, ms)
    else
      return (true, none, ms)

/-- Check definitional equality of two closed terms in the current target Environment. -/
def checkDefEq (st : KernelState) (lhs rhs : Expr) : IO (Bool × Option String × Float) := do
  let t0 ← IO.monoNanosNow
  match Kernel.isDefEq st.env LocalContext.empty lhs rhs with
  | .ok eq =>
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1_000_000.0
    return (eq, none, ms)
  | .error kerr =>
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1_000_000.0
    let msg ← kernelExceptionToString kerr
    return (false, some msg, ms)

/-- Export the entire committed knowledge base as a standalone `prelude`-only Lean 4 file. -/
def exportLeanSource (st : KernelState) : String :=
  let header :=
    match st.foundation with
    | "F0" => "prelude\n-- Exported from MathGenesis (Foundation-0)\n\n"
    | "F1" => "prelude\nimport Foundations.F1\n-- Exported from MathGenesis (Foundation-1)\n\n"
    | "F2" => "prelude\nimport Foundations.F2\n-- Exported from MathGenesis (Foundation-2)\n\n"
    | _ => "prelude\n\n"
  let axHeader :=
    if st.classicalAxioms.isEmpty then ""
    else "import Foundations.Classical\n\n"
  let body := "\n".intercalate (st.committedDecls.toList.map renderDeclToLean)
  header ++ axHeader ++ body

end MathGenesisKernel
