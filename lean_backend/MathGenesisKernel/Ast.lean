import Lean

namespace MathGenesisKernel

open Lean

/-- Restricted declaration specification accepted from the AI/search engine.
    Note: axioms, sorry, partial, unsafe, and tactics cannot be represented here. -/
structure CtorSpec where
  name : Name
  type : Expr
  deriving Inhabited

inductive DeclSpec where
  | inductive (name : Name) (levelParams : List Name) (numParams : Nat) (type : Expr) (ctors : List CtorSpec)
  | define (name : Name) (levelParams : List Name) (type : Expr) (value : Expr)
  | prove (name : Name) (levelParams : List Name) (type : Expr) (value : Expr)
  deriving Inhabited

def DeclSpec.name : DeclSpec → Name
  | .inductive n _ _ _ _ => n
  | .define n _ _ _ => n
  | .prove n _ _ _ => n

def DeclSpec.kindStr : DeclSpec → String
  | .inductive .. => "inductive"
  | .define .. => "define"
  | .prove .. => "prove"

def parseNameStr (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

partial def parseLevel (j : Json) : Except String Level := do
  match j with
  | .num n =>
    if n.exponent == 0 && n.mantissa >= 0 then
      pure (Level.ofNat n.mantissa.toNat)
    else
      throw s!"Invalid numeric universe level: {j}"
  | .str s =>
    pure (Level.param (parseNameStr s))
  | .obj _ =>
    let tag ← j.getObjValAs? String "tag"
    match tag with
    | "zero" => pure Level.zero
    | "param" =>
      let name ← j.getObjValAs? String "name"
      pure (Level.param (parseNameStr name))
    | "succ" =>
      let inner ← j.getObjVal? "inner"
      pure (Level.succ (← parseLevel inner))
    | "max" =>
      let lhs ← j.getObjVal? "lhs"
      let rhs ← j.getObjVal? "rhs"
      pure (Level.max (← parseLevel lhs) (← parseLevel rhs))
    | "imax" =>
      let lhs ← j.getObjVal? "lhs"
      let rhs ← j.getObjVal? "rhs"
      pure (Level.imax (← parseLevel lhs) (← parseLevel rhs))
    | other => throw s!"Unknown level tag: {other}"
  | _ => throw s!"Invalid universe level JSON: {j}"

def parseBinderInfo (j : Json) : Except String BinderInfo := do
  match j.getObjValAs? String "binderInfo" with
  | .ok "default" => pure .default
  | .ok "implicit" => pure .implicit
  | .ok "strictImplicit" => pure .strictImplicit
  | .ok "instImplicit" => pure .instImplicit
  | .ok other => throw s!"Unknown binderInfo: {other}"
  | .error _ => pure .default

def parseOptBinderName (j : Json) (fallback : String) : Name :=
  match j.getObjValAs? String "name" with
  | .ok s => if s.isEmpty then Name.mkSimple fallback else Name.mkSimple s
  | .error _ => Name.mkSimple fallback

partial def parseExpr (j : Json) : Except String Expr := do
  let tag ← j.getObjValAs? String "tag"
  match tag with
  | "sort" =>
    let lvlJson ← j.getObjVal? "level"
    let lvl ← parseLevel lvlJson
    pure (Expr.sort lvl)
  | "bvar" =>
    let idx ← j.getObjValAs? Nat "idx"
    pure (Expr.bvar idx)
  | "const" =>
    let nameStr ← j.getObjValAs? String "name"
    let lvls ← match j.getObjVal? "levels" with
      | .ok (.arr arr) => arr.toList.mapM parseLevel
      | .ok _ => throw "const.levels must be an array"
      | .error _ => pure []
    pure (Expr.const (parseNameStr nameStr) lvls)
  | "app" =>
    let fn ← parseExpr (← j.getObjVal? "fn")
    let arg ← parseExpr (← j.getObjVal? "arg")
    pure (Expr.app fn arg)
  | "lam" =>
    let bName := parseOptBinderName j "x"
    let bType ← parseExpr (← j.getObjVal? "binderType")
    let body ← parseExpr (← j.getObjVal? "body")
    let bi ← parseBinderInfo j
    pure (Expr.lam bName bType body bi)
  | "forall" =>
    let bName := parseOptBinderName j "x"
    let bType ← parseExpr (← j.getObjVal? "binderType")
    let body ← parseExpr (← j.getObjVal? "body")
    let bi ← parseBinderInfo j
    pure (Expr.forallE bName bType body bi)
  | "let" =>
    let bName := parseOptBinderName j "v"
    let ty ← parseExpr (← j.getObjVal? "type")
    let val ← parseExpr (← j.getObjVal? "val")
    let body ← parseExpr (← j.getObjVal? "body")
    pure (Expr.letE bName ty val body false)
  | other =>
    throw s!"Disallowed or unknown AST tag: {other}"

def parseLevelParams (j : Json) : Except String (List Name) := do
  match j.getObjVal? "levelParams" with
  | .ok (.arr arr) =>
    arr.toList.mapM fun item => do
      let s ← item.getStr?
      pure (parseNameStr s)
  | .ok _ => throw "levelParams must be an array of strings"
  | .error _ => pure []

def parseDeclSpec (j : Json) : Except String DeclSpec := do
  let op ← j.getObjValAs? String "op"
  let nameStr ← j.getObjValAs? String "name"
  let name := parseNameStr nameStr
  let lparams ← parseLevelParams j
  match op with
  | "inductive" =>
    let numParams ← j.getObjValAs? Nat "numParams"
    let ty ← parseExpr (← j.getObjVal? "type")
    let ctorsJson ← j.getObjVal? "ctors"
    let ctorsArr ← match ctorsJson with
      | .arr a => pure a
      | _ => throw "inductive.ctors must be an array"
    let ctors ← ctorsArr.toList.mapM fun cj => do
      let cname ← cj.getObjValAs? String "name"
      let cty ← parseExpr (← cj.getObjVal? "type")
      pure { name := parseNameStr cname, type := cty : CtorSpec }
    pure (.inductive name lparams numParams ty ctors)
  | "define" =>
    let ty ← parseExpr (← j.getObjVal? "type")
    let val ← parseExpr (← j.getObjVal? "value")
    pure (.define name lparams ty val)
  | "prove" =>
    let ty ← parseExpr (← j.getObjVal? "type")
    let val ← parseExpr (← j.getObjVal? "value")
    pure (.prove name lparams ty val)
  | other =>
    throw s!"Disallowed or unknown declaration op: {other}"

def DeclSpec.toKernelDecl : DeclSpec → Declaration
  | .inductive name lparams numParams type ctors =>
    let kCtors := ctors.map fun c => { name := c.name, type := c.type : Constructor }
    Declaration.inductDecl lparams numParams [{ name := name, type := type, ctors := kCtors }] false
  | .define name lparams type value =>
    Declaration.defnDecl {
      name := name
      levelParams := lparams
      type := type
      value := value
      hints := ReducibilityHints.regular 0
      safety := DefinitionSafety.safe
    }
  | .prove name lparams type value =>
    Declaration.thmDecl {
      name := name
      levelParams := lparams
      type := type
      value := value
    }

/-! ### Standalone prelude-compatible Lean 4 exporter -/

partial def renderLevel : Level → String
  | .zero => "0"
  | .succ l =>
    match l.toNat with
    | some n => toString (n + 1)
    | none => s!"({renderLevel l} + 1)"
  | .max l1 l2 => s!"(max {renderLevel l1} {renderLevel l2})"
  | .imax l1 l2 => s!"(imax {renderLevel l1} {renderLevel l2})"
  | .param n => n.toString
  | .mvar _ => "0"

partial def renderExpr (depth : Nat) : Expr → String
  | .bvar idx =>
    if idx < depth then s!"x{depth - 1 - idx}" else s!"_free_{idx}"
  | .sort lvl =>
    s!"(Sort {renderLevel lvl})"
  | .const name lvls =>
    if lvls.isEmpty then
      s!"@{name}"
    else
      let ls := ", ".intercalate (lvls.map renderLevel)
      s!"@{name}.\{{ls}}"
  | e@(.app _ _) =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let parts := (renderExpr depth fn) :: (args.toList.map (renderExpr depth))
    s!"({" ".intercalate parts})"
  | .lam _ bType body _ =>
    let varName := s!"x{depth}"
    s!"(fun ({varName} : {renderExpr depth bType}) => {renderExpr (depth + 1) body})"
  | .forallE _ bType body _ =>
    let varName := s!"x{depth}"
    s!"(∀ ({varName} : {renderExpr depth bType}), {renderExpr (depth + 1) body})"
  | .letE _ ty val body _ =>
    let varName := s!"x{depth}"
    s!"(let {varName} : {renderExpr depth ty} := {renderExpr depth val}; {renderExpr (depth + 1) body})"
  | _ => "_unsupported_"

def renderLevelParams (lparams : List Name) : String :=
  if lparams.isEmpty then ""
  else
    let ls := ", ".intercalate (lparams.map Name.toString)
    s!".\{{ls}}"

/-- Render an accepted declaration as standalone prelude-compatible Lean 4 code.
    For inductive types, parameters are emitted as leading binders on the inductive header
    and stripped from constructor types to match Lean's surface syntax. -/
partial def splitForalls (n : Nat) (depth : Nat) (e : Expr) : (List (String × String) × Expr) :=
  match n, e with
  | 0, _ => ([], e)
  | k + 1, .forallE _ bType body _ =>
    let vName := s!"x{depth}"
    let bStr := renderExpr depth bType
    let (rest, tail) := splitForalls k (depth + 1) body
    ((vName, bStr) :: rest, tail)
  | _, _ => ([], e)

def renderDeclToLean : DeclSpec → String
  | .define name lparams type value =>
    s!"noncomputable def {name}{renderLevelParams lparams} : {renderExpr 0 type} :=\n  {renderExpr 0 value}\n"
  | .prove name lparams type value =>
    s!"theorem {name}{renderLevelParams lparams} : {renderExpr 0 type} :=\n  {renderExpr 0 value}\n"
  | .inductive name lparams numParams type ctors =>
    let (paramBinders, resType) := splitForalls numParams 0 type
    let paramsStr := " ".intercalate (paramBinders.map fun (v, t) => s!"({v} : {t})")
    let headerParams := if paramsStr.isEmpty then "" else s!" {paramsStr}"
    let ctorLines := ctors.map fun c =>
      let (_, ctorBody) := splitForalls numParams 0 c.type
      let shortName := match c.name with
        | .str _ s => s
        | other => other.toString
      s!"  | {shortName} : {renderExpr numParams ctorBody}"
    let bodyStr := "\n".intercalate ctorLines
    s!"inductive {name}{renderLevelParams lparams}{headerParams} : {renderExpr numParams resType} where\n{bodyStr}\n"

end MathGenesisKernel
