import Lean

namespace MathGenesisKernel

open Lean

structure AuditResult where
  ok : Bool
  error : Option String := none
  usedAxioms : Array Name := #[]
  usedConstants : Array Name := #[]
  deriving Inhabited

/-- Recursively collect all transitive constants and axioms referenced by `rootName`
    within the isolated target `Environment`. -/
partial def collectDepsAux (env : Environment) (n : Name)
    (visited : NameSet) (axioms : NameSet) (unsafeFound : Array Name) :
    (NameSet × NameSet × Array Name) :=
  if visited.contains n then
    (visited, axioms, unsafeFound)
  else
    let visited := visited.insert n
    match env.find? n with
    | none => (visited, axioms, unsafeFound)
    | some cinfo =>
      let axioms := match cinfo with
        | .axiomInfo _ => axioms.insert n
        | _ => axioms
      let unsafeFound := if cinfo.isUnsafe then unsafeFound.push n else unsafeFound
      let directConsts :=
        let fromType := cinfo.type.getUsedConstants
        let fromVal := match cinfo.value? with
          | some v => v.getUsedConstants
          | none => #[]
        fromType ++ fromVal
      directConsts.foldl (fun (v, a, u) dep => collectDepsAux env dep v a u) (visited, axioms, unsafeFound)

def isForbiddenPrefix (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Init." || s.startsWith "Std." || s.startsWith "Lean." ||
  s.startsWith "Mathlib." || s == "sorryAx" || s == "Nat" || s == "Eq" ||
  s == "True" || s == "False" || s == "And" || s == "Or" || s == "Not" || s == "Exists"

/-- Audit a declaration after kernel acceptance.
    Verifies:
    1. No `sorryAx` or unapproved axioms are used transitively.
    2. No unsafe/partial definitions are referenced.
    3. Every referenced constant is in `allowedConstants` (foundation + committed + self-generated). -/
def auditDeclaration (env : Environment) (rootName : Name)
    (allowedAxioms : NameSet) (allowedConstants : NameSet) : AuditResult :=
  let (visited, axioms, unsafeFound) := collectDepsAux env rootName {} {} #[]
  let axiomArr := axioms.toArray
  let constArr := visited.toArray
  if !unsafeFound.isEmpty then
    { ok := false
      error := some s!"Audit failed: unsafe declaration(s) referenced: {unsafeFound.map Name.toString}"
      usedAxioms := axiomArr
      usedConstants := constArr }
  else
    let badAxioms := axiomArr.filter fun ax => !allowedAxioms.contains ax
    if !badAxioms.isEmpty then
      { ok := false
        error := some s!"Audit failed: unapproved axiom(s) used: {badAxioms.map Name.toString}"
        usedAxioms := axiomArr
        usedConstants := constArr }
    else
      let badConsts := constArr.filter fun c =>
        isForbiddenPrefix c || !allowedConstants.contains c
      if !badConsts.isEmpty then
        { ok := false
          error := some s!"Audit failed: disallowed constant(s) referenced: {badConsts.map Name.toString}"
          usedAxioms := axiomArr
          usedConstants := constArr }
      else
        { ok := true
          usedAxioms := axiomArr
          usedConstants := constArr }

end MathGenesisKernel
