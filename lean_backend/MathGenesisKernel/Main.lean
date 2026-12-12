import Lean
import MathGenesisKernel.Ast
import MathGenesisKernel.Audit
import MathGenesisKernel.Validator

open Lean
open MathGenesisKernel

def nameArrayToJson (arr : Array Name) : Json :=
  Json.arr (arr.map fun n => Json.str n.toString)

def checkRespToJson (r : CheckDeclResponse) : Json :=
  Json.mkObj [
    ("ok", Json.bool r.ok),
    ("committed", Json.bool r.committed),
    ("error", match r.error with | some e => Json.str e | none => Json.null),
    ("used_axioms", nameArrayToJson r.usedAxioms),
    ("used_constants", nameArrayToJson r.usedConstants),
    ("generated_names", nameArrayToJson r.generatedNames),
    ("check_time_ms", match JsonNumber.fromFloat? r.checkTimeMs with | .inr n => Json.num n | .inl _ => Json.num 0)
  ]

def errJson (msg : String) : Json :=
  Json.mkObj [("ok", Json.bool false), ("error", Json.str msg)]

def handleRequest (stOpt : Option KernelState) (req : Json) : IO (Json × Option KernelState × Bool) := do
  let cmd ← match req.getObjValAs? String "cmd" with
    | .ok c => pure c
    | .error e => return (errJson s!"Missing or invalid 'cmd': {e}", stOpt, false)
  match cmd with
  | "ping" =>
    return (Json.mkObj [("ok", Json.bool true), ("pong", Json.bool true)], stOpt, false)
  | "quit" =>
    return (Json.mkObj [("ok", Json.bool true), ("bye", Json.bool true)], stOpt, true)
  | "init" =>
    let foundation ← match req.getObjValAs? String "foundation" with
      | .ok f => pure f
      | .error e => return (errJson s!"Missing 'foundation': {e}", stOpt, false)
    let classicalAxioms ← match req.getObjVal? "classical_axioms" with
      | .ok (.arr arr) =>
        match arr.toList.mapM (fun j => j.getStr?.map parseNameStr) with
        | .ok xs => pure xs
        | .error e => return (errJson s!"Invalid classical_axioms: {e}", stOpt, false)
      | .ok _ => return (errJson "classical_axioms must be an array", stOpt, false)
      | .error _ => pure []
    match ← initKernelState foundation classicalAxioms with
    | .error e => return (errJson e, stOpt, false)
    | .ok st =>
      let resp := Json.mkObj [
        ("ok", Json.bool true),
        ("foundation", Json.str st.foundation),
        ("num_constants", Json.num st.allowedConstants.size),
        ("allowed_axioms", nameArrayToJson st.allowedAxioms.toArray)
      ]
      return (resp, some st, false)
  | _ =>
    let some st := stOpt
      | return (errJson "Kernel not initialized. Call 'init' first.", stOpt, false)
    match cmd with
    | "check_decl" =>
      let declJson ← match req.getObjVal? "decl" with
        | .ok d => pure d
        | .error e => return (errJson s!"Missing 'decl': {e}", some st, false)
      let commit := match req.getObjValAs? Bool "commit" with
        | .ok b => b
        | .error _ => false
      match parseDeclSpec declJson with
      | .error e => return (errJson e, some st, false)
      | .ok spec =>
        let (resp, st') ← checkDecl st spec commit
        return (checkRespToJson resp, some st', false)
    | "check_batch" =>
      let declsArr ← match req.getObjVal? "decls" with
        | .ok (.arr a) => pure a
        | _ => return (errJson "Missing or invalid 'decls' array", some st, false)
      let mut results : Array Json := #[]
      for dj in declsArr do
        match parseDeclSpec dj with
        | .error e => results := results.push (errJson e)
        | .ok spec =>
          let (resp, _) ← checkDecl st spec false
          results := results.push (checkRespToJson resp)
      return (Json.mkObj [("ok", Json.bool true), ("results", Json.arr results)], some st, false)
    | "check_conjecture" =>
      let lparams ← match parseLevelParams req with
        | .ok ls => pure ls
        | .error e => return (errJson e, some st, false)
      let typeExpr ← match req.getObjVal? "type" >>= parseExpr with
        | .ok e => pure e
        | .error e => return (errJson e, some st, false)
      let (ok, errOpt, ms) ← checkConjecture st lparams typeExpr
      let resp := Json.mkObj [
        ("ok", Json.bool ok),
        ("error", match errOpt with | some e => Json.str e | none => Json.null),
        ("check_time_ms", match JsonNumber.fromFloat? ms with | .inr n => Json.num n | .inl _ => Json.num 0)
      ]
      return (resp, some st, false)
    | "is_def_eq" =>
      let lhs ← match req.getObjVal? "lhs" >>= parseExpr with
        | .ok e => pure e
        | .error e => return (errJson e, some st, false)
      let rhs ← match req.getObjVal? "rhs" >>= parseExpr with
        | .ok e => pure e
        | .error e => return (errJson e, some st, false)
      let (eq, errOpt, ms) ← checkDefEq st lhs rhs
      let resp := Json.mkObj [
        ("ok", Json.bool errOpt.isNone),
        ("is_def_eq", Json.bool eq),
        ("error", match errOpt with | some e => Json.str e | none => Json.null),
        ("check_time_ms", match JsonNumber.fromFloat? ms with | .inr n => Json.num n | .inl _ => Json.num 0)
      ]
      return (resp, some st, false)
    | "snapshot" =>
      let snapId ← match req.getObjValAs? String "id" with
        | .ok s => pure s
        | .error e => return (errJson s!"Missing 'id': {e}", some st, false)
      let snaps := st.snapshots.insert snapId (st.env, st.allowedConstants, st.committedDecls)
      return (Json.mkObj [("ok", Json.bool true), ("id", Json.str snapId)], some { st with snapshots := snaps }, false)
    | "restore" =>
      let snapId ← match req.getObjValAs? String "id" with
        | .ok s => pure s
        | .error e => return (errJson s!"Missing 'id': {e}", some st, false)
      match st.snapshots.get? snapId with
      | none => return (errJson s!"Snapshot not found: {snapId}", some st, false)
      | some (env', allowed', decls') =>
        let st' := { st with env := env', allowedConstants := allowed', committedDecls := decls' }
        return (Json.mkObj [("ok", Json.bool true), ("id", Json.str snapId)], some st', false)
    | "list_constants" =>
      return (Json.mkObj [
        ("ok", Json.bool true),
        ("constants", nameArrayToJson st.allowedConstants.toArray)
      ], some st, false)
    | "export_lean" =>
      let code := exportLeanSource st
      return (Json.mkObj [("ok", Json.bool true), ("source", Json.str code)], some st, false)
    | other =>
      return (errJson s!"Unknown command: {other}", some st, false)

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (stOpt : Option KernelState) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trim
  if trimmed.isEmpty then
    loop stdin stdout stOpt
  else
    let (resp, stNext, shouldQuit) ←
      match Json.parse trimmed with
      | .error e => pure (errJson s!"JSON parse error: {e}", stOpt, false)
      | .ok j => handleRequest stOpt j
    stdout.putStrLn resp.compress
    stdout.flush
    if shouldQuit then
      return ()
    else
      loop stdin stdout stNext

def main (args : List String) : IO Unit := do
  let sysroot ← Lean.findSysroot
  let extraPaths : List System.FilePath := args.map System.FilePath.mk
  Lean.initSearchPath sysroot extraPaths
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout none
