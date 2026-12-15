import LiYau

/-! Compare the named statements of two builds via tools/audit.py --trust-zero.
Generated proof helpers can change with asynchronous elaboration. Record the
universe parameters and type of each named result independently of proof bodies.
Number subexpressions in postorder to preserve sharing without expanding large
terms. The format is only intended for comparison within one pinned toolchain. -/

open Lean
namespace StatementAudit

abbrev Nodes := ExprStructMap Nat × Array String

partial def encodeType (e : Expr) : StateM Nodes Nat := do
  if let some i := (← get).1[(⟨e⟩ : ExprStructEq)]? then return i
  let row ← match e with
    | .app f a => pure s!"app {← encodeType f} {← encodeType a}"
    | .forallE n t b bi => pure s!"forall {n} {← encodeType t} {← encodeType b} {repr bi}"
    | .lam n t b bi => pure s!"lam {n} {← encodeType t} {← encodeType b} {repr bi}"
    | .letE n t v b b' => pure s!"let {n} {← encodeType t} {← encodeType v} {← encodeType b} {b'}"
    | .proj n i x => pure s!"proj {n} {i} {← encodeType x}"
    | .mdata md x => pure s!"md {repr md} {← encodeType x}"
    | .const n ls => pure s!"const {n} {ls}"
    | .bvar i => pure s!"bvar {i}"
    | .sort l => pure s!"sort {l}"
    | other => pure s!"{repr other}"
  let i := (← get).2.size
  modify fun (m, arr) => (m.insert ⟨e⟩ i, arr.push row)
  return i

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let full := env.header.moduleNames.contains `LiYau
  let audit ← IO.FS.readFile "LiYau/Axioms.lean"
  let mut count : Nat := 0
  let some path ← IO.getEnv "LIYAU_STATEMENTS" |
    throwError "Run via python3 tools/audit.py --trust-zero"
  let out ← IO.FS.Handle.mk path .write
  let marker : String := "#print axioms "
  for line in audit.splitOn "\n" do
    if line.startsWith marker then
      let n := (line.drop marker.length).toString.trimAscii.toString.toName
      -- Focused builds omit named results outside the selected import closure.
      if !full && !env.contains n then continue
      let some ci := env.find? n | throwError "Missing declaration {n}"
      let (id,(_,rows)) := (encodeType ci.type).run ({},#[])
      out.putStrLn s!"@{n} {ci.levelParams} {id}"
      out.putStrLn (String.intercalate "\n" rows.toList)
      count := count + 1
  if count == 0 then throwError "No named statements"
  out.flush
  logInfo m!"Recorded {count} named statements"

end StatementAudit
