import LiYau

/-!
Run `lake env lean tools/CheckAxioms.lean` after building LiYau.
Check all constants in the imported LiYau modules, including generated declarations.
This complements the named checks in LiYau/Axioms.lean. It does not check the
mathematical assumptions in a theorem statement.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut theorems : Nat := 0
  let mut unexpected : Nat := 0
  let mut modules : Nat := 0
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`LiYau).isPrefixOf mod do continue
    modules := modules + 1
    for ci in data.constants do
      total := total + 1
      if ci.isTheorem then theorems := theorems + 1
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do
          unexpected := unexpected + 1
          if unexpected ≤ 20 then
            logError m!"{ci.name} in {mod} depends on {ax}"
  if theorems == 0 then throwError "No LiYau theorems were checked"
  logInfo m!"Checked {total} constants including {theorems} theorems in {modules} LiYau modules"
  if unexpected > 0 then throwError "Found {unexpected} unexpected axiom dependencies"
