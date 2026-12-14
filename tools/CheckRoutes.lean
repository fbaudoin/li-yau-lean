import LiYau

/-! Reject a regression to the legacy kernel interfaces in the release theorems.
We traverse project constants in both statement and proof, including helpers.
The project may still import a file that also contains a legacy result. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let required : Array Name := #[
    `LiYau.Main.A_conservative,
    `LiYau.Main.A_volume,
    `LiYau.Main.A_entropy,
    `LiYau.Main.A_gaussian,
    `LiYau.Main.A_poincare,
    `LiYau.Main.B_kernel,
    `LiYau.Main.B_domain,
    `LiYau.Main.C,
    `LiYau.Main.D,
    `LiYau.Main.C_strip,
    `LiYau.Main.C_forever,
    `LiYau.Main.E,
    `LiYau.Main.A_limsup,
    `LiYau.Main.C_essential,
    `LiYau.Main.D_regular,
    `LiYau.Main.D_essential,
    `LiYau.Main.D_weak,
    `LiYau.Main.E_carnot]
  let mut pending : Array Name := #[
    `LiYau.FormData.IsDirichlet.Kernel.wbe_weak_local_LY,
    `LiYau.FormData.IsDirichlet.Kernel.positive_trace,
    `LiYau.FormData.IsDirichlet.Kernel.compact_abstract,
    `LiYau.Weight.bounded_time_change,
    `LiYau.Book.threePageTest]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`LiYau).isPrefixOf mod then
      for ci in data.constants do
        project := project.insert ci.name
        if mod == `LiYau.MainTheorems && ci.isTheorem then
          pending := pending.push ci.name
  for n in required do
    unless pending.contains n do throwError "Missing main theorem {n}"
  let blocked := [`LiYau.IIKernel, `LiYau.IICKernel, `LiYau.LinkKernel,
      `LiYau.PosSolRep, `LiYau.SolClass.WeakSolData]
  -- FormSolClass proves AcceptsRegular for its own solutionClass. Forbid
  -- assuming it in a statement. Forbid LinkKernel throughout the proof.
  for statementsOnly in [true, false] do
    let mut seen : NameSet := {}
    let mut stack := pending
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      if blocked.contains n || (statementsOnly && n == `LiYau.FormData.AcceptsRegular) then
        throwError "Release proofs use legacy interface {n}"
      let some ci := env.find? n | throwError "Missing declaration {n}"
      let deps := if statementsOnly then ci.type.getUsedConstantsAsSet else ci.getUsedConstantsAsSet
      for dep in deps do
        if project.contains dep then stack := stack.push dep
    let part := if statementsOnly then "statement" else "statement and proof"
    logInfo m!"Checked {part} dependencies across {seen.toList.length} project declarations"
