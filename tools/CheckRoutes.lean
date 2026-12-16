import LiYau.Paper

/-! Reject a regression to the legacy kernel interfaces in the release theorems.
We traverse project constants in both statement and proof, including helpers.
The project may still import a file that also contains a legacy result. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  unless env.header.moduleNames.contains `LiYau.Main do throwError "Missing LiYau.Main"
  -- The focused main audit checks all required names and any additional
  -- indexed declarations present. The paper and full audits require all 28.
  let mainOnly := !env.header.moduleNames.contains `LiYau.Paper
  let mut project : NameSet := {}
  let required : Array Name := #[
    `LiYau.Main.one_le_delta_of_short_time,
    `LiYau.Main.one_le_delta,
    `LiYau.Main.subsingleton_of_delta_lt_one,
    `LiYau.Main.B_kernel_with_domain,
    `LiYau.Main.B_semigroup_with_domain,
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
    `LiYau.Main.E_carnot,
    `LiYau.Main.CD_family,
    `LiYau.Main.hub_costs]
  -- The TeX labels are checked against docs/MANUSCRIPT.md by docs/check_index.py.
  let primary : Array Name := #[
    `LiYau.Main.A_volume, -- thm:geometry
    `LiYau.Main.B_semigroup_with_domain, -- thm:main-semigroup-gradient
    `LiYau.Main.C, -- thm:elliptic-LY
    `LiYau.Main.D, -- thm:local-characterizations
    `LiYau.Main.E, -- thm:intro-Li
    `LiYau.HeatKernelSpace.LY_iff_kernel_harnack, -- cor:kernel-Harnack
    `LiYau.TKernel.smoothing, -- cor:SD-LY
    `LiYau.GradientKernel.moment, -- prop:ana-moment
    `LiYau.FormData.IsDirichlet.Kernel.score_bound, -- cor:score
    `LiYau.Main.C_strip, -- prop:positive
    `LiYau.FormData.IsDirichlet.Kernel.compact_abstract, -- prop:compact-abstract
    `LiYau.FormData.IsDirichlet.compact_mechanism, -- prop:local-mechanism
    `LiYau.Main.hub_costs, -- prop:hub-LY
    `LiYau.FormData.IsDirichlet.Kernel.wbe_poincare, -- prop:semigroup-PI
    `LiYau.FormData.IsDirichlet.Kernel.wbe_poisson_ae, -- prop:smoothing-poisson
    `LiYau.FormData.IsDirichlet.Kernel.elliptic_to_wbe, -- prop:local-poisson
    `LiYau.Weight.bounded_time_change, -- cor:bounded-time-change
    `LiYau.DiffusionSymbol.intrinsic, -- prop:intrinsic-id
    `LiYau.DiffusionSymbol.cd_li_yau, -- cor:BG-LY
    `LiYau.DiffusionSymbol.cd_poincare, -- cor:BG-Poincare
    `LiYau.VectorForm.SmoothDensity.local_hormander, -- prop:Hormander-local-LY
    `LiYau.VectorForm.SmoothDensity.compact_hormander, -- thm:compact-LY
    `LiYau.VectorForm.weighted_all, -- prop:homogeneous-LY
    `LiYau.Horizontal.Hormander.characterization, -- thm:Lie-groups
    `LiYau.Horizontal.Stratification.local_cylinder, -- prop:Carnot-LY
    `LiYau.Horizontal.Hormander.gradient, -- cor:poly-gradient
    `LiYau.Tree.Atlas.li_yau, -- thm:tree-linear
    `LiYau.Book.euclidean_books, -- prop:euclidean-books
  ]
  -- Compare the links with Lean's own locations, including the defining
  -- module. Several declarations have the same unqualified name.
  let primary := if mainOnly then primary.filter env.contains else primary
  let index ← IO.FS.readFile "docs/MANUSCRIPT.md"
  for n in primary do
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    let some decl ← findDeclarationRanges? n | throwError "No source location for {n}"
    let path := env.header.moduleNames[idx.toNat]!.toString.replace "." "/"
    let short := n.replacePrefix `LiYau .anonymous
    let link := s!"[`{short}`](../{path}.lean#L{decl.selectionRange.pos.line})"
    unless index.contains link do throwError "Expected manuscript link {link}"
  logInfo m!"Verified {primary.size} manuscript links against Lean source locations"
  -- Additional results used in the comparison.
  let mut pending := primary ++ #[
    `LiYau.FormData.IsDirichlet.harmonic_log_local,
    `LiYau.FormData.IsDirichlet.HasCY.bound,
    `LiYau.FormData.IsDirichlet.HasCY.mono,
    `LiYau.FormData.IsDirichlet.Kernel.hasCY_iff_bound,
    `LiYau.TKernel.grad_rep_cpt,
    `LiYau.TKernel.grad_rep,
    `LiYau.local_mechanism,
    `LiYau.annulusCost,
    `LiYau.gauss_vol_cost,
    `LiYau.TKernel.iv_to_wBE_cost,
    `LiYau.temporal_on_cylinder,
    `LiYau.local_mechanism_compact,
    `LiYau.FormData.RegularOn.shift,
    `LiYau.Book.sample_bound,
    `LiYau.Book.sample_optimal,
    `LiYau.Book.sample_uniform,
    `LiYau.ScaleTest.joint,
    `LiYau.FormData.IsDirichlet.Kernel.wbe_weak_local_LY,
    `LiYau.FormData.IsDirichlet.Kernel.positive_trace,
    `LiYau.Book.threePageTest,
    `LiYau.FormData.IsDirichlet.Kernel.kernel_gradient_version,
    `LiYau.FormData.IsDirichlet.Kernel.slope_version,
    `LiYau.parametric_L2_version,
    `LiYau.FormData.stationary_positive,
    `LiYau.VectorForm.SmoothDensity.local_weak_hormander,
    `LiYau.Tree.Atlas.all_radii]
  if mainOnly then pending := pending.filter env.contains
  let mut main : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`LiYau).isPrefixOf mod then
      for ci in data.constants do
        project := project.insert ci.name
        if (mod == `LiYau.MainTheorems || mod == `LiYau.AcrossSpaces) &&
            (`LiYau.Main).isPrefixOf ci.name && ci.isTheorem then
          main := main.insert ci.name
          pending := pending.push ci.name
  for n in required do
    unless main.contains n do throwError "Missing main theorem {n}"
  logInfo m!"Verified {required.size} required main statements"
  for n in pending do
    unless project.contains n do throwError "Missing project declaration {n}"
  let blocked := [`LiYau.IIKernel, `LiYau.IICKernel, `LiYau.LinkKernel,
      `LiYau.PosSolRep, `LiYau.SolClass.WeakSolData]
  -- Form/SolClass.lean proves AcceptsRegular for its own solutionClass. Forbid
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
