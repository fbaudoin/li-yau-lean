# DirichletForms integration

The [upstream library](https://github.com/Yukaeru/dirichlet_form_lean_trial/tree/1af15f2b531d92aedd656300658bf097bbc2c473)
is a pinned Lake dependency. Build the [adapter](../../LiYau/FormResolvent.lean)
and the [recovery theorems](../../LiYau/FormRecovery.lean) with
`lake build LiYau.FormRecovery`. The main axiom audit includes both modules.

Both repositories use Lean 4.37.0-rc2. The upstream Mathlib commit is
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. The build uses LiYau's
`2496be756e832a232c402216f47759001af550f5` instead. The upstream Lean sources
compile without edits, with linter warnings. The upstream license is Apache 2.0.

## What transfers

Given `h : D.IsDirichlet` and completeness of the form domain F, the adapter
takes the range of the injective map j into real L² and transports the
bilinear form to that subspace. The graph-norm identity makes the map to
the new energy space a linear isometric equivalence. This transfers
closedness and both core density statements. The ambient L² norm alone
would give the wrong topology for the energy core.

* `h.variational_resolvent` proves existence and uniqueness in F for all
  positive α and all L² data f. It gives
  ℰ(u,v) + α⟨ju,jv⟩ = ⟨f,jv⟩ for every v in F.
* `h.asRegular` constructs a regular symmetric Dirichlet form.
  The original strong locality proof stays on the LiYau side.
* `h.normal_contraction` upgrades truncation to every scalar
  1-Lipschitz map fixing zero, preserving membership and decreasing energy.

The last two results use local compactness, second countability, a Borel
measurable space and a regular measure. These hypotheses enter through
the upstream normal-contraction theorem. The variational result avoids them.

## What LiYau proves separately

[FormRecovery](../../LiYau/FormRecovery.lean) proves convergence of the
scaled resolvents in the graph norm. [FormHeatEquation](../../LiYau/FormHeatEquation.lean)
establishes the evolution equation and [FormHeatWeak](../../LiYau/FormHeatWeak.lean)
gives the weak solution. For the construction of the heat kernel, see the
[library guide](../../docs/LIBRARY.md#constructing-the-heat-kernel).

Energy dominance is a standing hypothesis. The local domain, identification
of energy by integration of Γ and compactly supported lifts enter the
[intrinsic compatibility proof](../../LiYau/FormIntrinsicEnergy.lean).
