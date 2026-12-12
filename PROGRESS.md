# Li–Yau formalization | 12 December 2026

The sharp compact-space proof builds on local commit `04618ac` in
[fbaudoin/li-yau-lean](https://github.com/fbaudoin/li-yau-lean).
The current manuscript is `tex version/Li_Yau_formalized.tex`.

## Compact spaces

[CompactGap.lean](LiYau/CompactGap.lean) proves conservation of mass
(`GradientKernel.compact_mass`) and a positive L² spectral gap
(`GradientKernel.exists_spectralGap`) for compact spaces. For nonempty spaces
the proof takes the minimum of the time-one kernel and uses symmetry to
extend the exponential bound from [1, 2] to every positive time.
`TKernel.logp_floc_of_kernel` derives local form-domain membership by the
chain rule. Thus `TKernel.compact_abstract_a_of_short_time` proves
Proposition `prop:compact-abstract` (a) from the short-time inequality alone
within the compact `TKernel` interface.

[CompactSharp.lean](LiYau/CompactSharp.lean) completes both parts of
`prop:compact-abstract`. In `CDKernel.compact_abstract`, the least positive
eigenvalue of the negative strong L² generator is the greatest gradient
decay rate. The proof works with `A, Λ ≥ 0`, `δ > 0`, `t₀ > 0` on nontrivial
compact spaces within the existing interface. The exceptional set can
depend on the time and the form-domain function.

- [CompactNorm.lean](LiYau/CompactNorm.lean) uses Arzelà–Ascoli to maximize
  the time-one L² contraction ratio on mean-zero data.
- [CompactSpectrum.lean](LiYau/CompactSpectrum.lean) proves positivity,
  all-time sharp decay and the pointwise heat eigenfunction identity.
- [CompactGenerator.lean](LiYau/CompactGenerator.lean) proves minimality among
  positive generator eigenvalues using the strong L² right derivative.
  `GradientKernel.compact_spectral_theorem` in CompactSharp includes the
  exact operator norm in `eq:spectral-gap` for every nonnegative time.
- CompactSharp derives form-domain membership and positive energy, then
  applies the two bounds from [CompactPositiveRate.lean](LiYau/CompactPositiveRate.lean).
  No spectral or eigenfunction hypothesis remains in the final proposition.

## Positive weak solutions

[WeakRepresentation.lean](LiYau/WeakRepresentation.lean) proves
`LinkKernel.weak_representation` and `weak_representation_forever` for
`eq:representation` in Step 1 of `prop:positive`. One nonzero regular measure
works for every time, including on the entire positive time axis. Theorems
`positive_LY_strip` and `positive_LY_forever` give the continuous version,
continuous time derivative and Li–Yau estimate. `stripRep` constructs the
previously assumed `PosSolRep` for this class.

These results use the existing `LinkKernel` and `WeakSolData` interfaces,
including local versions and time mollification, on nonempty proper second-countable
geodesic spaces with the Borel σ-algebra. They require A, δ > 0 and Λ ≥ 0.
`OnStrip` imposes local weakness on all translated interior cylinders.

- WeakVersion glues local representatives and handles time translation.
- WeakComparison, WeakGrowth, WeakBarrier and WeakTail prove the comparison
  and growth estimates used in `LinkKernel.weak_evolution` in WeakEvolution.
- InitialTrace and PositiveTrace construct the initial measure and recover the
  noncompact heat-kernel tests without a total mass bound.

## Weak solutions from the integrated equation

The new `LiYau.FormData` development starts from the inclusion into L² and
the bilinear form. It proves the following results independently of the
abstract solution predicates.

- [FormWeak](LiYau/FormWeak.lean) and [FormIdentity](LiYau/FormIdentity.lean)
  give the local L²(J;F) formulation and the integrated equation for every
  lift. Strong locality justifies changing the lift.
- [FormLinear](LiYau/FormLinear.lean) and [FormDirichlet](LiYau/FormDirichlet.lean)
  prove a.e. invariance for measurable versions, linearity and the constant
  solution property using core approximation and Markov truncation.
- [FormMollify](LiYau/FormMollify.lean) proves the slice equation and its
  converse for smooth lifts. FormApprox, FormRealize and FormRegularize
  connect the form-valued and scalar convolutions by Fubini.
- [FormInterior](LiYau/FormInterior.lean) proves `Weak.approximants` for
  solutions admitting a continuous version. One sequence works on all
  interior boxes. Each time derivative has a smooth local form-domain lift.

[FormStrip](LiYau/FormStrip.lean) proves the translated cylinder property
directly. The bridge to the previous representation and Li–Yau results
still takes `W : SolClass.WeakSolData G.S` and `W.Weak = D.Cylinder`.
No instance of that interface is constructed from a bare Dirichlet form.

## Resuming on another computer

For a first checkout with GitHub access and Elan installed, run

```sh
git clone https://github.com/fbaudoin/li-yau-lean.git
cd li-yau-lean
lake exe cache get
lake build LiYau LiYau.Axioms
```

Open the cloned folder in Codex and read [AGENTS.md](AGENTS.md).
The original university checkout has no GitHub remote. Use a fresh clone for
synchronized work there as well, preserving the original checkout and its local history.
Before switching computers, commit and push the intended changes. On the other
computer, check for local edits before running `git pull --ff-only` on a clean tracking branch.

## Verified status

On the cloud Linux checkout, `lake build LiYau LiYau.Axioms` succeeded with Lean
`v4.37.0-rc2`. All 396 entries in [the audit](LiYau/Axioms.lean) reported only
`propext`, `Classical.choice` and `Quot.sound`. The audit checks logical dependencies.
Analytic hypotheses passed as arguments or structure fields remain assumptions.

The abstract results of Sections 2–6 include Theorems A–D, the bounded time
change result, the sharp compact-space proposition and the positive weak-solution proposition.
See the [theorem table](README.md#main-theorems-lean-against-the-paper) for the
precise variants. The one-point model in [Model.lean](LiYau/Model.lean) checks
compatibility of the interfaces. It does not instantiate the nontrivial-space results.

## Open work

- Theorem E, the examples in Sections 7–8, Appendix A and the derivation of the
  analytic interfaces from Dirichlet form theory remain outside the verified scope.

## Possible next proof

Prove bounded multiplication by compactly supported Lipschitz cutoffs
in the graph norm from the energy product estimate. Apply
`FormData.SmoothLift.cutoff` to `Weak.approximants` to obtain the cutoff
clause of `def:regular-solution` for those functions. To build the full
`WeakSolData` instance, also establish continuous positive versions under
PHI, identify the regular solution predicate and prove the joint
measurability and local L¹ convergence required for Γ(log u).
