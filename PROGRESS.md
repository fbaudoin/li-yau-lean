# Li–Yau formalization | 12 December 2026

This session started from `4bac187` on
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

[CompactPositiveRate.lean](LiYau/CompactPositiveRate.lean) proves (b) for
some positive exponent in `CDKernel.compact_abstract_b_positive_rate`.
The same constant and exponent work for all positive times and all form-domain
functions, with the exceptional set allowed to depend on both. The companion
`CDKernel.compact_abstract_b_spectral` accepts any given positive L² gap.
`CDKernel.gradient_rate_le_eigenvalue` proves that any such gradient rate
is at most the eigenvalue of any positive-energy form-domain eigenfunction
satisfying the semigroup identity pointwise. It uses L² contraction on
`√Γ(f)` and the homogeneity of energy. No eigenfunction is assumed for
the existence result.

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
`v4.37.0-rc2`. All 326 entries in [the audit](LiYau/Axioms.lean) reported only
`propext`, `Classical.choice` and `Quot.sound`. The audit checks logical dependencies.
Analytic hypotheses passed as arguments or structure fields remain assumptions.

The abstract results of Sections 2–6 include Theorems A–D, the bounded time
change result, and conditional results for positive solutions and compact spaces.
See the [theorem table](README.md#main-theorems-lean-against-the-paper) for the
precise variants. The one-point model in [Model.lean](LiYau/Model.lean) checks
compatibility of the interfaces. It does not instantiate the nontrivial-space results.

## Open work

- For `prop:compact-abstract` (b), the sharp operator norm identity
  `eq:spectral-gap`, identification of the first positive eigenvalue and
  optimality in `eq:compact-decay` remain open.
- [PositiveWeak.lean](LiYau/PositiveWeak.lean) derives the estimate from
  `PosSolRep.rep`. The representation of positive weak solutions by an initial
  measure is an external input.
- Theorem E, the examples in Sections 7–8, Appendix A and the derivation of the
  analytic interfaces from Dirichlet form theory remain outside the verified scope.

## Suggested next proof

On a nontrivial compact space, realize the time-one operator on mean-zero
L² and prove compactness using the continuous kernel. Obtain a maximizing
eigenfunction and prove that its continuous representative satisfies the
semigroup eigenfunction identity for every positive time. To apply
`gradient_rate_le_eigenvalue`, also show form-domain membership and positive
energy. To apply `compact_abstract_b_spectral`, prove the matching L² gap.
