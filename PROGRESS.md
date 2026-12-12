# Li–Yau formalization | 12 December 2026

The last verified Lean sources are in GitHub commit `93ccb7f` on
[fbaudoin/li-yau-lean](https://github.com/fbaudoin/li-yau-lean).
No proof was left mid-edit. The current manuscript is
`tex version/Li_Yau_formalized.tex`. The README still lists earlier filenames.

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

On the university Mac, `lake build LiYau LiYau.Axioms` succeeded with Lean
`v4.37.0-rc2`. All 319 entries in [the audit](LiYau/Axioms.lean) reported only
`propext`, `Classical.choice` and `Quot.sound`. The audit checks logical dependencies.
Analytic hypotheses passed as arguments or structure fields remain assumptions.

The abstract results of Sections 2–6 include Theorems A–D, the bounded time
change result, and conditional results for positive solutions and compact spaces.
See the [theorem table](README.md#main-theorems-lean-against-the-paper) for the
precise variants. The one-point model in [Model.lean](LiYau/Model.lean) checks
compatibility of the interfaces. It does not instantiate the nontrivial-space results.

## Open work

- [CompactDecay.lean](LiYau/CompactDecay.lean) assumes a positive spectral gap in
  `TKernel.compact_abstract_a_spectral`. Existence of the gap and optimality of
  the first eigenvalue remain open in this formalization.
- [PositiveWeak.lean](LiYau/PositiveWeak.lean) derives the estimate from
  `PosSolRep.rep`. The representation of positive weak solutions by an initial
  measure is an external input.
- Theorem E, the examples in Sections 7–8, Appendix A and the derivation of the
  analytic interfaces from Dirichlet form theory remain outside the verified scope.

## Suggested next proof

No further target has been selected. A self-contained next step would be to derive
`GradientKernel.SpectralGap` for some positive rate on a compact space. First prove
that a uniform positive lower bound for the conservative symmetric kernel at one
fixed time gives strict contraction on mean-zero L². Then use symmetry and the
semigroup identity at dyadic subdivisions to recover the exponential estimate
at every positive time with prefactor one. Check the integrability hypotheses
against the definition in CompactDecay.lean before using the result.
