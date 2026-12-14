# Li–Yau formalization · 14 December 2026

This review starts from [9f88cc4](https://github.com/fbaudoin/li-yau-lean/commit/9f88cc4997aaec56fad9b17e541c1ab0a55cbfbb).
The [earlier development notes](docs/history/through-9f88cc4.md) record the history of the proofs.

## What to read

Compare [the manuscript](tex%20version/Li_Yau_formalized.tex) with
[MainTheorems](LiYau/MainTheorems.lean) and the [theorem table](README.md#main-theorems-lean-against-the-paper).
A and B use the complete intrinsic form, its heat kernel and the stated Li–Yau estimate.
C and D compare conditions uniformly over a set of radii. C also gives a single
representative for positive weak solutions on the infinite strip. E uses a
bracket-generating family and polynomial growth. Its Carnot case gives a
dimension-only constant.

[ThreePageTest](LiYau/ThreePageTest.lean) specializes the equivalences to three
Euclidean half-planes glued at their boundary. The explicit estimate with
(A, Λ, δ) = (10, 0, 4) yields all five other conditions of C and all three
conditions of D at every radius.

## Interface changes

The default for both `IIKernel` and `IICKernel` is now `.borel`. When migrating
existing proofs, provide measurability for a replacement representative and
openness for local form membership. The historical one-point model explicitly
selects `.unrestricted`.

[PoissonCompatibility](LiYau/PoissonCompatibility.lean) proves two separate
obstructions on any nontrivial geodesic Borel metric space. The unrestricted
extension law forces every real function to be measurable. Even with the
new default, a `LinkKernel` cannot accept **all** regular solutions via
`FormData.AcceptsRegular`. Both contradictions use the empty open set.
Use the intrinsic form results above for the manuscript. The interval
realizes the new default via `Interval.partIICKernel`.

## Verification

Run `lake exe cache get`, then `python3 tools/audit.py`. The latter builds
both Lake targets, checks the named results and the full library for unexpected
axioms, and checks proof dependencies with [CheckRoutes](tools/CheckRoutes.lean).
The optional flags `--trust-zero` and `--replay` run the two longer checks.
The [workflow](.github/workflows/lean.yml) retains logs as artifacts.

## Next mathematical question

For generalized curvature-dimension bounds in higher dimension with κ > 0
on a noncompact space, can the two standing heat assumptions be derived
without an extra growth or overlap condition? By [analytic_iff_bumps](LiYau/SymbolExhaustion.lean)
it suffices to construct `∃ B, A.Bumps s B`. An alternative target is
`∃ T > 0, A.WindowTests Z μ p ρ T` for
[window_analytic](LiYau/SymbolWindowTests.lean). Check the one-dimensional
argument in [SymbolLineAnalytic](LiYau/SymbolLineAnalytic.lean) against
the sufficient criterion in [SymbolBandConsequences](LiYau/SymbolBandConsequences.lean).
This would strengthen the generalized CD application. The current proof retains
the standing assumptions where no sufficient criterion is available.
