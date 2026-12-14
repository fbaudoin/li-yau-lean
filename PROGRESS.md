# Li–Yau formalization · 14 December 2026

The [manuscript audit](docs/MANUSCRIPT.md) compares A–E clause by clause and
indexes all 28 theorem, proposition and corollary statements in the reference TeX.
The [proof blueprint](docs/BLUEPRINT.md) traces the implications and constants.
Use the [release notes](docs/RELEASE.md) to reproduce the checks.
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

## Publication candidate

[91c7fca](https://github.com/fbaudoin/li-yau-lean/commit/91c7fcadc726dd0ae3a4f379e7de7ad0108bb520)
adds five statements to the previous 13. A_limsup gives the entropy bound.
C_essential and D_essential express bounds on a.e. representatives.
D_regular proves equivalence of the smooth patch and cutoff definitions.
D_weak supplies the same constants for regular solutions and the weak extension.
[ThreePages.lean](docs/ThreePages.lean) exercises the new public statements.
All 4,972 previously audited names remain. Comparing their encoded types found
only two binder name changes, including the compatibility alias described
in the release notes.

## Previous verification at 0bdbde6

The [Lean sources at fc7619f](https://github.com/fbaudoin/li-yau-lean/commit/fc7619f955dcad398d73ac95778533abd36f69b2)
were unchanged through the [audit tooling at 8541432](https://github.com/fbaudoin/li-yau-lean/commit/854143238e383ef595efc860921cec02b5a0c9fd).
Lean 4.37.0-rc2 and all ten dependency checkouts matched the pinned versions.
The following checks passed locally on 14 December 2026.

| Check | Result |
|---|---|
| `lake build LiYau LiYau.Axioms` | 22,465 jobs. A second checkout rebuilt all project modules with the same pinned dependencies. |
| `python3 tools/audit.py` | 4,972 named checks, four axiom-free. The library check covered 19,671 constants in 2,007 modules. Only `propext`, `Classical.choice` and `Quot.sound` appeared. |
| Proof dependencies | Checked the 13 A–E statements and five related results across 5,308 declarations. Adding either incompatibility theorem to the checked set triggered the guard. |
| Trust-zero rebuild | All 2,009 project sources, including the smoke test and named audit, compiled with asynchronous elaboration disabled. All 4,972 statement encodings matched the Lake build. |
| Kernel replay | Both Lake builds passed for 2,008 modules, including the named audit. The trust-zero output passed for all 2,009 modules. A separate replay passed for the 34 compiled DirichletForms modules. |
| Standalone tests | `LiYau/Basic.lean`, `tools/BakryPoincare.lean` and `tools/CDAnalytic.lean` passed. |

The trust-zero build generated fewer auxiliary declarations (19,565 library
constants in total). Its axiom and route checks also passed. The two existing
unused-variable warnings in `FormExteriorHeat.lean` and `ContinuousPositive.lean`
remain. The verification step of the GitHub workflow ran locally with replay
enabled. This record covers the project and the stated dependency checks.
The Mathlib binaries were reused.

### Reproducing the checks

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
