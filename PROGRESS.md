# Li–Yau verification record

See the [main theorem table](README.md#main-theorems), [paper comparison](docs/MANUSCRIPT.md),
[proof guide](docs/BLUEPRINT.md) and [verification commands](docs/RELEASE.md).

## Version 1.0.1

The [main statements](LiYau/MainTheorems.lean) include Lemma 2.11 on the
intrinsic form, its consequences for `HasLY`, and both parts of Theorem B
with explicit domain membership. The earlier B declarations remain available.
The [Cheng–Yau conclusion](LiYau/FormChengYau.lean#L26) now contains membership
of log u on 2B. [The converse](LiYau/FormEllipticWBE.lean#L74) uses just the
bound and proves equivalence at fixed cost. The Gaussian estimate in C(iv)
includes local membership of each kernel column. The paper and the dependency
pins are unchanged from v1.0.0.

The focused checks ran with separate project import paths. Both passed
[CheckAxioms](tools/CheckAxioms.lean), [CheckRoutes](tools/CheckRoutes.lean)
and [CheckDomains](tools/CheckDomains.lean). The latter checks the public
implications of C(i) for C(ii) and C(iv) with the conclusions written out.
The paper scope also passed the [three-page example](docs/ThreePages.lean).

| Import | Project modules | Main statements | Indexed results | Declarations reached through types and proofs |
|---|---:|---:|---:|---:|
| `LiYau.Main` | 801 | 25 | 15 | 4,492 |
| `LiYau.Paper` | 1,565 | 25 | 28 | 8,167 |

Run `python3 -u tools/audit.py --scope paper` for the whole manuscript.
See the [verification guide](docs/RELEASE.md#choose-a-verification-scope)
for the three scopes and the [v1.0.1 release](https://github.com/fbaudoin/li-yau-lean/releases/tag/v1.0.1)
for checks on the tagged commit.

## Version 1.0.0

The revised [TeX](tex%20version/Li_Yau_formalized.tex) and
[PDF](tex%20version/Li_Yau_formalized.pdf) preserve all 28 indexed statements,
29 lemmas, four definitions and the standing assumption. Two builds agreed
on the text and word positions of all 73 pages. `python3 docs/check_index.py`
passed with the updated SHA-256 hashes, 28 indexed results and 20 main declarations.

The Lean sources, hypotheses and pinned dependencies are unchanged from
[450ce00](https://github.com/fbaudoin/li-yau-lean/commit/450ce0000911cbb3533a379f514c3ed43e91bbb6),
which passed the [hosted audit](https://github.com/fbaudoin/li-yau-lean/actions/runs/49483761607).
See the [release notes](https://github.com/fbaudoin/li-yau-lean/releases/tag/v1.0.0)
for verification of the tagged revision and the [README](README.md#ai-disclosure)
for the formalization's AI disclosure.

## Current manuscript

The numbered statements follow the [bundled TeX](tex%20version/Li_Yau_formalized.tex).
[MainTheorems](LiYau/MainTheorems.lean) contains the 23 fixed-space declarations.
[AcrossSpaces](LiYau/AcrossSpaces.lean) adds `Main.CD_family` and `Main.hub_costs`.
[CompactCylinder](LiYau/CompactCylinder.lean) derives Proposition 5.3 using
only subcylinders of the given compact cylinder. The [four books](LiYau/BookFamily.lean)
supply an example in which the least common time coefficient is 4.

[Kernel.kernel_gradient_version](LiYau/KernelGradientVersion.lean) makes
all of Lemma 2.5(a) explicit. At fixed positive time, the nonnegative
Borel function works for every pole. Fubini gives uniqueness modulo the
product measure. This supplements `slope_version` and preserves the
existing API. The index distinguishes this conclusion from the weaker
property required by the historical kernel interface.

[Kernel.score_bound](LiYau/FormScore.lean) gives Corollary 4.6 on
the intrinsic form. The proof takes the logarithmic estimate in
[EntropyKernel.score](LiYau/LogTimeUpper.lean#L695), bounds
2 log(1 + √(Λt)) by 1 + Λt and takes square roots. The same constant
works for all positive times, all poles and all Λ ≥ 0 at fixed A and δ.

### Local verification before the final manuscript update

After `lake exe cache get`, the [default audit](tools/audit.py)
(`python3 -u tools/audit.py`) passed on Linux with Lean 4.37.0-rc2.

| Check | Result |
|---|---|
| [Manuscript index](docs/MANUSCRIPT.md#statement-index) | 28 results and 20 main declarations. Lean confirmed all 28 primary source links. The numbering matched the LaTeX labels. A second PDF build reproduced the text and word positions on all 73 pages. |
| `lake build LiYau LiYau.Axioms` | 22,475 jobs. Only the upstream DirichletForms package emitted linter warnings. |
| [Named checks](LiYau/Axioms.lean) | 4,993 checks, including four with no axiom dependencies. |
| [Library scan](tools/CheckAxioms.lean) | 19,801 constants including 12,583 theorems across 2,012 modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred as axioms. |
| [Dependency checks](tools/CheckRoutes.lean) | 308 declarations through types and 8,147 through types and proofs. No forbidden dependencies. |
| Examples | All four files passed with warnings treated as errors, including the [uniform estimate for four books](docs/ThreePages.lean). |

[RecordStatements](tools/RecordStatements.lean) gave identical types and
universe parameters for all 4,990 entries previously checked at `7634bff`.
The three new checks cover the two results above and the existing
[Tree.Atlas.all_radii](LiYau/TreeAhlfors.lean).

An additional `--trust=0` check with asynchronous elaboration disabled
rebuilt 44 files, including all 21 modules defining the indexed results,
both new modules, the library root and the named audit. It reused the
other Lake outputs. All 4,993 named types and universe parameters matched
the normal build. The library scan passed with 19,800 constants. Differences
in names were confined to generated `_simp` and `_proof` helpers. The net
difference of one theorem came from [LogTimeUpper](LiYau/LogTimeUpper.lean).

The pinned `leanchecker-paranoid` also replayed 43 Lake modules, covering
the same selection except for the root import file. The optional
[library-wide trust-zero rebuild and replay](docs/RELEASE.md#optional-checks)
were not repeated in full on this revision.

### Earlier verification

| Revision | Scope |
|---|---|
| [7634bff](https://github.com/fbaudoin/li-yau-lean/commit/7634bfff133b7760e8d1184945c86b6b11c03b89) | [GitHub Actions](https://github.com/fbaudoin/li-yau-lean/actions/runs/49386152262) passed 22,471 build jobs, 4,990 named checks and the scan of 19,795 constants in 2,010 modules. The dependency check reached 291 declarations through types and 8,105 through types and proofs. This predates the new kernel-gradient statement. |
| [v1.0.0-rc.1](https://github.com/fbaudoin/li-yau-lean/tree/v1.0.0-rc.1) | The [earlier record](https://github.com/fbaudoin/li-yau-lean/blob/06351a0455f380793dbad201a45b9fec0836eb88/PROGRESS.md) documents a trust-zero comparison of 4,977 named statements and replay of 2,008 modules. This predates the uniform theorems. |

The [development history](docs/history/through-9f88cc4.md) records earlier
experiments. For the limits of the older interfaces, see
[PoissonCompatibility](LiYau/PoissonCompatibility.lean) and the
[historical field audit](docs/INTERFACES.md#field-audit).

## Mathematical review

The [referee checklist](docs/MANUSCRIPT.md#checks-for-an-external-referee)
identifies the remaining interpretation questions. In particular, review
the normalization of the Lie group metric, the regularity of weak solutions
and the quantitative implications in C and D. The proof of the generalized
curvature-dimension application retains its standing analytic assumptions.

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
