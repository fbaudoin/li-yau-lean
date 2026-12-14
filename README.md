# Lean formalization of "Li–Yau inequalities for heat kernels on Dirichlet spaces"

F. Baudoin and G. Yang, arXiv:2612.09973. The formalization follows `tex version/Li_Yau_formalized.tex`
(December 2026 version).

Lean 4 (`leanprover/lean4:v4.37.0-rc2`) and Mathlib (master, pinned in `lake-manifest.json`).

## Reading the release

Start with the [proof blueprint](docs/BLUEPRINT.md) and
[manuscript audit](docs/MANUSCRIPT.md). The latter compares Theorems A–E clause
by clause and indexes 28 results. [MainTheorems.lean](LiYau/MainTheorems.lean)
contains the Lean statements. See the [release notes](docs/RELEASE.md) for
reproducible checks and [PROGRESS.md](PROGRESS.md) for the latest results.

The form-based declarations below are the reference versions. The earlier conditional
proofs remain available for comparison. [PoissonCompatibility](LiYau/PoissonCompatibility.lean)
explains why some combinations of the old hypotheses cannot model a nontrivial space.

## Current proof routes

| Goal | Start here | Inputs that matter |
|---|---|---|
| Heat flow and weak solutions | [FormHeatWeak](LiYau/FormHeatWeak.lean) | A complete Dirichlet form. The heat flow is constructed. |
| Heat kernel and initial measures | [FormKernelExistence](LiYau/FormKernelExistence.lean), [FormEllipticExistence](LiYau/FormEllipticExistence.lean) | Local doubling and Poincaré give a unique positive-time kernel. Adding Cheng–Yau gives weak Li–Yau and representation with a unique initial measure. |
| Positive solutions and unique initial measures | [FormPositiveIff](LiYau/FormPositiveIff.lean), [FormTraceRegular](LiYau/FormTraceRegular.lean) | Complete intrinsic space, standing kernel hypotheses and kernel Li–Yau. No global energy bound on the solution. |
| Theorems A and B | [FormIntrinsicA](LiYau/FormIntrinsicA.lean), [FormIntrinsicAP](LiYau/FormIntrinsicAP.lean), [FormIntrinsicBF](LiYau/FormIntrinsicBF.lean) | The intrinsic form, its kernel and the stated Li–Yau estimate. |
| Theorems C and D | [FormTheoremCD](LiYau/FormTheoremCD.lean) | Standing complete intrinsic form and kernel hypotheses. The equivalences are uniform over the chosen set of radii. |
| Lie groups | [LieGroupTheorem](LiYau/LieGroupTheorem.lean), [LieCharacterization](LiYau/LieCharacterization.lean), [CarnotTheorem](LiYau/CarnotTheorem.lean) | Bracket generation on a connected group gives finite defect. Zero defect is equivalent to polynomial growth. Stratification and simple connectivity give dimension-only constants. |
| Smooth diffusion symbols | [SymbolMetric](LiYau/SymbolMetric.lean), [SymbolCorollaries](LiYau/SymbolCorollaries.lean), [SymbolCDWeak](LiYau/SymbolCDWeak.lean) | Smooth positive density and finite polar metric inducing the topology for the intrinsic form. The generalized CD results use completeness, a smooth positive heat kernel, commutation and bounds on both gradients of heat evolutions of compact smooth data on closed positive-time windows. The two heat assumptions are equivalent to a condition on smooth cutoffs in [SymbolExhaustion](LiYau/SymbolExhaustion.lean). They can also be supplied by [SymbolProportional](LiYau/SymbolProportional.lean), [SymbolExteriorAnalytic](LiYau/SymbolExteriorAnalytic.lean) or [SymbolGraphAnalytic](LiYau/SymbolGraphAnalytic.lean) under the conditions below. |
| Ordinary Bakry–Émery CD | [SymbolBakry](LiYau/SymbolBakry.lean) | Smooth positive density, complete polar metric, smooth positive form heat kernel and finite-dimensional CD. Conservation and heat gradient bounds are derived. |
| Smooth vector fields on manifolds | [VectorSmoothDensity](LiYau/VectorSmoothDensity.lean), [VectorBracketJoint](LiYau/VectorBracketJoint.lean) | Smooth positive density gives the form. Full bracket rank gives the intrinsic metric. [VectorOpenHormander](LiYau/VectorOpenHormander.lean) gives a jointly smooth kernel when the control metric is complete. [ParabolicHormander](LiYau/ParabolicHormander.lean) proves the required distributional regularity. |
| General bracket-generating systems | [VectorHormanderAll](LiYau/VectorHormanderAll.lean) | Smooth positive density and bracket generation give the local theorem and both all-time compact conclusions at arbitrary bracket length. |
| Weighted homogeneous fields | [VectorWeightedAll](LiYau/VectorWeightedAll.lean), [VectorBracketJoint](LiYau/VectorBracketJoint.lean) | Positive integer weights, degree one and bracket generation at the origin give the control metric, jointly smooth kernel and all-scale Li–Yau estimates at arbitrary bracket length. |
| Smooth flows and curvature | [CDFlowCalculus](LiYau/CDFlowCalculus.lean), [CDKernel](LiYau/CDKernel.lean), [BGPoincare](LiYau/BGPoincare.lean) | Direct compact maximum principle or bounded comparison via heat barriers on complete conservative spaces. |

## Compact bracket-generating systems

For smooth global fields and a smooth positive density on a nontrivial compact connected manifold without boundary, the following results use bracket generation at every point.

* [ParabolicHormander](LiYau/ParabolicHormander.lean) proves `VectorForm.hormander` for the homogeneous distributional equation in charts. [SubellipticInterior](LiYau/SubellipticInterior.lean) obtains a smooth representative from local integrability, the test identity and space-time bracket rank.
* [VectorBracketGap](LiYau/VectorBracketGap.lean) identifies the first positive smooth eigenvalue λ₁ with the bottom of the positive form spectrum. [VectorGlobalL1](LiYau/VectorGlobalL1.lean) proves a global L¹ Poincaré inequality by integrating along families of local flows.
* [VectorBracketTail](LiYau/VectorBracketTail.lean) proves `SmoothDensity.compact_positive_time`. Fix any s > 0. For every t ≥ s the horizontal gradient of the heat evolution is bounded by C(s) exp(−λ₁t) times the heat evolution of the horizontal gradient norm. This holds pointwise for smooth data and almost everywhere for each form-domain function and time. No larger exponent works even if the constant depends on s.
* For the same time range, [TailLY](LiYau/VectorTailLY.lean) gives Γ(log u) − ∂ₜ log u ≤ M(s)/t pointwise for heat kernel rows, positive classical solutions and positive smooth representatives of positive weak solutions. M(s) is independent of the solution and the end of the strip.

[VectorHormanderAll](LiYau/VectorHormanderAll.lean) proves `SmoothDensity.compact_hormander`. It gives the kernel and solution bounds for all positive times with some δ ≥ 1 and zero defect, and the optimal gradient decay exponent λ₁. The same file proves the local result `SmoothDensity.local_hormander` without compactness. Neither theorem requires transverse symmetries or a uniform bound on bracket length as an input.

[VectorOpenHormander](LiYau/VectorOpenHormander.lean) proves `SmoothDensity.local_weak_hormander` on a nontrivial connected manifold without boundary. The integrated weak equation on an open time set times an open spatial set gives a unique continuous representative there. For positive solutions this representative is smooth, strictly positive, regular in the form sense and satisfies pointwise Li–Yau at every admissible cylinder center. The constants and maximum radius can be chosen uniformly on a compact set of centers. Completeness is only needed for the separate global kernel construction `complete_smooth_kernel`.

### How the small-radius estimate works

1. [VaryingParabolic](LiYau/VaryingParabolic.lean) bounds every space-time derivative by local L¹ mass, uniformly over compact smooth families of operators. [VaryingHarnack](LiYau/VaryingHarnack.lean) proves a comparison between earlier and later values on a fixed neighborhood. [VaryingSmoothDrift](LiYau/VaryingSmoothDrift.lean) allows arbitrary smooth horizontal drift.
2. [VaryingChow](LiYau/VaryingChow.lean) gives a common neighborhood reachable in a prescribed positive time. [VaryingLimit](LiYau/VaryingLimit.lean) transfers the comparison through a smooth family of scaled maps. It suffices to check bracket rank at the limiting center.
3. [VaryingStepTwo](LiYau/VaryingStepTwo.lean) constructs such maps at step-two points. [VectorStepOrders](LiYau/VectorStepOrders.lean) proves both individual DG estimates on bounded domains when the system has step at most two everywhere. [VectorStepInterior](LiYau/VectorStepInterior.lean) transfers the local bound through volume charts.

4. [VectorFiniteStep](LiYau/VectorFiniteStep.lean) transfers the cubic construction to step-three manifolds. For arbitrary order, [SignatureModel](LiYau/SignatureModel.lean) uses coordinates indexed by nonempty words up to a finite length. Differentiating a coordinate along a generator removes the matching initial letter.

5. [SignatureInduction](LiYau/SignatureInduction.lean) proves that evaluation at the projected point agrees to the required order with a finite series of iterated derivatives. [VaryingApproximate](LiYau/VaryingApproximate.lean) corrects the error in an extra copy of the target space. [SignatureInterior](LiYau/SignatureInterior.lean) proves `Signature.dg08` for smooth bracket-generating fields with smooth horizontal drift.

### Weighted homogeneous systems

[VectorWeightedAll](LiYau/VectorWeightedAll.lean) proves `VectorForm.weighted_all` for smooth fields on a nonempty finite coordinate space with positive integer weights. Its proof uses a graded basis of bracket fields and scaled maps. The constants work at every center and every positive radius. [VectorGrushin](LiYau/VectorGrushin.lean) and [VectorMartinet](LiYau/VectorMartinet.lean) check the hypotheses in explicit families.

## Constructing the heat kernel

[FormKernelExistence](LiYau/FormKernelExistence.lean) proves `lem:kernel-from-VD-PI` from local doubling and the same-ball (2,2)-Poincaré inequality on a single positive range of radii. It constructs a strictly positive symmetric kernel representing the heat semigroup at every positive time, with joint continuity and pointwise Chapman–Kolmogorov.

[RegularHeat](LiYau/RegularHeat.lean) obtains local bounds from the Nash iteration before a kernel is available. [RegularSmall](LiYau/RegularSmall.lean) and [RegularRaise](LiYau/RegularRaise.lean) use a De Giorgi sublevel iteration and a logarithmic test to raise the essential infimum. [RegularDecay](LiYau/RegularDecay.lean) controls oscillations uniformly for initial data in the unit ball of L². [RegularEvaluation](LiYau/RegularEvaluation.lean) constructs continuous evaluation rows and [RegularBarrier](LiYau/RegularBarrier.lean) excludes zero rows by applying the sublevel estimate to resolvents of ball indicators.

## Euclidean books

[BookTheorem](LiYau/BookTheorem.lean) proves `prop:euclidean-books` for every page dimension `d + 1` and `N ≥ 2` pages. For both the kernel and all positive weak solutions the least coefficient at zero defect is `(N − 1)²`.

[BookDirichlet](LiYau/BookDirichlet.lean) closes compact Lipschitz functions in the sum of the pagewise Sobolev norms. [BookPageExtension](LiYau/BookPageExtension.lean) proves `Book.pagewise_iff`. The domain consists exactly of functions in W¹,² on each open page with matching L² traces. [BookTraceUnique](LiYau/BookTraceUnique.lean) constructs the bounded linear trace on the closed form domain. [BookBoundarySlices](LiYau/BookBoundarySlices.lean) identifies the trace as the value at height zero of the continuous L² version of the sections. [BookGamma](LiYau/BookGamma.lean) identifies the energy density and [BookIntrinsic](LiYau/BookIntrinsic.lean) recovers the glued metric.

[BookKirchhoff](LiYau/BookKirchhoff.lean) proves `Book.Boundary.kirchhoff_iff` and `domain_iff`. The nonnegative form operator acts as minus the pagewise Laplacian. Its domain consists of W²,² pages with common values in the trace sense and zero sum of the outgoing normal traces. [BookBoundaryUnfold](LiYau/BookBoundaryUnfold.lean) and [BookWeakPairing](LiYau/BookWeakPairing.lean) derive second derivatives by reflection and Euclidean difference quotients. The domain results include one page and one-dimensional pages.

[BookResidual](LiYau/BookResidual.lean) tests the two-image formula by unfolding pairs of pages. [BookRepresentation](LiYau/BookRepresentation.lean) proves that the formula gives the kernel of this form. [BookOptimal](LiYau/BookOptimal.lean) obtains sharpness by taking one-sided limits to the spine.

## Local and real trees

[TreeLinear](LiYau/TreeLinear.lean) proves both parts of `thm:tree-linear` for the constructed arclength form. Start with a nontrivial proper geodesic space with locally finite one-dimensional Hausdorff measure. The local four-point property gives a countable atlas by [TreeSkeleton](LiYau/TreeSkeleton.lean). The nontriviality assumption ensures full support, since a singleton has zero length. No form, kernel or resistance bound is an input.

[TreeDirichlet](LiYau/TreeDirichlet.lean), [TreeAbsolute](LiYau/TreeAbsolute.lean), [TreeGamma](LiYau/TreeGamma.lean) and [TreeIntrinsic](LiYau/TreeIntrinsic.lean) prove `lem:tree-form`. [TreeSufficiency](LiYau/TreeSufficiency.lean) gives explicit constants from linear volume growth. With the global four-point condition, [TreeAhlfors](LiYau/TreeAhlfors.lean) proves the scale-invariant equivalence using radii up to the extended diameter. [TreeWeak](LiYau/TreeWeak.lean) treats all positive weak solutions.

[GraphEstimate](LiYau/GraphEstimate.lean) gives scale-invariant Li–Yau for the arclength form of a finite metric graph. [MetricEdge](LiYau/MetricEdge.lean) describes intervals or rays glued only at endpoints with distances given by infima over walks. Properness, geodesics, the local four-point property and a uniform linear bound follow in Lean.

## Bounded time changes

[WeightCorollary](LiYau/WeightCorollary.lean) proves `cor:bounded-time-change` directly from the original form and its Li–Yau estimate. `Weight.bounded_time_change` constructs the weighted kernel, proves the estimate at the rescaled radius and gives the scale-invariant equivalence. `Weight.bounded_time_change_global` gives the zero-defect result. The output constants `speedA` and `speedDelta` depend only on the distortion and the original constants.

[WeightMeasure](LiYau/WeightMeasure.lean) starts with almost everywhere bounds on a Borel function. [WeightGraph](LiYau/WeightGraph.lean) renorms the domain and [WeightForm](LiYau/WeightForm.lean) proves regularity, strong locality and equality of local domains. [WeightEnergy](LiYau/WeightEnergy.lean) proves invariance of the core energy measures. [WeightLocalGamma](LiYau/WeightLocalGamma.lean) proves the density identity for every function on its maximal region of local membership, with both densities zero outside.

[WeightDistance](LiYau/WeightDistance.lean) proves both distance comparisons. [WeightMetric](LiYau/WeightMetric.lean) gives a complete proper metric with the original topology. [WeightIntrinsic](LiYau/WeightIntrinsic.lean) verifies the intrinsic identity for the form in this new metric.

[WeightOperatorGraph](LiYau/WeightOperatorGraph.lean) and [WeightAdjoint](LiYau/WeightAdjoint.lean) identify both generator domains and prove the inverse-square generator formula. [WeightPoisson](LiYau/WeightPoisson.lean) transfers the weak Poisson equation and proves invariance of harmonicity.

[WeightKernel](LiYau/WeightKernel.lean) constructs the strictly positive continuous weighted heat kernel from the original Li–Yau estimate. [PowerRowLimit](LiYau/PowerRowLimit.lean) and [WeightApproxRow](LiYau/WeightApproxRow.lean) prove local uniform convergence of the smoothed rows in L². [EvaluationPositive](LiYau/EvaluationPositive.lean) gives nonvanishing via generator-domain cutoffs.

## From Lie group geometry to heat estimates

[CDFlowCalculus](LiYau/CDFlowCalculus.lean) constructs the calculus for sums of squares from finite families of smooth one-parameter actions. [CDFlowBochner](LiYau/CDFlowBochner.lean) proves the Bochner identity for commuting directions. For m mutually commuting flows on a compact manifold, [CDFlowFlat](LiYau/CDFlowFlat.lean) gives the classical m/(2t) estimate for positive smooth solutions. [CDFlowKernel](LiYau/CDFlowKernel.lean) and [CDFlowWeak](LiYau/CDFlowWeak.lean) retain that coefficient for the associated kernel and positive weak solutions given smooth evolution of smooth data, agreement of the energy density and the indicated form assumptions.

[CDCompact](LiYau/CDCompact.lean) and [CDPositive](LiYau/CDPositive.lean) prove the two-gradient estimate directly by a maximum principle on compact manifolds. [CDKernel](LiYau/CDKernel.lean) gives the Li–Yau and Poincaré corollaries for a smooth heat kernel satisfying the classical equation. [SymbolCompact](LiYau/SymbolCompact.lean) derives the calculus, kernel equation and density identity directly from two smooth nonnegative symbols, smooth density, finite polar metric and smooth kernel rows. It assumes commutation and generalized CD. In Lean the curvature lower bound is −R.

[BGSmooth](LiYau/BGSmooth.lean) passes differential estimates on smooth nonnegative densities to the heat kernel by strong convergence after half the heat time. [BGPoincare](LiYau/BGPoincare.lean) derives Li–Yau and the real integral same-ball (1,1)-Poincaré inequality from the horizontal part of the Baudoin–Garofalo semigroup estimate. [SymbolClassical](LiYau/SymbolClassical.lean) proves the two-gradient estimate under the standing hypotheses, including stochastic completeness and bounded heat gradients. The abstract input is explicit in `Kernel.BG.Semigroup` with b = 1 + 3κ/(2ρ₂) and R = max(0, −ρ₁).

[SymbolKernelTwo](LiYau/SymbolKernelTwo.lean) passes both gradients to the kernel by shrinking smooth densities to a point. [SymbolCDWeak](LiYau/SymbolCDWeak.lean) transfers the signed-curvature estimate to the unique heat-potential representative of each positive weak solution. It uses derivatives along smooth gradient flows. [SymbolDualTwo](LiYau/SymbolDualTwo.lean) proves equivalence with the pointwise formula on smooth logarithmic slices. [SymbolCDSmooth](LiYau/SymbolCDSmooth.lean) applies it to arbitrary positive classical solutions. At nonnegative curvature the coefficient is b and the cost is Nb²/(2t).

### Deriving the generalized CD heat assumptions

Keep the complete polar metric, smooth density, smooth positive form kernel, commutation and generalized CD with ρ₂ > 0, κ ≥ 0 and 0 < N < ∞. The following results give ways to apply `cd_li_yau`, `cd_poincare` and `cd_weak` without separately proving conservation and pointwise heat-gradient estimates.

* In model dimension one, [SymbolLineAnalytic](LiYau/SymbolLineAnalytic.lean) proves both heat assumptions for arbitrary coupling. [SymbolEffectiveCD](LiYau/SymbolEffectiveCD.lean) gives an ordinary curvature-dimension bound with effective dimension M = N(1 + κ/ρ₂) on nontrivial spaces. When ρ₁ ≥ 0 this gives the kernel estimate with M/(2t) and time derivative coefficient one. [SymbolLineWeak](LiYau/SymbolLineWeak.lean) gives this estimate and the two-symbol estimate for the same heat potential with unique initial trace. [SymbolLinePoincare](LiYau/SymbolLinePoincare.lean) gives the same-ball inequality at all radii.
* In higher dimensions, [SymbolBandConsequences](LiYau/SymbolBandConsequences.lean) proves the heat assumptions and both manuscript corollaries under Gaussian growth on selected annuli. [SymbolDirectional](LiYau/SymbolDirectional.lean) gives a separate criterion using just one exhaustion differential. The unrestricted higher-dimensional implication for κ > 0 remains open.
* [SymbolSplitAnalytic](LiYau/SymbolSplitAnalytic.lean) proves both heat assumptions for arbitrary κ ≥ 0 if the two symbols satisfy a uniform comparison on their common range on a dense set. This includes disjoint ranges and the case Γᶻ ≤ C Γ. The latter requires no ordinary Bakry–Émery bound. [SymbolSplitCorollaries](LiYau/SymbolSplitCorollaries.lean) gives the kernel estimate, ball Poincaré inequality and weak-solution theorem with the original constants.
* [SymbolProportional](LiYau/SymbolProportional.lean) needs only that the auxiliary symbol equals a fixed nonnegative multiple C of the horizontal one outside some compact set. There, taking parameter 1 in generalized CD gives ordinary CD with curvature (ρ₁ − κ + ρ₂ C)/(1 + C) and dimension N(1 + C). The final Li–Yau constants are still the original generalized CD constants. On a compact manifold the exterior condition is vacuous.
* [SymbolExteriorAnalytic](LiYau/SymbolExteriorAnalytic.lean) also works under ordinary finite-dimensional CD outside a compact set if the auxiliary energy is bounded there by a constant times the horizontal energy. [SymbolExteriorGradient](LiYau/SymbolExteriorGradient.lean) uses a comparison theorem requiring the differential inequality only where the excess is positive. The Bernstein threshold absorbs the compact region.
* [SymbolGraphAnalytic](LiYau/SymbolGraphAnalytic.lean) gives a separate sufficient condition on spatial operators. For smooth u with u, Lu and L²u uniformly bounded in both L² and L∞, require uniform L² bounds on the horizontal and auxiliary divergence operators applied to u and u². See `SquareGraph` in [SymbolSquareGraph](LiYau/SymbolSquareGraph.lean). This condition is an additional hypothesis.
* With κ = 0, [SymbolUncoupled](LiYau/SymbolUncoupled.lean) derives conservation and the horizontal gradient bound directly by sending the CD parameter to zero. This also gives the sharp N/(2t) kernel estimate for ρ₁ ≥ 0. [SymbolCutoffIff](LiYau/SymbolCutoffIff.lean) completes the auxiliary estimate. `uncoupled_analytic` and `uncoupled_both_fourth` give both gradient bounds, conservation and both fourth moments, even without commutation. For arbitrary κ, `analytic_of_bakry` gives the same gradient and conservation conclusions if the horizontal operator also satisfies ordinary finite-dimensional CD.

#### Comparing the common directions

Write A and Z for the maps from covectors to tangent vectors. [CommonBound](LiYau/SymbolCommonRange.lean) asks for one C ≥ 0 such that, on a dense set of points, every pair of covectors with Aη = Zξ = v satisfies η(v) ≤ C ξ(v). This compares squared lengths only for vectors belonging to both ranges. If the intersection is zero, C = 0 works. No constant rank, smooth choice of projections or uniform angle is required. For example, Z = B + a(x)A works for transverse B and a uniformly bounded nonnegative coefficient a. The transverse part may be unbounded. `overlap_iff_common` identifies this condition with `BoundedOverlap`, the lifting condition used in the proof.

[SymbolSplitMix](LiYau/SymbolSplitMix.lean) combines the curvature inequalities at 4ν and ν/2. Pointwise corrections cancel the auxiliary derivatives of the cutoff. [SymbolFirstCut](LiYau/SymbolFirstCut.lean) approximates intrinsic cutoffs with a weighted error small uniformly in time. Testing with g² for the horizontal energy and g⁴ for the auxiliary energy gives [integrated auxiliary energy](LiYau/SymbolSplitVertical.lean). A second test with g² for both terms gives the pointwise bounds. Neither step requires an estimate on Lg. The resulting smooth proper function depends only on the horizontal geometry in its defining bounds. Thus `split_transfer` can use one admissible auxiliary symbol to prove both heat properties for another commuting CD symbol with the same horizontal operator.

#### Growth on distant annuli

[GaussianOverlap](LiYau/SymbolGaussianOverlap.lean) fixes a pole o and B ≥ 0. For arbitrarily large R, require the common-direction comparison above with C = exp(BR²) on a dense subset of the annulus

    2R + 1 < dist(x,o) < 2R + 1 + exp(−BR²).

There is no comparison requirement between the selected annuli. The global bound exp(B(1 + dist(x,o)²)) on a dense set suffices by `gaussian_of_common`. The pole and growth rate do not enter the final Li–Yau constants. See `gaussian_li_yau`, `gaussian_poincare`, `gaussian_uniform`, `gaussian_weak` and `gaussian_weak_nonnegative`.

[SymbolHeatTail](LiYau/SymbolHeatTail.lean) controls the squared solution and its horizontal energy outside the inner radius for smooth compactly supported data. [SymbolBandCost](LiYau/SymbolBandCost.lean) bounds the integrated cutoff error by a multiple of C¹¹ exp(−R²/(4T)) for bands of width proportional to 1/C. Enlarging the exponent from B to B + 1 allows the required width. A short enough T absorbs that growth. [SymbolRestartBounds](LiYau/SymbolRestartBounds.lean) extends the estimates to later times by restarting with truncated data and passing to the limit.

#### Rigidity and directional tests

* [SymbolDenseScalar](LiYau/SymbolDenseScalar.lean) allows Z = B₀ + aA on a dense subset outside a compact set, where the smooth nonnegative symbol B₀ is transverse to A everywhere outside that set. It suffices to have the equality of quadratic energies for every smooth function at each such point. No factor is prescribed. [SymbolPolarPoint](LiYau/SymbolPolarPoint.lean) proves A is nonzero at every point of a nontrivial space with finite subunit distances. This recovers the factor locally as a continuous ratio. [SymbolScalarRigidity](LiYau/SymbolScalarRigidity.lean) uses contact tests and commutation to bound it at infinity. With global proportionality on a dense set, `proportional_constant` gives one nonnegative constant.
* [SymbolLiftCubic](LiYau/SymbolLiftCubic.lean) tests a covector ξ using representatives w, y with Aw = Aξ and Zw = Ay. It bounds just ξ(Aξ) and y(Zy). For a smooth positive f with compact sublevel sets, `directional_analytic` asks that both costs for ξ = df be at most C f² on a dense set. For example, Z df = 0 and Γ(f) ≤ C f² suffice. No bound on Lf enters this criterion.
* In `layers_analytic`, use separated open level bands (aᵢ, aᵢ + Wᵢ) with the sublevels at aᵢ covering the space. The endpoint costs can be as large as Dᵢ² on a dense subset of each band if the partial sums of Wᵢ/Dᵢ are unbounded. [SymbolLiftHeight](LiYau/SymbolLiftHeight.lean) assembles the cutoffs without intersecting the dense sets.

#### Spatial criteria

[SymbolExhaustion](LiYau/SymbolExhaustion.lean) proves `analytic_iff_bumps`. Under the hypotheses above, both heat assumptions hold exactly when there is a uniform B such that every compact set admits a smooth compactly supported cutoff g equal to 1 there, with 0 ≤ g ≤ 1, Lg ≤ B and Γ(g) ≤ B. Only an upper bound on Lg is needed. A sufficient condition is a smooth nonnegative function f with compact sublevel sets, Lf ≥ −Cf and Γ(f) ≤ Cf² for some C ≥ 0. No condition on the auxiliary derivatives of f is required.

[SymbolShellGrowth](LiYau/SymbolShellGrowth.lean) proves `analytic_iff_height`. Equivalently, one smooth function f ≥ 1 with compact sublevel sets suffices, with Γ(f) bounded above and Lf bounded below. [SymbolStairs](LiYau/SymbolStairs.lean) constructs such an f from nested cutoffs. There are three further sufficient conditions for arbitrary coupling.

* For nested smooth cutoffs χₙ covering the space, suppose Lχₙ ≤ C dₙ and Γ(χₙ) ≤ C dₙ² where dₙ > 0 and the partial sums of 1/dₙ are unbounded. Each later cutoff must equal 1 near every earlier support. The choice dₙ = n+1 gives `linear_shells_analytic`.
* [SymbolRadialAnalytic](LiYau/SymbolRadialAnalytic.lean) uses finitely many smooth functions uᵢ with R = 1 + ∑ uᵢ² having compact sublevel sets. Outside a compact set it suffices that ∑ uᵢ Luᵢ ≥ −CR and ∑ Γ(uᵢ) ≤ CR. The constants in `radial_li_yau` are the original generalized CD constants.
* [SymbolProjection](LiYau/SymbolProjection.lean) transfers the proper function along a smooth proper map φ to a base with such a function. Outside a compact set require L(g ∘ φ) = v · (L₀g ∘ φ) for all smooth g and a bounded nonnegative speed v. In `projection_bakry` the base satisfies ordinary finite-dimensional CD with complete polar metric and smooth positive form kernel. No comparison of auxiliary symbols is needed.

[SymbolWeightedTime](LiYau/SymbolWeightedTime.lean) tests horizontal energy against g and auxiliary energy against g². [SymbolWeightedLimit](LiYau/SymbolWeightedLimit.lean) obtains integrated auxiliary energy from the resulting bound. [SymbolLinearWindow](LiYau/SymbolLinearWindow.lean) proves comparison with an L¹ bound on the positive part. [SymbolCutoffAnalytic](LiYau/SymbolCutoffAnalytic.lean) applies it to a two-gradient Bernstein quantity. Conversely, [SymbolLYCut](LiYau/SymbolLYCut.lean) constructs the cutoffs by evolving generator-domain cutoffs for one unit of time and applying a smooth threshold.

[SymbolAnalyticIff](LiYau/SymbolAnalyticIff.lean) proves `analytic_iff_fourth`. The two standing heat assumptions together are equivalent to uniform bounds on the spatial integrals of Γ(Pₜf)² and Γᶻ(Pₜf)² on each closed positive-time interval for each smooth compactly supported f. Here Γᶻ denotes the auxiliary energy. No bound at time zero is required. With both pointwise gradient bounds given, conservation is equivalent to finite integrated auxiliary energy on those intervals. The general derivation of the fourth moments from generalized CD and commutation alone remains open in this formalization.

Run `lake env lean tools/CDAnalytic.lean` for checked examples including dimension one, Gaussian growth, exterior scalar sums, first-order exhaustion tests and positive weak solutions.

### Ordinary curvature-dimension bounds

[SymbolConservative](LiYau/SymbolConservative.lean) derives conservation when the integrated vertical energy is bounded over compact positive-time intervals. In the ordinary Bakry–Émery case the auxiliary symbol is zero. [SymbolSquareComparison](LiYau/SymbolSquareComparison.lean) proves comparison for smooth subsolutions with uniformly square-integrable positive parts. [SymbolInteriorGradient](LiYau/SymbolInteriorGradient.lean) applies it to a square root of the Bernstein quantity and obtains the required gradient bounds from the horizontal energy.

[SymbolBakry](LiYau/SymbolBakry.lean) collects the ordinary finite-dimensional CD results. For every real lower curvature bound, `bakry_conservative` proves conservation and `bakry_signed` gives a finite-defect kernel inequality. For nonnegative curvature, `bakry_kernel`, `bakry_smooth` and `bakry_weak` give the coefficient 1 and cost N/(2t). The weak result gives a unique initial measure, a continuous representative and the form estimate almost everywhere in space at each positive time in the strip.

[Two examples](tools/BakryPoincare.lean) derive the same-ball L¹ Poincaré inequality from ordinary finite-dimensional CD for functions smooth near the closed ball. The first retains the radius-dependent exponential factor for an arbitrary curvature lower bound. The second gives a uniform constant depending only on the dimension parameter for nonnegative curvature. Run `lake env lean tools/BakryPoincare.lean` after building the library.

[LieCompact](LiYau/LieCompact.lean) and [LieCompactSpectrum](LiYau/LieCompactSpectrum.lean) prove the compact Lie group case. The optimal first-power gradient exponent on smooth functions equals the optimal exponent on the full form domain and the first positive eigenvalue of the smooth sum of squares with a minus sign. [LieEigenTranslate](LiYau/LieEigenTranslate.lean) smooths by averaging left translations.

[CarnotTheorem](LiYau/CarnotTheorem.lean) proves the dimension-only cylinder, kernel, weak-solution and first-power gradient estimates from stratification of the Lie algebra on a simply connected group. [CarnotLayers](LiYau/CarnotLayers.lean) indexes the first layer by zero with weight one. [LieIntegrateEquiv](LiYau/LieIntegrateEquiv.lean) integrates bracket-preserving linear equivalences to smooth group automorphisms. [CarnotVolume](LiYau/CarnotVolume.lean) gives exact Haar ball volume at every radius.

[LieNilpotent](LiYau/LieNilpotent.lean) proves global volume doubling, scale-invariant Li–Yau and the first-power H.-Q. Li gradient estimate for connected groups with nilpotent Lie algebra and any bracket-generating family. No grading, simple connectivity or volume hypothesis is required. [LieLargeLimit](LiYau/LieLargeLimit.lean) uses weights from the descending central series. [PathContinue](LiYau/PathContinue.lean) continues local inverses along paths by compactness, allowing the charts to be many-to-one. [LieLargeCover](LiYau/LieLargeCover.lean) gives a fixed covering number at all sufficiently large radii.

[LieAdBracket](LiYau/LieAdBracket.lean) identifies the infinitesimal adjoint action with Mathlib’s Lie bracket. [LieHormander](LiYau/LieHormander.lean) proves that the standard Lie span condition is equivalent to `Horizontal.Generates`. Apply `Hormander.generates` to use the metric and heat results below.

[LieAdRank](LiYau/LieAdRank.lean) gives a finite rank test for `Horizontal.Generates`. Start with the horizontal subspace and add its images under the infinitesimal adjoint operators. It suffices to perform as many steps as the manifold dimension. [LieAdDerivative](LiYau/LieAdDerivative.lean) and [LieAdSmooth](LiYau/LieAdSmooth.lean) prove stability of the span of arbitrarily short conjugates under these operators. This yields the control metric with its original topology and the exact open-ball criterion `Generates.travel_iff`.

[LieWeakGrowth](LiYau/LieWeakGrowth.lean) and [LieWeakEntropy](LiYau/LieWeakEntropy.lean) give weak-solution converses. With local doubling, scale-invariant weak Li–Yau is equivalent to global doubling. A kernel and a weak estimate force the squared volume entropy to be at most the defect. [LieGeneratedLY](LiYau/LieGeneratedLY.lean) works directly with travel times for its pointwise cylinder conclusion.

[LieBallBox](LiYau/LieBallBox.lean) and [LieLocalPower](LiYau/LieLocalPower.lean) prove the local ball-box theorem and two-sided small-ball power growth directly from bracket generation. [LieGroupTheorem](LiYau/LieGroupTheorem.lean) gives kernel, weak and smooth estimates on connected Lie groups. [LiePolynomial](LiYau/LiePolynomial.lean) deduces global doubling, zero-defect Li–Yau and the first-power gradient estimate from a polynomial upper volume bound alone.

The large-scale proof goes through the adjoint representation. [LieAdBound](LiYau/LieAdBound.lean) and [LieAdFlag](LiYau/LieAdFlag.lean) give an invariant flag with bounded action on each quotient. [LieLevi](LiYau/LieLevi.lean) splits off the compact-type quotient. [BlowGeneral](LiYau/BlowGeneral.lean) combines separate finite covers for the solvable radical and the lifted rotations. The covering argument allows noninjective charts and does not assume simple connectivity.

[HaarSmooth](LiYau/HaarSmooth.lean) constructs the smooth positive Haar density. [LieInvariantKernel](LiYau/LieInvariantKernel.lean) applies parabolic regularity to the invariant fields and proves that every kernel section solves the classical equation. [LieSmoothIff](LiYau/LieSmoothIff.lean) proves equivalence of the smooth and kernel inequalities with identical constants. [LieCharacterization](LiYau/LieCharacterization.lean) gives polynomial growth equivalently for the kernel, positive weak solutions and positive smooth solutions.

[FormInfiniteTest](LiYau/FormInfiniteTest.lean) proves that testing only positive weak solutions defined for all positive times recovers the kernel inequality with the same constants on complete intrinsic spaces. On connected Lie groups with bracket-generating fields, [LiePotentialEstimate](LiYau/LiePotentialEstimate.lean) and [LiePositiveStrips](LiYau/LiePositiveStrips.lean) identify one smooth heat potential on the entire finite or infinite strip. [LieForever](LiYau/LieForever.lean) proves that zero defect for either weak or smooth solutions on the infinite strip characterizes polynomial growth.

[LieFrame](LiYau/LieFrame.lean) derives local accessibility when the fields span the tangent space at the identity. [LieAdSpan](LiYau/LieAdSpan.lean) handles the span of conjugates by arbitrarily short paths, or a single bounded budget for a graded group.

[LieDuration](LiYau/LieDuration.lean) constructs a compatible control metric on a connected group from arbitrarily small local travel times. The travel infimum equals the smooth dual distance. [LieGradedAccess](LiYau/LieGradedAccess.lean) obtains local accessibility from a single full-rank endpoint map or a countable closed cover with bounded travel on each piece.

[LieReachable](LiYau/LieReachable.lean) constructs the compatible smooth dual metric from finite horizontal reachability and one graded automorphism. It gives dimension-only kernel, weak-solution, pointwise cylinder and first-power gradient estimates. [LieDualBaire](LiYau/LieDualBaire.lean) supplies continuity by Baire category and dilation.

[LieGradedLY](LiYau/LieGradedLY.lean) proves the pointwise sum-of-squares cylinder estimate and first-power gradient bound for a compatible control metric and one smooth graded automorphism. [HaarAutomorphism](LiYau/HaarAutomorphism.lean) derives the Haar scaling factor from the Jacobian at the identity. [LieGrading](LiYau/LieGrading.lean) gives the dimension exponent, metric scaling and unimodularity.

[LieControlMetric](LiYau/LieControlMetric.lean) identifies the smooth dual distance with subunit travel time for a compatible control metric. [LieGrowth](LiYau/LieGrowth.lean) gives kernel, positive weak and smooth strip estimates from small-scale power volume, with zero defect under two-sided power growth also at infinity. [LieControlLY](LiYau/LieControlLY.lean) proves the doubling equivalence, polynomial upper bound and squared entropy obstruction.

[LieGenerator](LiYau/LieGenerator.lean) identifies the differential operator including the Haar divergence correction. [LieApplication](LiYau/LieApplication.lean), [LieStrip](LiYau/LieStrip.lean) and [LieGradient](LiYau/LieGradient.lean) derive pointwise estimates from the smooth horizontal heat equation, the dual distance and doubling or dilation. Smoothness of the solution is assumed. No form or kernel is supplied as input.

[LieClosedForm](LiYau/LieClosedForm.lean) proves that the closure of a finite family of horizontal derivatives on smooth compact functions is a regular strongly local Dirichlet form for left Haar measure, without a bracket-generation or doubling assumption.

[LieGraph](LiYau/LieGraph.lean) constructs the closed horizontal Sobolev graph. [LieClosable](LiYau/LieClosable.lean) proves closability and strong locality by integration by parts, including the modular term for left Haar measure.

[GroupDominance](LiYau/GroupDominance.lean) proves energy dominance from form invariance alone for left Haar measure. [LieIntrinsic](LiYau/LieIntrinsic.lean) identifies the intrinsic distance with the smooth dual horizontal metric via smoothing by left translates.

[GroupLY](LiYau/GroupLY.lean) proves scale-invariant Li–Yau and the first-power gradient inequality on globally doubling groups under the standing intrinsic form assumptions, a left-invariant metric, left Haar measure and left-invariant heat kernel. [GroupEndpoint](LiYau/GroupEndpoint.lean) gives the pointwise estimate for continuous gradient representatives. A dilation scaling distance by two and measure by 2^Q gives a constant depending only on Q. [LieForm](LiYau/LieForm.lean) proves kernel invariance for the closure of the horizontal energy of a Lie algebra family. [LieGammaSmooth](LiYau/LieGammaSmooth.lean) identifies the energy density with the squared horizontal gradient on smooth functions. [GroupConstruction](LiYau/GroupConstruction.lean) constructs the strictly positive kernel under local doubling at one radius. [LieEndpoint](LiYau/LieEndpoint.lean) works directly with the closed form and intrinsic metric.
[LieHeat](LiYau/LieHeat.lean) proves the pointwise first-power inequality with actual Lie derivatives on smooth compact data, including the dimension-only constant under dilation. Heat regularity here follows from smooth convolution.
[GroupLocalLY](LiYau/GroupLocalLY.lean) proves the finite-scale estimates under local doubling without unimodularity, with an exponential time factor for the gradient.

## Dirichlet forms and intrinsic estimates

The [DirichletForms adapter](LiYau/FormResolvent.lean) uses Yukaeru’s pinned library.
[FormRecovery](LiYau/FormRecovery.lean) proves resolvent convergence in the graph norm
and recovers the form domain and bilinear energy in the original LiYau spaces.

[FormHeatWeak](LiYau/FormHeatWeak.lean) constructs a local weak solution for every real L²
initial datum from the complete Dirichlet form alone. This includes a jointly measurable
version and the strong initial trace. See [FormSmoothing](LiYau/FormSmoothing.lean) for
the positive-time derivative estimate and [FormHeatSmooth](LiYau/FormHeatSmooth.lean)
for infinite time differentiability in the form norm.

For compact spaces, [FormMeasureHeat](LiYau/FormMeasureHeat.lean) proves both
directions of the positive weak solution representation from a complete Dirichlet form
and its kernel. The assumptions include full support and a nonempty compact Borel
metric space with an s-finite reference measure. No kernel Li–Yau estimate is needed
for this representation.

[FormOrbitLY](LiYau/FormOrbitLY.lean) transfers kernel Li–Yau to positive weak
solutions on compact spaces and to globally finite-energy solutions on locally compact
spaces. It uses the actual form heat kernel and preserves the kernel constants.

[FormIntrinsicC](LiYau/FormIntrinsicC.lean) and [FormGGBRows](LiYau/FormGGBRows.lean) prove Theorem C (i) ⇒ (iii), (iv), (v), (vi), and (iv), (v), (vi) ⇒ (iii) on the complete intrinsic form. The gradient and quadratic inequalities apply to all form elements. [VarianceData](LiYau/Variance.lean) now isolates the quadratic interpolation proof from the bounded heat row hypothesis.

[FormWBEGaussian](LiYau/FormWBEGaussian.lean) gives conservation, total variation smoothing and two-sided Gaussian bounds under (iii), with constants independent of the scale. The upper bound applies for 0 < t ≤ R². The lower bound extends to all t > 0 with a time penalty proportional to t/R² in the exponent.

[FormGradientGauss](LiYau/FormGradientGauss.lean) proves (iii) ⇒ (iv) directly. It combines Gaussian control of the time derivative with a local generator estimate. [FormSolClass](LiYau/FormSolClass.lean) constructs the regular solution class from the form. [FormWBEPE](LiYau/FormWBEPE.lean) proves the Poisson estimate under (iii) for local weak solutions, allowing almost-everywhere bounds on the solution and source.

[FormWBEPHI](LiYau/FormWBEPHI.lean) proves parabolic Harnack for nonnegative regular solutions directly from (iii). [FormWBEReverse](LiYau/FormWBEReverse.lean) proves **(iii) ⇒ (i)** and the local Li–Yau estimate of Theorem D(c) at the original radius. All constants are independent of that radius. The proof uses local comparison with a truncated heat orbit and a geodesic chain through the center.

[FormWBEElliptic](LiYau/FormWBEElliptic.lean) gives continuous versions of local elliptic chains and parabolic Harnack for integrated weak solutions. [FormWeakLocalLY](LiYau/FormWeakLocalLY.lean) proves the weak-solution conclusion of Theorem D from (iii), with the same constants as for regular solutions.

[FormTheoremCD](LiYau/FormTheoremCD.lean) proves **all six equivalences of Theorem C and all three local characterizations of Theorem D** directly for the complete intrinsic form with its kernel. The entry points are `FormData.IsDirichlet.Kernel.theoremC` and `theoremD`. Use a singleton of radii for a fixed scale and the universal set with `LY_infinite_iff` for the scale-invariant result. The constants are chosen before the radius.

[FormEllipticWBE](LiYau/FormEllipticWBE.lean) proves (ii) ⇒ (iii) at the original radius. It uses signed harmonic differences of dyadic Poisson corrections, followed by differentiation of the squared excess of the gradient. This route applies to arbitrary form representatives. It requires neither an independent heat kernel lower bound nor a harmonic continuity hypothesis.

[FormNashPair](LiYau/FormNashPair.lean) bounds the time derivative of bounded heat evolution under doubling and PI. [FormGreenLocal](LiYau/FormGreenLocal.lean) constructs local Poisson corrections with uniform size and energy bounds, including on balls that cover the space.

[FormNashRow](LiYau/FormNashRow.lean) derives weighted square-integrability of heat rows and an on-diagonal upper bound from local doubling and same-ball Poincaré alone. The constants are independent of the scale.

[FormPatchOrder](LiYau/FormPatchOrder.lean) proves heat-semigroup domination for positive weak solutions under kernel LY without any global energy condition. [FormSliceMoment](LiYau/FormSliceMoment.lean) gives finite later heat moments everywhere and reduces equality to the reverse inequality for one later moment.

[FormGoodTimes](LiYau/FormGoodTimes.lean) proves exact heat evolution between every pair of times in a common full-measure set under kernel LY alone on a complete intrinsic space with the standing form and kernel hypotheses. It uses no global L² condition on the solution.

[FormPositiveTrace](LiYau/FormPositiveTrace.lean) proves **unique representation of every positive weak solution** on a finite or infinite strip by a nonzero regular initial measure, assuming kernel LY with A, δ positive and Λ nonnegative on the complete intrinsic form. The potential is finite and strictly positive everywhere and jointly continuous. The original measurable representative agrees a.e. No global energy, PHI or finite total mass assumption enters this direction.

[FormPositiveLY](LiYau/FormPositiveLY.lean) transfers the original kernel constants to every positive weak solution and gives jointly continuous time derivatives of every order. [FormJetDom](LiYau/FormJetDom.lean) dominates each time derivative by a multiple of any slightly later heat kernel, uniformly away from time zero.

[FormPositiveIff](LiYau/FormPositiveIff.lean) proves the converse for regular nonzero initial measures whose heat potentials are finite everywhere on the strip. [FormTraceRegular](LiYau/FormTraceRegular.lean) gives one representative on the whole time interval, agreeing almost everywhere for the product measure. Every time derivative solves the weak equation and is smooth in the form norm after localization.

[FormEnergyMeasure](LiYau/FormEnergyMeasure.lean) constructs regular energy measures
for bounded form elements. [FormEnergyMass](LiYau/FormEnergyMass.lean) proves the
total mass identity on the continuous core. [FormEnergyUnique](LiYau/FormEnergyUnique.lean)
proves uniqueness using compact cutoffs.

[FormGammaGlobal](LiYau/FormGammaGlobal.lean) extends the Radon–Nikodym density
from the continuous core to the complete form domain under energy dominance on
the core. Its integral is the energy, and its square root is subadditive.

[FormGammaTest](LiYau/FormGammaTest.lean) proves the defining test identity for
bounded elements. [FormGammaLocality](LiYau/FormGammaLocality.lean) proves strong
locality for all form elements.

[FormLocalGamma](LiYau/FormLocalGamma.lean) and [FormLocalIdentity](LiYau/FormLocalIdentity.lean)
construct a local Borel version, recover the global energy and prove invariance under
adding constants. The local domain uses open neighborhood representatives.

[FormGammaAbsolute](LiYau/FormGammaAbsolute.lean) proves the local absolute-value
rule using a pointwise heat increment comparison and graph convergence.

[FormEnergyStructure](LiYau/FormEnergyStructure.lean) constructs the compatible
energy interface. Its geometric inputs are the intrinsic Rademacher and local
slope properties. The C¹ chain rule and the sharp product rule are proved.

[FormIntrinsicEnergy](LiYau/FormIntrinsicEnergy.lean) derives both geometric inputs
from the intrinsic-distance formula for this density. The resulting
`intrinsicEnergy` is compatible with the original form.

[FormIntrinsicHeat](LiYau/FormIntrinsicHeat.lean) derives properness, geodesics
and the heat-kernel interface. [FormIntrinsicLY](LiYau/FormIntrinsicLY.lean)
transfers the differential inequality directly from the form kernel on compact
spaces and for globally finite-energy solutions on complete intrinsic spaces.

[FormGradientKernel](LiYau/FormGradientKernel.lean) constructs the gradient
interface from the same data, using the canonical bilinear density.

[FormBridgeKernel](LiYau/FormBridgeKernel.lean) adds the bridge derivative and
exact Leibniz rule, yielding the compatible bridge interface.
[FormGaussianKernel](LiYau/FormGaussianKernel.lean) supplies the averaged
Davies–Gaffney bounds. [FormEntropyKernel](LiYau/FormEntropyKernel.lean)
proves the entropy derivative for bounded positive-time rows, a condition
proved on compact spaces and under the kernel Li–Yau estimate with δ > 0.

[FormOrbitConverse](LiYau/FormOrbitConverse.lean) characterizes finite-energy weak solutions by L² evolution. [FormInitialData](LiYau/FormInitialData.lean) characterizes L² initial values by an essential norm bound near zero. [FormGlobalIff](LiYau/FormGlobalIff.lean) proves both directions of the measure representation on finite and infinite strips under LY with A, δ > 0 and Λ ≥ 0, with global energy on compact time windows on the solution side and L² potentials on the measure side. [FormUniqueTrace](LiYau/FormUniqueTrace.lean) proves uniqueness under LY, allowing infinite total mass.

[FormIntrinsicA](LiYau/FormIntrinsicA.lean) and [FormIntrinsicAP](LiYau/FormIntrinsicAP.lean) prove Theorem A(a)–(d) from the intrinsic form and kernel LY. The normalized same-ball estimate uses an explicit constant independent of the exponent and accepts arbitrary representatives on the closure of the ball.

[FormIntrinsicB](LiYau/FormIntrinsicB.lean) and [FormIntrinsicBF](LiYau/FormIntrinsicBF.lean) prove Theorem B(a) and (b) from the intrinsic form and its kernel LY estimate with the same explicit constant for both conclusions. The domain version accepts arbitrary a.e. representatives.

[FormSharpDecay](LiYau/FormSharpDecay.lean) proves the compact proposition from short-time kernel LY for the original form. [FormSharpSpectrum](LiYau/FormSharpSpectrum.lean) identifies the first positive eigenvalue using the form generator and proves the exact centered operator norm.

[FormPartDirichlet](LiYau/FormPartDirichlet.lean) constructs the regular zero-trace form on every open subspace and its strongly continuous L² heat semigroup. [FormPartCK](LiYau/FormPartCK.lean) gives its jointly measurable kernel with pointwise composition and domination by the original kernel.

## Summary

Theorems A–D use the intrinsic form proofs listed in [MainTheorems](LiYau/MainTheorems.lean).
The proof of E constructs the required gradient estimate on Lie groups.
For the bounded time change, initial measure, compact decay and local weak estimates,
see the [current proof routes](#current-proof-routes) and [theorem table](#main-theorems-lean-against-the-paper).
The generalized CD application retains the two standing heat hypotheses
unless one of the sufficient conditions above applies.

[FormWBEReps](LiYau/FormWBEReps.lean) proves the same-ball (2,2)-Poincaré inequality directly from the intrinsic form, kernel, doubling and weak Bakry–Émery at a positive scale. [FormRowBound](LiYau/FormRowBound.lean) supplies the required row bounds without LY or PHI.

[OUCounterexample](LiYau/OUCounterexample.lean) proves the remark after Theorem C.
For the standard Gaussian line with generator `f'' − x f'`, the Mehler kernel
represents the form heat flow on all of L². The weak, quasi and quadratic
Bakry–Émery estimates hold with constant 1 at every scale. At each fixed
positive radius the doubling ratios are unbounded over centers. At each
positive time even an arbitrary finite additive cost cannot give the kernel
Li–Yau estimate for any nonnegative time derivative coefficient.

[The axiom audit](LiYau/Axioms.lean) checks 4,977 named declarations.
The allowed dependencies are `propext`, `Classical.choice`
and `Quot.sound`. The hypotheses supplied through structures remain explicit.

Run `python3 tools/audit.py` from the repository root with Python 3.9 or later and the pinned Lake dependencies available. This checks the direct imports in `LiYau.lean`, builds both targets, verifies the named output and runs the library-wide axiom check. Keep project imports on separate lines in the form `import LiYau.Name` for the dependency scan.

Two optional checks can each take several hours. They use the pinned compiled dependencies.

* `--trust-zero` recompiles every project source into a temporary directory with
  `--trust=0` and asynchronous elaboration disabled. It repeats the axiom and
  route checks and [compares the named statement encodings](tools/RecordStatements.lean)
  with the Lake build. Generated proof helpers can differ across elaboration modes.
* `--replay` runs the pinned toolchain’s `leanchecker-paranoid` on the Lake-built
  LiYau modules against their imports. Passing both flags runs the checks sequentially.

To run just the library-wide axiom check after building, use
`lake env lean tools/CheckAxioms.lean`. The named audit also guards against removal
or renaming of a listed result. [CheckRoutes](tools/CheckRoutes.lean) inspects the
statements and proof dependencies of all A–E results and five related results.
It allows [the local solution class](LiYau/FormSolClass.lean) to prove
`AcceptsRegular` internally while rejecting any dependence on `LinkKernel`.

`Model.consistent` realizes the original interfaces together on the one-point
space with Dirac measure, constant kernel 1 and zero energy. The model
lies outside the paper's two-point setting. The interval exposes an obstruction
to the original unrestricted Poisson extension law. The default Borel
scope requires a measurable replacement. Use the explicit `.unrestricted` scope only for historical comparisons.
Separately, `PoissonScope.noLinkAcceptsRegular` rules out combining
`LinkKernel` with `FormData.AcceptsRegular` on any nontrivial geodesic Borel metric space,
even after changing the default. Local regularity on the empty cylinder places no
restriction on an extension, whereas the slice rule would make it globally measurable.
[CheckRoutes](tools/CheckRoutes.lean) checks that the current A–E proofs avoid these interfaces.

The direct weak-solution proofs are also instantiated on this space.
[ModelForm](LiYau/ModelForm.lean) uses the complete domain ℝ and zero energy.
The original `Model.S1` requires global constancy even for solutions on a
small cylinder. [ModelLocal](LiYau/ModelLocal.lean) therefore defines
`localClass` by the classical equation v′ = vt = 0 near each point of the
specified set. [ModelLink](LiYau/ModelLink.lean) keeps the same heat kernel,
measure and energy. [ModelFoundations](LiYau/ModelFoundations.lean)
derives D(a) and the weak conclusion of D(c) at every finite positive
scale. The representation theorem gives a single positive constant a.e.
for every positive integrated solution on the infinite strip.

The Neumann interval realizes `CKernel`, `ScoreKernel` and the Borel
`IICKernel` with the zero-trace semigroup. On relative open sets the
[weak equation with zero trace](LiYau/IntervalPartIntegrated.lean)
is equivalent to semigroup evolution. The full interval heat kernel
satisfies `LY(A, Λ, δ)` exactly when A ≥ δ/2 for Λ ≥ 0 and δ ≥ 1. Theorem E gives the first-power gradient estimate on connected groups of polynomial growth under the bracket condition. The separate theorem `thm:Lie-groups` treats the general connected case. The theorem table also covers nonsmooth examples and the local reductions in Appendix A.

## Main theorems: Lean against the paper

All names in the second column belong to [LiYau.Main](LiYau/MainTheorems.lean).

| Manuscript label | Lean | Scope |
|---|---|---|
| A · `thm:geometry` | `A_conservative`, `A_volume`, `A_entropy`, `A_limsup`, `A_gaussian`, `A_poincare` | The same ball occurs on both sides for every real exponent at least one. Its constant is independent of the exponent. |
| B · `thm:main-semigroup-gradient` | `B_kernel`, `B_domain` | Both estimates use the same constant. The exceptional set can depend on the time and the datum. |
| C · `thm:elliptic-LY` | `C`, `C_essential`, `C_strip`, `C_forever` | Uniform over the set of radii. For all radii use [LY_infinite_iff](LiYau/FormUniformLY.lean). The quadratic bound uses the square of the constant. |
| D · `thm:local-characterizations` | `D`, `D_essential`, `D_regular`, `D_weak` | Weak Harnack and Poisson, regular H and G, regular local LY. See [wbe_weak_local_LY](LiYau/FormWeakLocalLY.lean) for the space-time almost everywhere conclusion. |
| E · `thm:intro-Li` | `E`, `E_carnot` | [GradientEstimate](LiYau/LieGroupGradient.lean) includes pointwise smooth compact data and almost everywhere estimates for the entire form domain. The Carnot constant only uses homogeneous dimension. |

The compact result [compact_abstract](LiYau/FormSharpDecay.lean) proves optimality of the first eigenvalue.
[Weight.bounded_time_change](LiYau/WeightCorollary.lean) constructs the target kernel.
[ThreePageTest](LiYau/ThreePageTest.lean) applies C and D at every scale with A = 10, Λ = 0 and δ = 4.

## Hypotheses of the historical interface proofs

The table below also records the older abstract interfaces. The direct proofs of Theorems A–D do not require supplying `LinkKernel`, `IIKernel` or `WeakSolData` instances.

**(A) Results quoted from the literature.**

| Field | Statement | Source |
|---|---|---|
| `GeodesicSpace.exists_curve` | the intrinsic distance is geodesic | Derived by `intrinsic_geodesic` from the complete intrinsic metric and form hypotheses |
| `EnergyStructure.isOpenPosMeasure`, `HeatKernelSpace.measure_ball_lt_top` | `μ` has full support, balls have finite measure | Full support assumed, finite balls proved in `intrinsic_ball_finite` |
| `HeatKernelSpace.{pos, symm, cont, semigroup}` | positivity, symmetry, continuity, Chapman–Kolmogorov | Assumption 1.1(c) |
| `HeatKernelSpace.{cont, cont', hasDerivAt, integrable, sq_integrable}` | joint continuity in `(t,x,y)`, continuous `∂ₜp`, `p_t(x,·) ∈ L¹ ∩ L²` | Derived by `Kernel.toHeatKernelSpace` from the form kernel, full support, σ-finiteness and finite balls |
| `TKernel.kernel_ucont` | `y ↦ p_t(·,y)` continuous into `𝓕` | Lemma `kernel-L2`(a) |
| `EnergyStructure.{lipschitz, slope}` | intrinsic Rademacher, slope bound | Derived in `intrinsic_rademacher` and `intrinsic_slope` |
| `LinkKernel.dg_L2` (averaged forms `GaussianKernel.davies_gaffney`, `ShortTimeKernel.davies_gaffney_avg`; derived on `LinkKernel` as `dg_avg`, `dg_short`) | Davies–Gaffney | Derived by `intrinsic_dg`, `Kernel.intrinsicGaussian` and `Kernel.intrinsicShort` |
| `CKernel.sturm` | exponential volume growth ⇒ `P_t1 = 1` | Derived in `Kernel.sturm` and used in `Kernel.intrinsicC` |
| `LinkKernel.local_PHI` | (VD)+(P) up to `R₀` ⇒ (PHI) up to `c'R₀`, constants from `c`, `C_P` | [HSC01, Thm 2.7], [Sturm96, Thm 3.5]; Lemma `local-PHI`(a) |
| `IIKernel.local_ndl` | near-diagonal lower bound, uniform in `R₀` | [HSC01, Thm 2.7]; Lemma `local-PHI`(b) |
| `IIKernel.harm_cont` | continuous versions of weakly harmonic functions | [HSC01], [Sturm96]; Lemma `local-PHI`(a) |
| `PIKernel.energy` | `∫_U∫_U (f(x)−f(z))² p^U_t(x,z) ≤ 2t∫_UΓ(f)` | Proved in [FormJumpLocal](LiYau/FormJumpLocal.lean) for the part form |
| `SolClass.WeakSolData.version` | continuous positive versions of positive weak solutions under (PHI) | [Sturm96, Prop. 3.1] |
| `SolClass.WeakSolData.mollify` | locally uniform approximation of continuous representatives on interior cylinders by regular solutions | time mollification in the weak-solution interface |

**Hypotheses of individual theorems.** `GradientKernel.SpectralGap` for a prescribed rate
in intermediate lemmas of `compact-abstract` (the final theorem derives the sharp gap),
`SolClass.WeakSolData` (Proposition `positive` and Theorem D(a), (c)), `LinkDKernel` (`LinkKernel` with
the `DKernel` facts, Theorem C(v), (vi) for every `f ∈ 𝓕`);
`TimeChange` (Corollary `bounded-time-change`: `dμ_h = h²dμ`, `Γ_h = h⁻²Γ`, `a d ≤ d_h ≤ b d`,
same `𝓕_loc` and weakly harmonic functions); `[Nontrivial X]` or `x₀ ≠ y₀` where two points are
used.

**(B) Textbook Dirichlet-form facts.**

| Topic | Fields | Source |
|---|---|---|
| Energy density on `𝓕_loc` | `EnergyStructure.{Floc, Γ, Γ_nonneg, Floc_sUnion, Floc_mono, tk_lin, tk_add_le, tk_smul, Γ_add_const, Γ_local, Γ_congr, wc_abs, wc_mul, wc_chain}`; `GradientKernel.{Γb, Γ_measurable, cs, chain_log}`; `BridgeKernel.{Γb_symm, Γb_leibniz}`; `EntropyKernel.{Γb_chain, Γb_prod_chain}`; `VKernel.{Γb_sq, Γb_mul}`; `TKernel.tk_closed` | [FOT, §1.1, §3.2] |
| Semigroup in `L²` | `GradientKernel.{mass_le_one, mass_antitone, ibp, Ph_continuous, l2_strong}`; `ShortTimeKernel.inner_tendsto`; `BridgeKernel.{kernel_Floc, weak_deriv, bridge_pair_deriv}`; `EntropyKernel.{ibp_kernel, ent_pair_deriv}`; `VKernel.{Fd_Floc, P_Fd, P_Floc_L2, energy_P, pair_deriv, P_memLp, l2_cont0, l2_cont}` | [FOT, §1.3, Lemmas 1.3.2–1.3.3]; Lemma `kernel-L2` |
| Form domain `𝓕` | `PoincareKernel.{Fd, ibpF, ae_convF, test_fn}`; `WKernel.wc_Fd`; `DKernel.{Fd_L2, Fd_Floc, Fd_sub, Fd_P, dense}`; `CDKernel.Fd_energy` | [FOT, §1.1, §3.2] |
| Kernel gradient | `TKernel.{Gk, Gk_meas, Gk_version}` | Lemma `kernel-gradient`(a) |
| Killed semigroups, Green operator | `PIKernel.{pU, pU_meas, pU_nonneg, pU_le, Lb, duhamel}`; `IIKernel.{pU_ck, gU, gU_meas, gU_nonneg, gU_mass, green_op}` | [FOT, §4.4] |
| Generator, cut-offs | `CutKernel.{Θ, Θ_*, aΘ, bΘ, avg_dom, grad_avg, lap_comp, Γ_comp}`; `PEKernel.{LDom, Lb_LDom, L_local, Γb_meas, product, ftc, semigroup_int}`; `LinkKernel.{LDom_P, approx}`; `IICKernel.poisson_dom` | [FOT, §1.3, §3.2] |
| Weak and regular solutions | `LinkKernel.{S, S_μ, S_Γ, Poisson_meas, Poisson_mono, Poisson_product, Poisson_energy, heat_sol, kernel_sol, logp_Floc}`; `IIKernel.{Poisson_Floc, Poisson_lin, Poisson_const, Poisson_ae}`; `CYKernel.harmonic_sol`; `SolClass.{Sol, sol_*, Poisson, slice, Floc, Floc_*, Γ_meas, Γ_add_le, Γ_smul, sol_Floc, riemann, chain_log}`; `WeakSolData.{Weak, sol_weak, NonnegWeak, weak_nonneg, nonneg_add, mollify}` | Definitions `weak-solution`, `regular-solution`; Lemma `Lipschitz-calculus`(b) |

Structures: `EnergyStructure → HeatKernelSpace → GradientKernel → BridgeKernel → EntropyKernel`;
`PoincareKernel`; `BKernel → WKernel → TKernel → VKernel → RevKernel → CKernel → PIKernel →
CutKernel → PEKernel → LinkKernel → CYKernel → IIKernel → IICKernel`; side structures
`ShortTimeKernel`, `GaussianKernel`, `ScoreKernel`, `DKernel`, `CDKernel`, `TimeChange`,
`SolClass`, `SolClass.WeakSolData`, `LinkDKernel`, `PosSolRep`.

## Field audit

**Convention on `Γ` for arbitrary functions.** `EnergyStructure.Γ` is defined on every
`f : X → ℝ`. The fields that quantify over all functions (`Γ_local`, `Γ_congr`, `Γ_add_const`,
`GradientKernel.cs`, `Γ_measurable`, `TimeChange.Γ_eq`) hold for this choice: `U_f` is the
largest open set with `f ∈ 𝓕_loc(U_f)` (it exists by `Floc_sUnion`), and `Γ f` is a Borel
version of the energy density of `f` on `U_f`, extended by `0`, chosen once per class modulo
null sets and additive constants (likewise `Γb`). Every other Γ-calculus field carries its
`𝓕_loc`, `𝓕` or `Dom(L)` hypotheses; without them subadditivity of `√Γ` fails (take
`f, g ∉ 𝓕_loc` with `f + g ∈ 𝓕_loc`).

## What the text leaves implicit

1. `Γ` of an arbitrary function: the convention above.
2. Theorem C, (v) ⇒ (i) applies (qBE) to `g = P_{t−s}f`, `f` bounded Borel with compact support,
   which needs `P_r f ∈ 𝓕` (`P_r(L²) ⊆ Dom(L)`, [FOT, Lemma 1.3.3]; field `VKernel.P_Fd`).
   (i) ⇒ (v) for every `f ∈ 𝓕` needs Theorem B(b) for all `f ∈ 𝓕` (density of bounded
   elements and closedness, `DKernel.theoremB_F`).
3. Theorem D, weak solutions on every `Q̄_R`, `R ≤ R₀`: local regularity [Sturm96, Prop. 3.1]
   needs (PHI), which holds up to `cR₀` only; the versions on small cylinders are glued
   (`hub_weak_gen`).
4. Lebesgue points when doubling holds only up to `R₀`: a uniformly local doubling property is
   derived (`unifLocDoubling_of_doubling`) to apply Mathlib's differentiation theorem.
5. Lemma `kernel-gradient`(b): the Riemann sums are identified with `P_tg` pointwise, and the
   gradient bound passes to the limit in `L¹(U)` through `|√Γ(a) − √Γ(b)| ≤ √Γ(a − b)`.
6. Measurability and integrability hypotheses (Borel test functions, integrability on balls in
   Theorem A(d), Borel versions of `Γ`, integrals in `[0,∞]`).
7. Two points: Lemma `LY-delta-lower-bound` needs `x₀ ≠ y₀`.
8. (PHI) for weak and for regular solutions are equivalent with the same constant: weak ⇒
   regular since `v + c` is a positive weak solution and a.e. inequalities between continuous
   functions hold pointwise (`le_of_ae_ae`); regular ⇒ weak through the time mollifications
   on smaller cylinders (`PHIw_of_PHI`, `PHI_of_PHIw`); nonnegative weak solutions through
   `u + 1/(n+1)` (`PHIwn_of_PHIw`).

## Neumann form on the unit interval

The namespace `LiYau.Interval` uses Lebesgue measure on [0,1].
[IntervalForm](LiYau/IntervalForm.lean) defines F as the closed graph of
the weak derivative in L² × L². The C¹ test functions vanish at both ends.
The endpoint values of elements of F are free. The energy is
ℰ(u,v) = ∫ u′v′ and `coordinate_energy` proves ℰ(x,x) = 1.

[IntervalAC](LiYau/IntervalAC.lean) proves that the elements of F are
exactly the absolutely continuous functions with square-integrable
derivative, up to a.e. equality. [IntervalDirichlet](LiYau/IntervalDirichlet.lean)
proves `Interval.dirichlet`, including strong locality, regularity and
Markov truncation. [IntervalNeumann](LiYau/IntervalNeumann.lean) proves
`poisson_iff`. For b ∈ L², ℰ(u,v) = −∫ bv for all v ∈ F exactly when
u′ has an absolutely continuous representative p with p′ = b a.e. and
p(0) = p(1) = 0. This verifies the global generator domain.

[IntervalCosine](LiYau/IntervalCosine.lean) and
[IntervalBasis](LiYau/IntervalBasis.lean) prove that cos(nπx), n ≥ 0,
form a complete orthogonal system in L², with eigenvalues (nπ)² for −L.
[IntervalEvolution](LiYau/IntervalEvolution.lean) verifies the integrated
weak equation for finite sums with coefficients aₙ exp(−(nπ)²t).
[IntervalKernel](LiYau/IntervalKernel.lean) defines the Neumann series

$$p_t(x,y)=1+2\sum_{n=1}^{\infty} e^{-n^2\pi^2t}\cos(n\pi x)\cos(n\pi y).$$

For t > 0 the series converges absolutely and defines a jointly continuous,
symmetric function. [IntervalSemigroup](LiYau/IntervalSemigroup.lean)
proves that it has mass one, evolves every finite cosine sum and satisfies
the semigroup law.

[IntervalTime](LiYau/IntervalTime.lean) proves that each time derivative
of order k is jointly continuous for t > 0. Its series multiplies mode n
by (−n²π²)ᵏ, with a summable bound uniform on t ≥ a > 0.
[IntervalTimeIntegral](LiYau/IntervalTimeIntegral.lean) justifies
differentiation against L¹ data and proves the differentiated mass and
semigroup identities. [IntervalHeatEquation](LiYau/IntervalHeatEquation.lean)
proves ∂ₜp = ∂²ᵧp and zero endpoint flux using the cosine extension in y.
The theorem `kernel_poisson` identifies the same derivative with the weak
Laplacian in the Neumann generator domain.
[IntervalGaussian](LiYau/IntervalGaussian.lean) applies Mathlib's
`Complex.tsum_exp_neg_quadratic` to the period-two Gaussian.
[IntervalPositive](LiYau/IntervalPositive.lean) pairs the positive and
negative frequencies to prove `kernel_images`. With
$G_t(z)=e^{-z^2/(4t)}/(2\sqrt{\pi t})$, for every $t>0$ and $x,y\in[0,1]$,

$$p_t(x,y)=\sum_{n\in\mathbb Z}G_t(x-y+2n)+\sum_{n\in\mathbb Z}G_t(x+y+2n).$$

The direct term gives $p_t(x,y)\ge G_t(x-y)\ge G_t(1)>0$, including at
the endpoints.

[IntervalContraction](LiYau/IntervalContraction.lean) proves conservation
of the integral for L¹ data and the L² contraction inequality.
[IntervalOperator](LiYau/IntervalOperator.lean) defines `P t` on L² classes,
using the kernel for t > 0 and the identity at zero. It satisfies
`P_add` for all nonnegative times. [IntervalStrong](LiYau/IntervalStrong.lean)
proves that the operator norm is exactly one and that t ↦ Pₜf is continuous
on [0,∞) for every f in L². The theorem `heat_strong` gives the squared
integral limit for any L² representative, and `l2_strong` specializes it
to the Lipschitz tests required by `GradientKernel`.

[IntervalDensity](LiYau/IntervalDensity.lean) defines the Borel densities
Γ(f) = (f′)² and Γ(f,g) = f′g′ using continuous representatives on open
sets where a form lift exists. The derivative is set to zero outside
that region. [IntervalEnergy](LiYau/IntervalEnergy.lean) identifies it
a.e. with the weak derivative and proves the bilinear energy identity
and Lemma `lem:Lipschitz-calculus` (a) on the interval.
[IntervalGlue](LiYau/IntervalGlue.lean) proves the product rule and
`localForm_iff` by patching a finite cover with Lipschitz cutoffs.

[IntervalGradient](LiYau/IntervalGradient.lean) proves that each positive-time
kernel row and its logarithm belong to the form domain. For each fixed
t > 0 and x, `chain_log` gives Γ(pₜ) = pₜ² Γ(log pₜ) a.e. in the second
variable. By `ibp_form`, the derivative of Pₜh(x) equals −∫ Γ(pₜ(x,·),h)
for every form-domain representative h.

[IntervalSlope](LiYau/IntervalSlope.lean) proves the neighborhood estimate
in Lemma `lem:Lipschitz-calculus` (c), including at 0 and 1.
[IntervalCalculus](LiYau/IntervalCalculus.lean) proves local additivity of
the derivative, the contraction inequality and the C¹ chain rule.
[IntervalStructure](LiYau/IntervalStructure.lean) assembles
`Interval.energyStructure`, `Interval.heatKernelSpace` and
`Interval.gradientKernel` with Lebesgue measure and the Neumann cosine
kernel. The proof of `Interval.compatible` identifies this energy structure
with the closed form. Applying the abstract multiplier theorem gives
`Interval.multiplier`, the energy estimate in part (b) for every form
element.

[IntervalBridge](LiYau/IntervalBridge.lean) constructs `Interval.bridgeKernel`.
For each 0 < s < t and all x,y, `bridge_cross` identifies ∂ₜpₜ(x,y) with
−∫ Γ(pₛ(x,·),pₜ₋ₛ(y,·)). The theorem `bridge_pair_deriv` differentiates
the weighted product integral for continuous form tests. For Lipschitz
tests, `bridge_deriv` gives the cancellation formula of Lemma `lem:bridge`
(b). These identities hold without a Li–Yau hypothesis. The theorem
`Interval.bridge_limits` below supplies both endpoint limits.

[IntervalEntropy](LiYau/IntervalEntropy.lean) constructs `Interval.entropyKernel`.
For u = pₛ(x,·), b = pₜ₋ₛ(y,·) and 0 < s < t, `phi_deriv` proves
d/ds ∫ b Φ(u) = −∫ b Φ″(u) Γ(u) for every Φ of class C² on (0,∞).
Strict positivity allows Φ(u) = u log u directly. The resulting
`entropy_antitone` proves that the weighted entropy is nonincreasing
on (0,t) without assuming a Li–Yau inequality. This is the kernel-row
derivative used in Lemma `lem:phi-interpolation`. The integrated formula
for general bounded Borel data has a broader scope.

### Sharp interval Li–Yau inequality

[IntervalLiYau](LiYau/IntervalLiYau.lean) proves `Interval.li_yau` with
A = 1/2, Λ = 0 and δ = 1. Completing the square gives a two-time
comparison for each Gaussian image. Both image families have the same
Harnack factor, so summing gives `kernel_harnack`. The abstract converse
then gives Definition `def:LY` for every time and pole. For each such
pair the energy inequality holds almost everywhere in the second variable.
The classical derivative version `li_yau_pointwise` holds everywhere,
including both reflecting endpoints. The theorem `bridge_limits` proves
the limits in Lemma `lem:bridge` (b) for every continuous test.

[IntervalSharp](LiYau/IntervalSharp.lean) proves `li_yau_iff`. At fixed
Λ ≥ 0 and δ ≥ 1 the smallest A is δ/2. Comparing the diagonal Gaussian
lower bound at small times with Harnack at time one proves necessity.

[IntervalFlow](LiYau/IntervalFlow.lean) extends the sharp estimate to
every nonzero finite positive initial measure. On a finite strip, a
continuous positive solution of the semigroup evolution identity has a
finite initial trace and satisfies the same estimate.

### Positive weak solutions on the interval

[IntervalWeakModes](LiYau/IntervalWeakModes.lean) smooths a form lift in
time and tests it against the Neumann cosine modes. The scalar equations
and completeness give the semigroup law in L² at times of convergence.
[IntervalSlices](LiYau/IntervalSlices.lean) uses rational time windows to
obtain one full-measure set of times for all pairs. By
[IntervalSmoothing](LiYau/IntervalSmoothing.lean) and
[IntervalWeakFlow](LiYau/IntervalWeakFlow.lean), every integrated weak
solution on (0,T) × [0,1] has a jointly continuous representative satisfying
the semigroup law at every pair of interior times. This step permits
signed solutions.

[IntervalWeakPositive](LiYau/IntervalWeakPositive.lean) proves
`Interval.weak_representation` and `Interval.weak_li_yau` directly from
`form.PositiveWeak T u` and T > 0. [IntervalForever](LiYau/IntervalForever.lean)
proves the corresponding results on (0,∞) using a single finite nonzero
regular measure. These are the Neumann interval cases of Proposition
`prop:positive` with A = 1/2, Λ = 0 and δ = 1. The positive representative
agrees with u almost everywhere in space-time and has a continuous time
derivative. At every positive time in the strip, the Li–Yau inequality
holds almost everywhere in space. The exceptional set can depend on time.

[IntervalPointwise](LiYau/IntervalPointwise.lean) strengthens both results.
For a positive weak solution, `weak_pointwise` and `weak_pointwise_forever`
give one regular representative satisfying
$$(v_x/v)^2-v_t/v\le 1/(2t)$$
at **every** spatial point and every interior time. Here the spatial
derivative is relative to [0,1] and vanishes at the two endpoints. The
original weak solution agrees with this representative almost everywhere
in space-time.

### Davies–Gaffney and Theorem B on the interval

[IntervalDaviesEnergy](LiYau/IntervalDaviesEnergy.lean) and
[IntervalDavies](LiYau/IntervalDavies.lean) prove the weighted energy
estimate and pass to square-integrable initial data by strong continuity.
For data supported almost everywhere on E and a measurable set S at
distance at least $D\ge 0$ from E, `davies_l2` gives

$$
\int_S (P_t f)^2 \le e^{-D^2/(2t)}\int f^2,\qquad t>0.
$$

[IntervalRevKernel](LiYau/IntervalRevKernel.lean) proves the extended
integral version `dg_L2` and the double-integral bound `davies_gaffney`
of `eq:ana-Davies-Gaffney` with exponent $-D^2/(4t)$. The averaged
consequence and the initial heat-content limit give `shortTimeKernel`.
Combining this with `vKernel` gives `revKernel`, and conservation of
mass gives `cKernel`.

[IntervalPIKernel](LiYau/IntervalPIKernel.lean) constructs `piKernel`
for the killed-kernel estimates used in Proposition `prop:semigroup-PI`.
For a relative open set $U$, [IntervalSurvival](LiYau/IntervalSurvival.lean)
starts with the Neumann kernel restricted to pairs in the same component
of $U$. Each refinement composes two half-time kernels.
[IntervalKilled](LiYau/IntervalKilled.lean) proves that the decreasing
limit is measurable, symmetric, nonnegative, dominated by the Neumann
kernel and satisfies the half-time composition identity.
[IntervalDuhamel](LiYau/IntervalDuhamel.lean) uses the weak Neumann
Poisson equation to prove the mass lower bound $\chi(x)-tK$ at every
point for continuous cutoffs supported in $U$ with $|L\chi|\le K$.
[IntervalJump](LiYau/IntervalJump.lean) proves the global jump estimate.
Truncating the gradient to $U$ preserves increments within each component
almost everywhere and gives `killed_energy` with factor $2t$ for local
form data on a neighbourhood of the closure. The grid kernel can miss an
excluded endpoint, as proved in `survival_trace_obstruction` below.

[IntervalCutKernel](LiYau/IntervalCutKernel.lean) constructs `cutKernel`
for Lemma `lem:rev-cut`. [IntervalAverage](LiYau/IntervalAverage.lean)
integrates the weak Poisson equation in the form norm and identifies the
generator of the time average as $(P_{2s}f-P_sf)/s$ for integrable data.
[IntervalAverageGradient](LiYau/IntervalAverageGradient.lean) converts each
gradient bound to a Lipschitz bound before averaging, allowing the null
sets to vary with time. [IntervalGeneratorChain](LiYau/IntervalGeneratorChain.lean)
proves both composition bounds for arbitrary representatives by testing
against the derivative of the outer function times a form test. The cutoff
uses a rescaled smooth transition with bounded first and second derivatives.

[IntervalPEKernel](LiYau/IntervalPEKernel.lean) constructs `peKernel`.
[IntervalGenerator](LiYau/IntervalGenerator.lean) proves locality by
applying gradient locality twice and proves the product rule even for a
local spatial Poisson solution on a neighbourhood of the cutoff support.
[IntervalGeneratorHeat](LiYau/IntervalGeneratorHeat.lean) proves generator
commutation with heat flow and the fundamental theorem down to time zero.
The integral is finite almost everywhere by positivity, mass conservation
and Fubini. Under an integrable gradient envelope, `integrated_lip`
gives the spatial Lipschitz bound and `semigroup_int` follows.

[IntervalApprox](LiYau/IntervalApprox.lean) proves subsequential
almost-everywhere convergence of the heat energy density for generator
data. [IntervalJetGenerator](LiYau/IntervalJetGenerator.lean) gives the
Neumann equation for all time derivatives of kernel and heat sections.
[IntervalSection](LiYau/IntervalSection.lean) constructs their smooth
form lifts and proves regularity on arbitrary positive-time sets.
[IntervalLink](LiYau/IntervalLink.lean) constructs `linkKernel` for
`borelClass` and `cyKernel` using stationary harmonic solutions.
[IntervalGeometry](LiYau/IntervalGeometry.lean) proves doubling with
constant 2, `poincare_all` and `cheng_yau_all` with scale-independent
constants. It also proves `no_iiKernel` for `.unrestricted`. On the empty open set,
`IIKernel.Poisson_const` and `Poisson_ae` would accept an arbitrary
non-Borel function, contradicting `LinkKernel.Poisson_meas`.

[IntervalConvolution](LiYau/IntervalConvolution.lean) and
[IntervalGrid](LiYau/IntervalGrid.lean) prove the convolution rules for
finite survival grids. [IntervalRefinement](LiYau/IntervalRefinement.lean)
rounds each cut of a fixed subdivision to the mesh of a uniform grid.
[IntervalKilledSemigroup](LiYau/IntervalKilledSemigroup.lean) proves
`killed_semigroup` for arbitrary positive times by comparing subdivisions
and inserting a midpoint. The extended integral version `killed_ck` agrees
with the formula in `IIKernel.pU_ck` and holds for all endpoints.

[IntervalGreen](LiYau/IntervalGreen.lean) proves joint measurability in
time and space of the killed kernel. The time integral `greenKernel`
is symmetric, measurable and nonnegative. On balls with uniform survival
mass at most $\theta<1$ at time $T>0$, `green_integrable` and `green_mass`
give integrability and the Tonelli identity. The geometric bound
$T/(1-\theta)$ uses `IIKernel.green_mass_of_ck`, which isolates the
part of the existing proof that needs only a `PIKernel` and composition.

[IntervalGeneratorCore](LiYau/IntervalGeneratorCore.lean) builds compactly
supported Neumann tests by uniform cosine approximation and smooth
composition. [IntervalKilledDerivative](LiYau/IntervalKilledDerivative.lean)
proves that the killed action has the original generator on these tests.
[IntervalGreenTest](LiYau/IntervalGreenTest.lean) proves $G^U Lf=-f$ on
a ball with uniform decay for Neumann tests supported there with continuous
generator. Symmetry gives `potential_tested`. Localized cosine tests in
[IntervalGreenPatch](LiYau/IntervalGreenPatch.lean) recover the form
representative and Neumann flux. [IntervalGreenOperator](LiYau/IntervalGreenOperator.lean)
proves `green_op`, the full Borel Poisson assertion in Step 1 of
Proposition `local-poisson`.

[IntervalBorelRules](LiYau/IntervalBorelRules.lean) proves local Poisson
linearity, invariance under changes almost everywhere, continuous
representatives and the global generator equation. [IntervalNearDiagonal](LiYau/IntervalNearDiagonal.lean)
gives the all-scale lower bound with constant $e^{-4}/(2\sqrt\pi)$.
[IntervalII](LiYau/IntervalII.lean) constructs `iiKernel` and `iicKernel`
with `PoissonScope.borel`. This option requires local form membership on
open sets and a measurable replacement in the extension law. This is now the default. Theorem C and the time change proofs handle both
conventions. `ly_of_geometry` applies the compact reverse implication
of `thm:elliptic-LY` to the interval. The geometric inputs here use the
independently proved kernel estimate via weak Bakry–Émery.

[IntervalSine](LiYau/IntervalSine.lean) and [IntervalIntertwine](LiYau/IntervalIntertwine.lean)
identify the derivative of the Neumann flow with the sine kernel acting
on the initial weak derivative. [IntervalDecay](LiYau/IntervalDecay.lean)
and [IntervalBakry](LiYau/IntervalBakry.lean) prove the square-root and
quadratic Bakry–Émery estimates with constant 1 at every positive time
for every form element, including arbitrary versions. [IntervalSpectrum](LiYau/IntervalSpectrum.lean)
proves that the positive generator eigenvalues are exactly $(n\pi)^2$ for
positive integers $n$. [IntervalOptimal](LiYau/IntervalOptimal.lean)
proves that 1 is the smallest uniform contraction constant and $\pi^2$
is the greatest exponential rate with a time-independent prefactor.
`compact_decay` gives the extended integral formulation of
`eq:compact-decay`. These are direct proofs on the interval. The
abstract `CDKernel` interface requires measurable versions of all
domain elements.

[IntervalEndpoint](LiYau/IntervalEndpoint.lean) proves
`survival_trace_obstruction`. On $B(1,1)=(0,1]$ the grid construction
`killed` preserves 1 almost everywhere and has no continuous version
of that action with zero trace at 0. [IntervalExhaustion](LiYau/IntervalExhaustion.lean)
defines `partKernel` by exhaustion from inside and proves independence
of the cover. [IntervalPart](LiYau/IntervalPart.lean) proves joint
measurability, comparison, symmetry and Chapman–Kolmogorov.
[IntervalFourier](LiYau/IntervalFourier.lean) and [IntervalDifference](LiYau/IntervalDifference.lean)
give a short-time criterion for the Neumann form domain.
[IntervalSubHeat](LiYau/IntervalSubHeat.lean) bounds the row energy by
$p_t(x,x)/t$ for any symmetric nonnegative semigroup dominated by the
Neumann kernel. [IntervalPartTrace](LiYau/IntervalPartTrace.lean)
proves zero trace of the continuous representative of each exhausted
row at every excluded point, including null boundary sets.

[IntervalSubOperator](LiYau/IntervalSubOperator.lean) constructs the
symmetric L² contractions. [IntervalTraceDomain](LiYau/IntervalTraceDomain.lean)
proves zero trace from bounded short-time energy differences.
[IntervalInteriorMass](LiYau/IntervalInteriorMass.lean) gives uniform
$o(t)$ mass loss on compact subsets, and [IntervalTraceApprox](LiYau/IntervalTraceApprox.lean)
uses normal contractions to pass from compact support to zero trace.
For every open $U$, [IntervalPartForm](LiYau/IntervalPartForm.lean)
proves `part_form_iff`. The finite limit of
$\langle u-Q_tu,u\rangle/t$ exists exactly on the Neumann form elements
whose continuous versions vanish everywhere off $U$, and equals their
Dirichlet energy. `part_bilinear` recovers the polarized form.
[IntervalPartStrong](LiYau/IntervalPartStrong.lean) proves strong
continuity at zero on L²(U) by zero extension. [IntervalPartRegularization](LiYau/IntervalPartRegularization.lean)
bounds the energy after time $t>0$ by $\|u\|_2^2/(2t)$.

### Zero-trace evolution and Theorem C

`Interval.part_flow` solves the right weak evolution on all relative open sets for
supported L² initial data. `PartFlow.dissipation`, `PartFlow.contract` and
`part_representation` give uniqueness and the kernel formula for L²-continuous paths
with the right test equation and squared L² increments o(h) at positive times. The
increment assumption is part of `PartFlow`, separate from `FormData.Weak`.
`part_continuousOn` gives joint continuity of the kernel for positive times, including
at the boundary. `part_half_mass` gives survival at most 1/2 by time 2 on every proper
relative open set. `IIKernel.green_mass_of_ck_open` now applies the geometric estimate
on arbitrary open sets.

`Interval.partIICKernel : IICKernel X .borel` and `part_ly_of_geometry` now realize
Theorem C with the zero-trace semigroup. `part_duhamel` enlarges the cutoff support
inside the domain before taking exhaustion. On **every proper relative open set**
`partGreen_mass` identifies the Green mass and `partGreen_bound` bounds it by 4. For
bounded measurable supported data, `partPotential_generator` proves strong L²
convergence of the difference quotient to the datum. `partPotential_inverse` tests
against the entire zero-trace form domain and `part_inverse_unique` gives uniqueness.
`partGreen_local` recovers the local Poisson identity and `partGreen_op` supplies the
Borel spatial statement when the datum has the required local lifts. The earlier
fixed-grid package remains available for comparison.

### Integrated weak equation and initial data

`part_core_iff` identifies the form-norm closure of compactly supported tests with
`ZeroTrace`. `part_weak_representation` starts with **`form.Weak I U u` and `PartTrace
I U u`** on an open interval of times and an arbitrary relative open set. The latter
requires square-integrable form lifts on compact time windows with zero trace almost
everywhere in time. No sign, continuity, initial datum or increment bound is assumed.
Backward testing and time mollification, a common subsequence converging in the form
norm and gluing across windows produce a continuous L² path. Its jointly continuous
version is zero everywhere off U and satisfies the kernel identity at every point
between every pair of interior times. Agreement with the input holds almost everywhere
in time and space. General local solutions without this spatial boundary condition
need not follow the part semigroup.

`Interval.part_weak_iff` proves the converse as well. For measurable input on an open
time interval, the weak equation with `PartTrace` is equivalent to a continuous L²
version of the zero extension satisfying the semigroup law. `part_cauchy_exists` and
`part_cauchy_iff` solve the initial-value problem on positive times for every
supported L² datum, with uniqueness up to almost-everywhere agreement on the domain.
`PartInitial` is an essential strong trace, so changing null time slices does not
affect it. `PartVersion.stability` gives L² contraction between solutions.
`part_initial_iff_bounded` shows that an essential L² bound near zero is necessary and
sufficient for an L² initial trace, using symmetry to control the squared distance
between two times by the loss of squared norm.

### Green inverse and decay on proper open sets

[IntervalPartDecay](LiYau/IntervalPartDecay.lean) gives L² decay with
factor `exp (-t)` on **every proper relative open set**. This uniform
estimate uses one exterior point and does not claim optimality.
[IntervalPartResolvent](LiYau/IntervalPartResolvent.lean) integrates
the orbit in L² and proves the strong generator identity, symmetry and
the variational inverse on all supported L² data. For evaluation at a
fixed point, `part_row_estimate` bounds the action by
`t^(-1/2) exp(-t/2) ‖a‖₂`. The bound is integrable on positive times.

[IntervalPartGreenValue](LiYau/IntervalPartGreenValue.lean) proves that
the kernel integral itself gives the continuous zero-trace version of
this inverse, bounded everywhere by the L² norm of the datum.
[IntervalGreenContinuous](LiYau/IntervalGreenContinuous.lean) proves
pointwise time integrability even on the diagonal, `0 ≤ partGreen ≤ 1`,
joint continuity and a square-root modulus in each spatial variable.
For integrable data `partGreen_L1` gives a continuous potential with
zero exterior values, supremum bound and Hölder constant at most the
L¹ norm. The variational identity above is proved for L² data.

[IntervalScore](LiYau/IntervalScore.lean) constructs `scoreKernel`.
Theorem `theoremB_common` proves both parts of
`thm:main-semigroup-gradient` with one time-independent constant.
The Gaussian bound holds for the continuous column derivative at every
point, including both endpoints. The form-domain estimate holds spatially
almost everywhere for each positive time.

[IntervalPoincare](LiYau/IntervalPoincare.lean) proves the truncated
gradient test and constructs `weightedKernel`. The proof of
[`local_closed`](LiYau/IntervalClosed.lean) uses cutoff estimates in the
graph norm and Fatou's lemma on an exhaustion of each relative open set.
[IntervalTKernel](LiYau/IntervalTKernel.lean) uses the differentiated
cosine series to give a jointly measurable kernel gradient and uniform
energy continuity of the kernel columns. This completes `Interval.tKernel`.

[`Interval.theoremB`](LiYau/IntervalTheoremB.lean) proves the quasi
Bakry–Émery estimate of `thm:main-semigroup-gradient` (b) for every
form-domain function and every positive time, spatially almost everywhere.
It uses the bounded continuous representative of each interval form
element, with the time-independent constant `TKernel.CB (1/2) 1 (thetaA (1/2))`.

[IntervalVariance](LiYau/IntervalVariance.lean) proves finite heat energy,
the square and product rules for the energy density, and L² continuity at
zero and at positive times. [IntervalPairTime](LiYau/IntervalPairTime.lean)
differentiates the variance pairing for integrable data on both heat flows.
The Neumann integration-by-parts identity `poisson_pair` applies to pairs
in the generator domain. [IntervalHeatPoisson](LiYau/IntervalHeatPoisson.lean)
proves `heat_poisson` for all integrable data by integrating kernel rows in
the form norm. At every positive time, the generator of the heat flow is
its time derivative. [IntervalVKernel](LiYau/IntervalVKernel.lean) combines
these identities in `heat_pair_deriv` and constructs `Interval.vKernel`.

Theorem `Interval.weak_bakry_emery` gives the gradient estimate
`eq:iii-gradient` for all positive times and all bounded Borel functions.
For $|f|\le M$, the bound is $CM/\sqrt{2t}$ spatially almost everywhere,
with the same $C$ as in `Interval.theoremB`.

### Local equations on the reflecting interval

[IntervalLocalPoisson](LiYau/IntervalLocalPoisson.lean) proves
`local_poisson_iff` for relative open sets and `ball_poisson_iff` for balls.
On every smaller concentric ball the weak gradient has an absolutely
continuous representative with derivative equal to the Poisson right-hand
side almost everywhere. The flux vanishes at each included endpoint of
[0,1]. No boundary condition is imposed at an interior edge of the ball.

[IntervalClass](LiYau/IntervalClass.lean) constructs `Interval.localClass`.
Theorems `accepts_regular` and `accepts_poisson` connect the integrated form
definitions to this class. For form elements `spatial_iff` gives both
directions of the Poisson identification. The proof of the slice equation
(`eq:slice-equation`) works at every interior time for regular solutions
(`def:regular-solution`).

For an integrated weak solution, `local_approx_ae` constructs regular
approximations on expanding time windows with a subsequence converging
almost everywhere on the interior cylinder. Given a continuous version,
`local_approx` supplies one locally uniformly convergent sequence for all
smaller cylinders. Theorem `weak_phi` transfers any regular parabolic
Harnack inequality to weak solutions with the same constant and scale.

### Local Harnack and Li–Yau estimates at every interval scale

The interval results below prove the bounds in Theorem D
(`thm:local-characterizations`) directly from the Neumann form. Balls use
the relative metric of [0,1], so each result includes balls meeting a
reflecting endpoint and balls covering the entire space.

| Estimate | Lean declaration in `LiYau.Interval` | Constants and scope |
|---|---|---|
| Poisson, `eq:local-poisson` | [`weak_poisson_estimate`](LiYau/IntervalPE.lean) | 8, with essential bounds on both the unknown and the measurable datum |
| Harnack, `eq:local-PHI` | [`regular_phi`](LiYau/IntervalHarnack.lean), [`integrated_phi`](LiYau/IntervalLocalEstimate.lean) | $e^{2162}$, pointwise for regular solutions and with essential comparisons for integrated solutions |
| Same-point and gradient bounds, part (b) | [`regular_HG`](LiYau/IntervalLocalEstimate.lean) | $b=3$, $\eta=1/8$, $C_H=e^{2162}$, $C_\Gamma=64 C_H(1+\theta_0(3,C_H))$ |
| Local Li–Yau, part (c) | [`regular_local_li_yau`](LiYau/IntervalLocalEstimate.lean) | $C=5760$, $\delta=2$, spatially a.e. at each time in the final $R^2/16$ window |
| Integrated weak solutions | [`local_weak_li_yau`](LiYau/IntervalLocalEstimate.lean) | Same $C,\delta$ on the open cylinder of radius $R/4$, a.e. in space-time |
| Pointwise weak estimate | [`local_weak_every_time`](LiYau/IntervalEveryTime.lean) | Same constants at every point of the smaller open cylinder for the classical derivative, spatially a.e. at each time for the form density |

The proof of `regular_phi` uses the continuous spatial flux and its time
derivative from [IntervalMixed](LiYau/IntervalMixed.lean).
[IntervalBernstein](LiYau/IntervalBernstein.lean) applies a maximum principle
to the weighted quantity $(u_x/u)^2-2u_t/u$. Moving the cutoff centre slightly
into the interval excludes a positive maximum at a physical endpoint.
[IntervalLine](LiYau/IntervalLine.lean) differentiates along a space-time
line. Integrating the bound and letting an added positive constant tend to
zero gives the comparison for nonnegative solutions. These constants are
explicit and have not been optimized.

For `form.Cylinder s o R u`, the weak estimate supplies a strictly positive
continuous version on the open cylinder, its jointly continuous time
derivative and a jointly measurable, locally integrable version of the log
energy. [`EnergyStructure.transfer_local`](LiYau/FormLocalFoundations.lean)
makes this transfer available independently of a `LinkKernel` construction.

### Regular representatives and domain conventions

[`weak_regular`](LiYau/IntervalWeakRegular.lean) proves `form.RegularOn`
for continuous weak solutions of either sign. Every admissible spatial
cutoff gives a smooth path in the form norm. The proof first obtains
continuity of the form lifts and then identifies their derivatives by
integration and injectivity of the inclusion into L².
[`regular_version`](LiYau/IntervalRepresentative.lean) starts from
nonnegative integrated weak data alone. It produces one regular version
whose time derivatives of all orders solve the classical Neumann equation
on the open product, with zero flux at any included reflecting endpoint.

[`no_link_accepts_regular`](LiYau/IntervalCompatibility.lean) proves
that no `LinkKernel` on this interval can satisfy `form.AcceptsRegular G.S`.
Regularity on a product leaves values outside it arbitrary. In particular
on the empty product it accepts any function, while `Poisson_meas` would
force every such slice to be Borel on the full interval.
[IntervalBorel](LiYau/IntervalBorel.lean) instead proves `accepts_extension`
for canonical zero extensions. This class satisfies PHI, PE, local Li–Yau,
Poisson measurability, restriction and local energy finiteness.
The interval `linkKernel` uses this Borel class.

### Time regularity on open sets

[`Interval.gevrey_version`](LiYau/IntervalGevrey.lean) starts with
`form.Weak I U u` and almost-everywhere nonnegativity on the open product.
It gives a nonnegative weak representative $v$ with jointly continuous time
derivatives of all orders. On the half-cylinder inside each closed cylinder
of radius $r$ in the product, the same $M$ works for every $k\ge 0$ in

$$
 |\partial_t^k v| \le M
 \left(32 e^2\theta_0(3,e^{2162})/r^2\right)^k (k!)^2.
$$

[`Interval.time_regular`](LiYau/IntervalTimeRegularity.lean) and
`Interval.time_gevrey` also apply to signed weak solutions given a continuous
version. [FormTimeSmooth](LiYau/FormTimeSmooth.lean) passes successive time
derivatives through locally uniform approximation. [FormTimeBounds](LiYau/FormTimeBounds.lean)
applies the first-derivative estimate on nested cylinders.

## Weak solutions from a Dirichlet form

`FormData μ F` uses a continuous map from the form domain F to L²(μ) and a
continuous bilinear energy pairing. For a strongly local symmetric regular
Dirichlet form, take F complete with the graph norm and assume
`FormData.IsDirichlet`. Its conditions include the Markov truncation,
the two core density properties and strong locality. Several proofs need
only a subset of these hypotheses.

On open time intervals and spatial open sets, `FormData.Weak` uses compact
time windows and relatively compact spatial patches. The theorem
`weak_iff_tests` recovers the integrated test identity for the original
solution and any local F-valued representative. Spatial tests vanish a.e.
outside a compact subset of the patch. The time tests are smooth with
support inside the window. `lift_iff_local` justifies extending representatives
by zero in time. For a spatial cutoff χ supported in the patch that
acts boundedly on F, `Weak.cutoff_derivative` constructs χu in L²(J;F)
with distributional time derivative in L²(J;F*). Its value on φ is
−ℰ(u,χφ), computed using the local lift.

`Weak.approximants` constructs time mollifications from the equation and
a continuous version. They converge locally uniformly. On each smaller
box all time derivatives are eventually jointly continuous weak solutions
with smooth F-valued lifts. Under `FormData.Compatible`, the inclusion into L²
identifies form elements with local-domain functions of integrable energy
density and recovers their energy by integration. Continuous compactly
supported local-domain functions lift to F. With these identifications,
`Compatible.multiplier` proves bounded Lipschitz multiplication on F by
core approximation. Hence `Weak.regular_approx` supplies `RegularOn`,
including smooth F-valued lifts after spatial cutoff.

`smoothTime_L2` proves strong convergence in L² of time with values in F.
For a continuous strictly positive solution on an open cylinder,
`Weak.log_energy_compact` proves local integrability of Γ(log u) and L¹
convergence of the mollified log energies on every compact subset. This
lemma takes jointly measurable densities as inputs. For the direct proof,
`Compatible.joint_density` constructs versions for measurable form-valued
paths by fast simple approximation. `Weak.log_versions` and
`Weak.log_subsequence` apply this on interior boxes. `Weak.cylinder_density`
gives one measurable function agreeing with the spatial Γ(log u) for almost
every time and then almost every point. Only interior agreement matters.

### Direct results under kernel Li–Yau

The following proofs use the existing `LinkKernel` analytic inputs on a
proper second-countable geodesic space with Borel measure, a complete
form domain, `IsDirichlet`, `Compatible`, `AcceptsRegular` and
`AcceptsPoisson`. They do not require `WeakSolData`, weak PHI, a
resistance estimate, or a continuous representative as input.

- `LinkKernel.weak_foundations` and `weak_foundations_forever` start
  from the integrated equation and a.e. positivity on a nonempty space.
  For A, δ > 0 and Λ ≥ 0 they give a strictly positive continuous version,
  a single nonzero regular initial measure, a continuous time derivative,
  and the log estimate with the original constants at every interior time
  for almost every spatial point.
- `LinkKernel.localChar_i_iff_a_form` proves Theorem D(a). For the reverse
  implication regular solutions on closed cylinders must satisfy the
  integrated equation on an open product neighborhood.
- `LinkKernel.local_weak_foundations` proves the forward weak conclusion
  of D(c) under kernel LY with Λ = A/R₀². Uniformly for 0 < R ≤ R₀,
  the selected log density g is locally integrable and
  g − δ ∂ₜv/v ≤ C/R² holds product-a.e. on the open quarter cylinder.
- `LinkKernel.localChar_i_iff_c_form` makes this weak conclusion equivalent
  to kernel LY for finite R₀ > 0, with C > 0 and δ ≥ 1. The converse
  assumes each regular solution on a closed cylinder satisfies
  `D.RegularOn` on an open product neighborhood. This includes smooth
  form-valued lifts after spatial cutoff. `LinkKernel.locLY_of_form`
  recovers the regular estimate with unchanged constants at every time
  in (s − R²/16, s], including s. The spatial null set may vary with time.

## Initial measure for positive weak solutions

`W.OnStrip T u` tests `W.Weak` on every interior cylinder in each translated time
coordinate. This makes the time translations explicit because the abstract predicate
does not include a translation law. For `FormData.PositiveWeak`, `PositiveWeak.cylinder` derives all
translated local equations. `LinkKernel.form_representation`,
`form_representation_forever` and `form_positive_LY` use the existing
`WeakSolData` with the explicit identification `W.Weak = D.Cylinder`.

A direct finite-strip route uses `LinkKernel.positive_form_representation`
and `LinkKernel.positive_form_LY`. Given the kernel LY hypotheses above,
`D.PositiveWeak T u` and a continuous representative v, `form_strict_pos`
derives strict positivity of v by Harnack comparison. These theorems use
a complete form domain, `D.IsDirichlet`, `Compatible` and `D.AcceptsRegular`
(the kernel's solution class accepts `RegularOn` solutions on open
neighborhoods). They require neither a `WeakSolData` instance nor
joint measurability of log energies.
`representation_from_form_forever` treats an already strictly positive
continuous representative on the infinite strip.

Under `D.WeakPHI r₀ C` with both parameters positive,
`FormData.Weak.continuous_version` constructs v on any open product
for a nonnegative integrated solution. The measure must be locally finite
with full support on a locally compact second-countable metric space
with its Borel σ-algebra. Weak PHI compares almost every early point to
almost every late point for solutions on a neighborhood of the closed
cylinder, as in `eq:local-PHI` (time endpoints omitted as null).
Applying it to u−a and b−u reduces the essential range width by a factor
1−1/C. `Weak.positive_version` gives a strictly positive continuous weak
solution for a.e. positive input. `Cylinder.version` specializes to the
open cylinder.

With the same form and kernel identifications as above,
`LinkKernel.form_LY_of_weakPHI` constructs this representative, its
initial measure and its Li–Yau estimate on a finite strip.
`form_representation_forever_of_weakPHI` constructs one measure for all
positive times.

### From regular to weak Harnack comparison

`FormData.weakPHI_of_regular` preserves the radius range and comparison
constant in Definition `def:hub`(a). Its extra spatial hypothesis,
`D.EllipticContinuity`, concerns a sequence of form elements on any ball.
If each successive element is the weak Laplacian of the preceding one
against every compactly supported form test, the first must have a
continuous version there. Under kernel LY, `LinkKernel.elliptic_of_LY` proves this
condition using `Compatible` and `D.AcceptsPoisson G.S`. The latter
identifies the spatial test equation ℰ(a,φ) + ⟨b,φ⟩ = 0 on a ball with
a sufficient condition for the kernel's Poisson predicate on (a,b).
Localization yields a sequence of heat equations with cutoff errors
supported away from the smaller ball. Integrating in time repeatedly
improves the local heat bounds until the essential oscillation tends to
zero. This argument uses regular PHI from kernel LY and avoids weak PHI.

The proof uses Baire category to obtain local control of these versions.
Time convolution gives such a sequence through the slice equation for
every derivative. Testing spatial averages preserves nonnegativity, and
strong convergence in the form norm gives one a.e. convergent subsequence
on the open cylinder. Regular PHI on smaller cylinders then passes to the
limit without assuming a continuous version of the original solution.

`LinkKernel.form_weakPHI_of_LY` applies this argument to the regular PHI
from kernel LY. Under the form and kernel identifications above and
`D.EllipticContinuity`, `form_LY_of_elliptic` gives the finite-strip
conclusions and `form_representation_forever_of_elliptic` gives the
infinite-time representation. These results have no `WeakSolData`
argument. For forms satisfying a local resistance bound on core
functions, `FormData.elliptic_of_resistance` proves the spatial hypothesis.
This bound requires a constant on each ball such that
|f(x) − f(y)|² ≤ C ℰ(f,f) for all points of that ball and all continuous
compactly supported form elements.

The proof derives evolution between positive times by Harnack comparison and a
cutoff estimate. It obtains a regular measure from the limit of compactly supported
tests along an ultrafilter at zero. A later heat kernel controls the tails when
recovering each heat-kernel integral. The initial measure may have infinite mass.
`LinkKernel.stripRep` supplies the older `PosSolRep` interface used by
`EntropyKernel.positive_LY_weak` for this predicate.

## Paper labels and additional Lean names

This historical cross-reference includes conditional results. In particular,
entries using `LinkKernel` and unrestricted Poisson extensions should be read
with [the interface restrictions](LiYau/PoissonCompatibility.lean). Use the
[current index](docs/MANUSCRIPT.md#statement-index) for the release proofs.

For A–E use the main theorem table above. This index also lists historical intermediate proofs. In particular, `LinkKernel` with `AcceptsRegular` is incompatible on nontrivial geodesic Borel spaces. The older `localChar_i_iff_a_form` and `localChar_i_iff_c_form` have this restriction.

Labels of `tex version/Li_Yau_formalized.tex`, in order. The entries for Sections 7–8 and Appendix A specify the geometric and PDE inputs still used.

| Label | Lean |
|---|---|
| Definition `def:LY` | `HeatKernelSpace.LY` |
| Theorem `thm:geometry` | (a) `GradientKernel.conservative`; (b) `volume_growth'`, `volume_entropy`; (c) `gaussian_lower_paper'`, `gaussian_lower`, `GaussianKernel.gaussian_upper_explicit`, `gaussian_upper_eps`; (d) `PoincareKernel.poincare_A`, `poincare_A_K` |
| Theorem `thm:main-semigroup-gradient` | (a), (b) with one constant: `gradient_gaussian_main`, `theoremB_main`, `theoremB_F_main`; (a) `ScoreKernel.gradient_gaussian_explicit`, `gradient_gaussian`; (b) `TKernel.theoremB` (bounded Borel `f ∈ 𝓕_loc`), `DKernel.theoremB_F` (all `f ∈ 𝓕`) |
| Theorem `thm:elliptic-LY` | `theoremC_i_iff_ii` (`IIKernel`), `theoremC_i_iff_iii`, `theoremC_i_iff_iv`, `theoremC_i_iff_v`, `theoremC_i_iff_vi` (`LinkKernel`), `LinkDKernel.theoremC_i_iff_vF`, `theoremC_i_iff_viF` (every `f ∈ 𝓕`); `*_unif`, `*_scale_invariant` |
| Ornstein–Uhlenbeck remark after `thm:elliptic-LY` | `LiYau.OU.counterexample`, `OU.no_bound`, `OU.volume_ratio` |
| Definition `def:hub` | `FormData.WeakPHI` (integrated equation), `SolClass.PHI` (regular solutions), `SolClass.WeakSolData.PHIwn` (nonnegative weak solutions), `PHIw` (positive weak solutions), `SolClass.PE` |
| Theorem `thm:local-characterizations` | `LinkKernel.localChar_a_scale_invariant`, `LinkKernel.localChar_b_scale_invariant`, `LinkKernel.localChar_i_iff_a`, `localChar_i_iff_a_weak`, `localChar_a_scale_invariant_weak`, `LinkKernel.localChar_i_iff_b`, `LinkKernel.localChar_i_iff_c`, `LinkKernel.localChar_i_iff_c_form`, `LinkKernel.locLY_of_form`, `SolClass.HG_locLY`, `locLY_kernel`, `LinkKernel.locLY_to_i` |
| Theorem `thm:intro-Li` | `Stratification.gradient` with dimension-only constant for Carnot groups, `Hormander.nilpotent_gradient` for connected nilpotent groups, `Hormander.gradient_global` under global doubling. [Hormander.polynomial_gradient](LiYau/LiePolynomial.lean) for every connected Lie group of polynomial growth. |
| Lemma `lem:Lipschitz-calculus` | (b) `FormData.Compatible.multiplier`; (a), (c) fields `EnergyStructure.lipschitz`, `slope` (group A); (gradient-test) field `PoincareKernel.test_fn` (B) |
| Lemma `lem:kernel-L2` | Proved for the constructed flow from Assumption (c) in `FormKernelRows`, `FormKernelJet`, `FormKernelTime`. Abstract interfaces still expose fields. |
| Lemma `lem:Davies-Gaffney` | `davies_L2`, `intrinsic_dg`, `Kernel.dg_avg`, `Kernel.dg_short` |
| Lemma `lem:kernel-from-VD-PI` | [`kernel_from_VD_PI`](LiYau/FormKernelExistence.lean) for general complete intrinsic spaces, including joint continuity and everywhere positivity. |
| Lemma `lem:kernel-gradient` | (a) fields `TKernel.{Gk, Gk_meas, Gk_version}` (B); (b) `TKernel.grad_rep_cpt` (from field `kernel_ucont`, Lemma `kernel-L2`(a)), `TKernel.floc_P`, `floc_P_all`; (c) `TKernel.grad_rep` |
| Definition `def:weak-solution` | `FormData.Weak`, `FormData.weak_iff_tests`, `FormData.lift_iff_local`, `FormData.Weak.cutoff_derivative` |
| Lemma `lem:Harnack-form` | `LiYau.harnack_of_LY`, `LiYau.LY_of_harnack`, `LiYau.LY_iff_harnack`, `HeatKernelSpace.positive_LY` |
| Corollary `cor:kernel-Harnack` | `HeatKernelSpace.LY_iff_kernel_harnack`, `kernel_harnack_of_LY`, `EntropyKernel.time_gauss`, `deriv_dom`, `dom`, `positive_regular` |
| Remark `rem:small-times` | `HeatKernelSpace.LY_of_small_times`, `harnack_shift`, `LY_shift` |
| Lemma `lem:LY-delta-lower-bound` | `ShortTimeKernel.one_le_delta`, `one_le_delta_real`, `comparison`, `inner_le` |
| Lemma `lem:ana-gradients` | `GradientKernel.fisher`, `GradientKernel.Hk_integral`, `GradientKernel.KT`, `KT_symm`, `KT_lintegral` |
| Corollary `cor:SD-LY` | `TKernel.smoothing`, `Gk_le_Hk` |
| Lemma `lem:first-variation` | `GradientKernel.tendsto_zero`, `cauchy_bound`, `GradientKernel.first_variation`, `PoincareKernel.first_variation_F` |
| Proposition `prop:ana-moment` | `GradientKernel.moment` |
| Lemma `lem:on-diagonal` | `HeatKernelSpace.half_mass_in_ball`, `on_diagonal` |
| Lemma `lem:ana-local-PI` | (ana-pointwise-PI) `PoincareKernel.median_pointwise` (with `kernel_lower_ball`, `median_side`); (ana-weak-PI) `PoincareKernel.local_PI` (via `pointwise_oscillation`) |
| Lemma `lem:remove-dilation` | `LiYau.remove_dilation`, `exists_chain`, `term_bound`, `weighted_holder_tsum`, `lintegral_F_le`, `PIKernel.semigroup_PI`, `unifLocDoubling_of_doubling`, `lebesgue_chain'` |
| Lemma `lem:phi-interpolation` | `Φ(v) = v²`: derivative step `VarianceData.var_deriv` (theorem, from `pair_deriv`, `Γb_sq`, `Γb_mul`), endpoint limits `VKernel.{var_lim0, var_limt}` (theorems, from `l2_cont0`, `l2_cont`, `P_memLp`) and `EntropyKernel.entropy_deriv` (`Φ = F_ε`, now a theorem); integrated in `VarianceData.variance_sub`, `EntropyKernel.time_deriv_entropy` |
| Lemma `lem:variance-subcommutation` | `VarianceData.variance_sub`, `var_nonneg`, `lintegral_sq_le_of_mass`, `variance_sub_sqrt`, `VarianceData.vi_to_wBE`, `vq_to_wBE` |
| Lemma `lem:bridge` | `BridgeKernel.bridge_tendsto_zero`, `bridge_tendsto_t`, `tendsto_approx` |
| Lemma `lem:bridge-estimates` | (a) `BridgeKernel.bridge_fisher`, `bridge_deriv_bound`; (b) `EntropyKernel.sup_kernel`, `EntropyKernel.time_deriv_entropy` |
| Lemma `lem:log-time-kernel` | `BridgeKernel.log_time_lower`, `bridge_lipschitz`, `dist_le_bridge`, `EntropyKernel.log_time_upper`, `EntropyKernel.time_gauss`, `deriv_dom`, `dom`, `positive_regular` |
| Corollary `cor:score` | `EntropyKernel.score` |
| Lemma `lem:bounded-data` | `TKernel.Gk_dom`, `Gk_nonneg`, `rep_const`, `TKernel.bounded_data_c`, `bounded_data_c_all`, `floc_P_all`, `tendsto_P` |
| Lemma `lem:weighted-heat-Poincare` | `BKernel.weighted_local`, `BKernel.weighted_poincare_of_step1`, `WKernel.step1_cut`, `WKernel.step1`, `WKernel.weighted_poincare` |
| Equation `eq:representation` | `LinkKernel.weak_foundations`, `LinkKernel.weak_foundations_forever`, `LinkKernel.form_representation_forever_of_elliptic`, `LinkKernel.form_LY_of_elliptic`, `LinkKernel.form_LY_of_weakPHI`, `LinkKernel.form_representation_forever_of_weakPHI`, `LinkKernel.positive_form_representation`, `LinkKernel.representation_from_form_forever`, `LinkKernel.weak_representation`, `LinkKernel.weak_representation_forever` |
| Proposition `prop:positive` | `LinkKernel.weak_foundations`, `LinkKernel.weak_foundations_forever`, `LinkKernel.form_LY_of_elliptic`, `LinkKernel.form_LY_of_weakPHI`, `LinkKernel.positive_form_LY`, `LinkKernel.positive_LY_strip`, `LinkKernel.positive_LY_forever`, `EntropyKernel.positive_LY_weak`, `HeatKernelSpace.positive_LY`, `EntropyKernel.time_gauss`, `deriv_dom`, `dom`, `positive_regular`, `EntropyKernel.positive_LY_of_rep` |
| Proposition `prop:compact-abstract` | `CDKernel.compact_abstract`, `TKernel.compact_abstract_a_of_short_time`, `GradientKernel.compact_spectral_theorem`, `CDKernel.compact_abstract_b_spectral`, `CDKernel.gradient_rate_le_eigenvalue` |
| Definition `def:regular-solution` | `SolClass.Sol` and its fields, `FormData.RegularOn`, `FormData.Weak.regular_approx`, `FormData.SmoothLift.lipschitz_cutoff` |
| Lemma `lem:temporal` | `LiYau.temporal`, `temporal_center`, `SolClass.temporal_sol_at` |
| Proposition `prop:local-mechanism` | `LiYau.local_mechanism` |
| Lemma `lem:backward-harmonic` | `SolClass.bh_H`, `bh_H'`, `bh_G`, `temporal_sol` |
| Proposition `prop:hub-LY` | (a) regular solutions `SolClass.hub_regular`; weak solutions `LinkKernel.local_weak_foundations`, `SolClass.hub_weak`, `hub_weak_gen`, `weak_of_LY` (with `dt_bound`, `deriv_of_approx`, `locLY_weak`, `WeakSolData`); (b) `SolClass.hub_kernel` |
| Lemma `lem:rev-vol` | `LiYau.rev_vol1`, `rev_vol2`, `rev_vol3`, `vol_step`, `vol_iter`, `PIKernel.semigroup_PI`, `unifLocDoubling_of_doubling`, `lebesgue_chain'` |
| Lemma `lem:local-PHI` | `CYKernel.elliptic_harnack` |
| Lemma `lem:rev-SD` | `ShortTimeKernel.dg_point`, `ShortTimeKernel.annulus_bound`, `annulus_lint`, `ShortTimeKernel.tail_bound`, `cover_annuli`, `RevKernel.tail_of_wBE`, `moment_of_wBE`, `hLip_of_wBE` |
| Lemma `lem:rev-cut` | `CutKernel.rev_cut`, `TKernel.P_clamp_continuous` |
| Proposition `prop:semigroup-PI` | `LiYau.avg_overlap`, `CutKernel.semigroup_PI_iii` |
| Lemma `lem:rev-resolvent` | `PEKernel.rev_resolvent`, `PEKernel.local_grad`, `PEKernel.resolvent` |
| Proposition `prop:smoothing-poisson` | `PEKernel.local_grad`, `LinkKernel.poisson_est`, `CYKernel.cheng_yau`, `LiYau.absorption_step`, `absorption` |
| Proposition `prop:local-poisson` | Steps 1–5 `IIKernel.kill_mass`, `bounded_CY`, `replacement`, `lipschitz_lebesgue`, `PE_ii`; Step 6 `IIKernel.PE_extend`, `IICKernel.osc_bound`, `poisson_sg`, `ii_to_i_unif_gen` |
| Corollary `cor:bounded-time-change` | `Weight.bounded_time_change`, `Weight.bounded_time_change_global`, `Weight.scale_invariant_iff` |
| Proposition `prop:intrinsic-id` | [VectorForm.SmoothDensity.intrinsic](LiYau/VectorSmoothDensity.lean) for global smooth vector fields with smooth positive density and the polar speed on absolutely continuous paths. [ControlDistance.intrinsic](LiYau/VectorIntrinsic.lean) treats differentiable control arcs separately. [DiffusionSymbol.intrinsic](LiYau/SymbolMetric.lean) constructs the regular strongly local closure and identifies the intrinsic distance for a smooth nonnegative symbol with smooth positive density, without a factorization hypothesis. |
| Corollary `cor:BG-LY` | [DiffusionSymbol.cd_li_yau](LiYau/SymbolCorollaries.lean) gives the pointwise estimate from generalized CD, commutation and the standing analytic hypotheses above |
| Corollary `cor:BG-Poincare` | [DiffusionSymbol.cd_poincare](LiYau/SymbolCorollaries.lean) and [cd_uniform](LiYau/SymbolCorollaries.lean) for functions smooth near the closed ball, with the same inputs |
| Lemma `lem:DG-local` | [VectorForm.LocalInterior.dg_local](LiYau/VectorLocalLY.lean) from the patchwise DG interior estimates of orders zero and one. [DGOrders.uniform](LiYau/VectorDGOrders.lean) and [SmoothDensity.dg](LiYau/VectorChartInterior.lean) reduce these to the two estimates for an individual Euclidean solution in dimension at least three. [Signature.dg08](LiYau/SignatureInterior.lean) supplies them. |
| Proposition `prop:Hormander-local-LY` | [SmoothDensity.local_hormander](LiYau/VectorHormanderAll.lean) proves the estimate for positive classical solutions under bracket generation. [SmoothDensity.local_weak_hormander](LiYau/VectorOpenHormander.lean) covers positive integrated weak solutions on open rectangles. |
| Theorem `thm:compact-LY` | [SmoothDensity.compact_hormander](LiYau/VectorHormanderAll.lean) proves both parts at arbitrary bracket length, including optimality of the gradient decay rate. |
| Proposition `prop:homogeneous-LY` | [VectorForm.weighted_smooth_kernel](LiYau/VectorBracketJoint.lean) constructs the jointly smooth kernel. [weighted_all](LiYau/VectorWeightedAll.lean) proves both parts at arbitrary bracket length, including the global estimate for smooth representatives of positive weak solutions. |
| Example `ex:Grushin` | [grushin_all](LiYau/VectorGrushin.lean) and [martinet_all](LiYau/VectorMartinet.lean) |
| Theorem `thm:Lie-groups` | `Hormander.estimates` (a), `Hormander.entropy` (c). [Hormander.characterization](LiYau/LieCharacterization.lean) proves (b) for polynomial upper growth, including the smooth and weak converses. |
| Proposition `prop:Carnot-LY` | `Stratification.local_cylinder` and `Stratification.estimates` directly from algebraic stratification |
| Corollary `cor:poly-gradient` | `Hormander.gradient` (a), `Hormander.polynomial_gradient` (b), `Stratification.gradient` (c) for the full form domain and pointwise on smooth compact data |
| Lemma `lem:tree-form` | [TreeDirichlet](LiYau/TreeDirichlet.lean), [TreeAbsolute](LiYau/TreeAbsolute.lean), [TreeGamma](LiYau/TreeGamma.lean), [TreeIntrinsic](LiYau/TreeIntrinsic.lean) |
| Theorem `thm:tree-linear` | [TreeLinear](LiYau/TreeLinear.lean), [TreeAhlfors](LiYau/TreeAhlfors.lean), [TreeWeak](LiYau/TreeWeak.lean) |
| Lemma `lem:tree-CY` | `Radial.cheng_yau`, `Radial.bounded_harmonic` |
| Example `ex:finite-graphs` | `Network.estimates` in [GraphEstimate](LiYau/GraphEstimate.lean) |
| Proposition `prop:euclidean-books` | `Book.euclidean_books` in [BookTheorem](LiYau/BookTheorem.lean) |
## Proof notes (routes that differ from the text)

* For the control metric, [VectorBracketAccessible](LiYau/VectorBracketAccessible.lean)
  uses a reachable slice of maximal dimension. A transverse field would increase the
  dimension. Tangency passes to brackets, so full bracket rank makes the slice open.
  [VectorTravelDistance](LiYau/VectorTravelDistance.lean) identifies the resulting
  travel time with the infimum of integrated polar speed bounds on absolutely continuous paths.
* For weighted dilations, [VectorTriangularScaling](LiYau/VectorTriangularScaling.lean)
  uses local Lipschitz continuity at the origin to prove that component $i$ depends
  only on coordinates of weight strictly below $\sigma_i$. The Picard iterates then
  stabilize, which gives smooth dependence on time and initial data without a general
  smooth-dependence theorem for ODEs.

* Lemma `Harnack-form` (1) ⇒ (2): instead of differentiating `r ↦ f(r, γ(r))` a.e. (Rademacher),
  a right lower Dini derivative is bounded and Mathlib's comparison lemma
  `image_le_of_liminf_slope_right_le_deriv_boundary` is used.
* Remark `small-times`: for `t ≥ t₀` take `s = t₀t/(t+t₀)`, `a = t − s`, so that
  `A/s = A/t₀ + A/t`; the Harnack inequality for `(s,y) ↦ p_{a+s}(x,y)` is integrated against
  `p_a(x,·)`.
* Lemma `LY-delta-lower-bound`: (LY-delta-comparison) from Lemma `Harnack-form` between `ct < t`;
  `δ ≤ 0` is handled by time reversal (`DeltaNeg.lean`). Davies–Gaffney is used in averaged form.
* Lemma `ana-local-PI`: the truncation step is not needed (Schur's test in `[0,∞]`). Lemma
  `remove-dilation`: the chain of centres is built from the geodesic step property; small balls
  are closed balls, so Mathlib's Lebesgue differentiation applies; a comparison of measures
  replaces the maximal function.
* Lemma `log-time-kernel`: lower bound by an approximate-identity argument (`tendsto_approx`) and
  comparison with an explicit `B(s)`; upper bound (Lemma `bridge-estimates`(b)) without Tonelli,
  via `Ψ_n' ≥ 0` (`entropy_deriv`) and dominated convergence.
* Lemma `variance-subcommutation` and Theorem C, (v) ⇒ (vi): squaring is done in `[0,∞]`
  (Hölder for `p_s(x,·)` of mass `≤ 1`); the a.e. inequality comes from integrals over sets of
  finite measure.
* Proposition `local-mechanism`, Step 2: right-endpoint Riemann sums (`SolClass.riemann`) are
  compared with the integral using that the bound `σ^{−1/2}w(s)` is nonincreasing
  (`riemann_le`).
* Lemma `rev-SD`(b): the bound is kept as an explicit series.
* Proposition `compact-abstract`, Step 1. Integration by parts with the constant one
  and strong L² continuity give conservation of mass. On nonempty compact spaces let
  `m = min p₁ > 0`. For `1 ≤ t ≤ 2` we have `p₂ₜ ≥ m`. Integrating the inequality
  `m (g(x) − g(y))² ≤ p₂ₜ(x,y) (g(x) − g(y))²` for mean-zero `g` gives
  `‖Pₜg‖₂² ≤ (1 − m μ(X)) ‖g‖₂²`. This yields the rate `λ = m μ(X)/4` on that
  interval. The semigroup property doubles the time, and self-adjointness with
  Young's inequality halves it. The resulting bound holds for every positive time
  with prefactor one.
* For the sharp rate, Arzelà–Ascoli gives compact closure of the time-one image of
  the mean-zero L² unit ball in the uniform norm. If `u` maximizes the squared
  L² norm on this closure and `M = ‖u‖₂²`, self-adjointness gives
  `M² ≤ ‖P₁u‖₂² ≤ M²`. Strong continuity on a centered distance function
  gives `M > 0` on a nontrivial space. The previous gap gives `M < 1`.
  Iteration and halving give the rate `−log(M)/2` at all times. Equality
  gives a continuous eigenfunction. The strong right derivative at zero
  defines the L² generator eigenvalue equation in `PositiveEigenvalues`.
  Differentiating conservation of mass and the squared norm estimate rules
  out smaller positive eigenvalues. `centeredOp_norm` proves `eq:spectral-gap`.
* For optimality in `eq:compact-decay`, smoothing gives form-domain membership.
  Compact Poincaré gives positive energy. Applying L² contraction to the square
  root of the energy density excludes any larger gradient rate.
* Proposition `compact-abstract`, Step 2: the time derivative by differentiating the semigroup
  identity under the integral.
* The direct bounded time change uses the same underlying set with two compatible metrics. The older `TimeChange` interface uses a measurable equivalence.

## Repository

* `LiYau/` — the library (`LiYau.lean` imports it); `LiYau/Axioms.lean` — the audit;
  `LiYau/Model.lean` — the consistency model; `LiYau/MathlibAll.lean` — the single Mathlib import.
* `tex version/` — the paper (`Li_Yau_formalized.tex` and its PDF).
* `tools/build-server.sh` — runs builds on request (watches `build.request`, writes `build.log`,
  `build.status`); `tools/bb.sh <id> <Module>` submits a build and waits.
* `_archive/` — not built: development backups, the formalization of Section 5 of the first
  version (`_archive/section5`), old helper scripts.

## Building

`lake exe cache get && lake build`. All `import Mathlib` go through `LiYau/MathlibAll.lean`
(`module` + `public import Mathlib`): importing Mathlib directly from non-`module` files made lake
repeat a module-system warning for every job and abort with a stack overflow (9 Dec 2026).
Run `lake build LiYau LiYau.Axioms` to include the axiom audit. The linters `unusedSectionVars` and
`unreachableTactic` are switched off in the files that need it.

## Version control

The publication candidate builds on `codex/compact-spectral-gap` at `9f88cc4`
and `codex/liyau-release-review` at `0bdbde6`. See the [release notes](docs/RELEASE.md).
Build logs, `.lake/`, LaTeX auxiliary files and `_archive/` are not tracked.
