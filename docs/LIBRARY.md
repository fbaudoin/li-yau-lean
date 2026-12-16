# Guide to the Li–Yau library

For the main statements, start with the [theorem table](../README.md#main-theorems)
and the [index of manuscript results](MANUSCRIPT.md#statement-index). This guide
lists supporting modules and results that go beyond the paper.

* [Compact bracket-generating systems](#compact-bracket-generating-systems)
* [Heat kernel construction](#constructing-the-heat-kernel)
* [Euclidean books](#euclidean-books), [trees](#local-and-real-trees) and [time changes](#bounded-time-changes)
* [Lie groups and curvature-dimension estimates](#from-lie-group-geometry-to-heat-estimates)
* [Dirichlet forms](#dirichlet-forms-and-intrinsic-estimates) and [weak solutions](#weak-solutions-from-a-dirichlet-form)
* [Initial measures](#initial-measure-for-positive-weak-solutions)
* [Neumann interval](INTERVAL.md) and [historical interfaces](INTERFACES.md)

## Where to start

| Goal | Start here | Inputs that matter |
|---|---|---|
| Heat flow and weak solutions | [Form.HeatWeak](../LiYau/Form/HeatWeak.lean) | A complete Dirichlet form. The heat flow is constructed. |
| Heat kernel and initial measures | [Form.KernelExistence](../LiYau/Form/KernelExistence.lean), [FormEllipticExistence](../LiYau/FormEllipticExistence.lean) | Local doubling and Poincaré give a unique positive-time kernel. Adding Cheng–Yau gives weak Li–Yau and representation with a unique initial measure. |
| Positive solutions and unique initial measures | [Form.PositiveIff](../LiYau/Form/PositiveIff.lean), [Form.TraceRegular](../LiYau/Form/TraceRegular.lean) | Complete intrinsic space, standing kernel hypotheses and kernel Li–Yau. No global energy bound on the solution. |
| Theorems A and B | [Form.IntrinsicA](../LiYau/Form/IntrinsicA.lean), [Form.IntrinsicAP](../LiYau/Form/IntrinsicAP.lean), [Form.IntrinsicBF](../LiYau/Form/IntrinsicBF.lean) | The intrinsic form, its kernel and the stated Li–Yau estimate. |
| Theorems C and D | [Form.TheoremCD](../LiYau/Form/TheoremCD.lean) | Standing complete intrinsic form and kernel hypotheses. The equivalences are uniform over the chosen set of radii. |
| Lie groups | [Lie.GroupTheorem](../LiYau/Lie/GroupTheorem.lean), [Lie.Characterization](../LiYau/Lie/Characterization.lean), [CarnotTheorem](../LiYau/CarnotTheorem.lean) | Bracket generation on a connected group gives finite defect. Zero defect is equivalent to polynomial growth. Stratification and simple connectivity give dimension-only constants. |
| Smooth diffusion symbols | [Symbol.Metric](../LiYau/Symbol/Metric.lean), [Symbol.Corollaries](../LiYau/Symbol/Corollaries.lean), [SymbolCDWeak](../LiYau/SymbolCDWeak.lean) | Smooth positive density and finite polar metric inducing the topology for the intrinsic form. The generalized CD results use completeness, a smooth positive heat kernel, commutation and bounds on both gradients of heat evolutions of compact smooth data on closed positive-time windows. The two heat assumptions are equivalent to a condition on smooth cutoffs in [SymbolExhaustion](../LiYau/SymbolExhaustion.lean). They can also be supplied by [SymbolProportional](../LiYau/SymbolProportional.lean), [SymbolExteriorAnalytic](../LiYau/SymbolExteriorAnalytic.lean) or [SymbolGraphAnalytic](../LiYau/SymbolGraphAnalytic.lean) under the conditions below. |
| Ordinary Bakry–Émery CD | [SymbolBakry](../LiYau/SymbolBakry.lean) | Smooth positive density, complete polar metric, smooth positive form heat kernel and finite-dimensional CD. Conservation and heat gradient bounds are derived. |
| Smooth vector fields on manifolds | [Vector.SmoothDensity](../LiYau/Vector/SmoothDensity.lean), [Vector.BracketJoint](../LiYau/Vector/BracketJoint.lean) | Smooth positive density gives the form. Full bracket rank gives the intrinsic metric. [Vector.OpenHormander](../LiYau/Vector/OpenHormander.lean) gives a jointly smooth kernel when the control metric is complete. [Parabolic.Hormander](../LiYau/Parabolic/Hormander.lean) proves the required distributional regularity. |
| General bracket-generating systems | [Vector.HormanderAll](../LiYau/Vector/HormanderAll.lean) | Smooth positive density and bracket generation give the local theorem and both all-time compact conclusions at arbitrary bracket length. |
| Weighted homogeneous fields | [Vector.WeightedAll](../LiYau/Vector/WeightedAll.lean), [Vector.BracketJoint](../LiYau/Vector/BracketJoint.lean) | Positive integer weights, degree one and bracket generation at the origin give the control metric, jointly smooth kernel and all-scale Li–Yau estimates at arbitrary bracket length. |
| Smooth flows and curvature | [CDFlowCalculus](../LiYau/CDFlowCalculus.lean), [CD.Kernel](../LiYau/CD/Kernel.lean), [BG.Poincare](../LiYau/BG/Poincare.lean) | Direct compact maximum principle or bounded comparison via heat barriers on complete conservative spaces. |

## Compact bracket-generating systems

For smooth global fields and a smooth positive density on a nontrivial compact connected manifold without boundary, the following results use bracket generation at every point.

* [Parabolic.Hormander](../LiYau/Parabolic/Hormander.lean) proves `VectorForm.hormander` for the homogeneous distributional equation in charts. [Subelliptic.Interior](../LiYau/Subelliptic/Interior.lean) obtains a smooth representative from local integrability, the test identity and space-time bracket rank.
* [Vector.BracketGap](../LiYau/Vector/BracketGap.lean) identifies the first positive smooth eigenvalue λ₁ with the bottom of the positive form spectrum. [VectorGlobalL1](../LiYau/VectorGlobalL1.lean) proves a global L¹ Poincaré inequality by integrating along families of local flows.
* [VectorBracketTail](../LiYau/VectorBracketTail.lean) proves `SmoothDensity.compact_positive_time`. Fix any s > 0. For every t ≥ s the horizontal gradient of the heat evolution is bounded by C(s) exp(−λ₁t) times the heat evolution of the horizontal gradient norm. This holds pointwise for smooth data and almost everywhere for each form-domain function and time. No larger exponent works even if the constant depends on s.
* For the same time range, [TailLY](../LiYau/VectorTailLY.lean) gives Γ(log u) − ∂ₜ log u ≤ M(s)/t pointwise for heat kernel rows, positive classical solutions and positive smooth representatives of positive weak solutions. M(s) is independent of the solution and the end of the strip.

[Vector.HormanderAll](../LiYau/Vector/HormanderAll.lean) proves `SmoothDensity.compact_hormander`. It gives the kernel and solution bounds for all positive times with some δ ≥ 1 and zero defect, and the optimal gradient decay exponent λ₁. The same file proves the local result `SmoothDensity.local_hormander` without compactness. Neither theorem requires transverse symmetries or a uniform bound on bracket length as an input.

[Vector.OpenHormander](../LiYau/Vector/OpenHormander.lean) proves `SmoothDensity.local_weak_hormander` on a nontrivial connected manifold without boundary. The integrated weak equation on an open time set times an open spatial set gives a unique continuous representative there. For positive solutions this representative is smooth, strictly positive, regular in the form sense and satisfies pointwise Li–Yau at every admissible cylinder center. The constants and maximum radius can be chosen uniformly on a compact set of centers. Completeness is only needed for the separate global kernel construction `complete_smooth_kernel`.

### How the small-radius estimate works

1. [Varying.Parabolic](../LiYau/Varying/Parabolic.lean) bounds every space-time derivative by local L¹ mass, uniformly over compact smooth families of operators. [Varying.Harnack](../LiYau/Varying/Harnack.lean) proves a comparison between earlier and later values on a fixed neighborhood. [Varying.SmoothDrift](../LiYau/Varying/SmoothDrift.lean) allows arbitrary smooth horizontal drift.
2. [Varying.Chow](../LiYau/Varying/Chow.lean) gives a common neighborhood reachable in a prescribed positive time. [Varying.Limit](../LiYau/Varying/Limit.lean) transfers the comparison through a smooth family of scaled maps. It suffices to check bracket rank at the limiting center.
3. [Varying.StepTwo](../LiYau/Varying/StepTwo.lean) constructs such maps at step-two points. [VectorStepOrders](../LiYau/VectorStepOrders.lean) proves both individual DG estimates on bounded domains when the system has step at most two everywhere. [VectorStepInterior](../LiYau/VectorStepInterior.lean) transfers the local bound through volume charts.

4. [VectorFiniteStep](../LiYau/VectorFiniteStep.lean) transfers the cubic construction to step-three manifolds. For arbitrary order, [Signature.Model](../LiYau/Signature/Model.lean) uses coordinates indexed by nonempty words up to a finite length. Differentiating a coordinate along a generator removes the matching initial letter.

5. [Signature.Induction](../LiYau/Signature/Induction.lean) proves that evaluation at the projected point agrees to the required order with a finite series of iterated derivatives. [Varying.Approximate](../LiYau/Varying/Approximate.lean) corrects the error in an extra copy of the target space. [Signature.Interior](../LiYau/Signature/Interior.lean) proves `Signature.dg08` for smooth bracket-generating fields with smooth horizontal drift.

### Weighted homogeneous systems

[Vector.WeightedAll](../LiYau/Vector/WeightedAll.lean) proves `VectorForm.weighted_all` for smooth fields on a nonempty finite coordinate space with positive integer weights. Its proof uses a graded basis of bracket fields and scaled maps. The constants work at every center and every positive radius. [Vector.Grushin](../LiYau/Vector/Grushin.lean) and [Vector.Martinet](../LiYau/Vector/Martinet.lean) check the hypotheses in explicit families.

## Constructing the heat kernel

[Form.KernelExistence](../LiYau/Form/KernelExistence.lean) proves `lem:kernel-from-VD-PI` from local doubling and the same-ball (2,2)-Poincaré inequality on a single positive range of radii. It constructs a strictly positive symmetric kernel representing the heat semigroup at every positive time, with joint continuity and pointwise Chapman–Kolmogorov.

[Regular.Heat](../LiYau/Regular/Heat.lean) obtains local bounds from the Nash iteration before a kernel is available. [Regular.Small](../LiYau/Regular/Small.lean) and [Regular.Raise](../LiYau/Regular/Raise.lean) use a De Giorgi sublevel iteration and a logarithmic test to raise the essential infimum. [Regular.Decay](../LiYau/Regular/Decay.lean) controls oscillations uniformly for initial data in the unit ball of L². [Regular.Evaluation](../LiYau/Regular/Evaluation.lean) constructs continuous evaluation rows and [Regular.Barrier](../LiYau/Regular/Barrier.lean) excludes zero rows by applying the sublevel estimate to resolvents of ball indicators.

## Euclidean books

[Book.Theorem](../LiYau/Book/Theorem.lean) proves `prop:euclidean-books` for every page dimension `d + 1` and `N ≥ 2` pages. For both the kernel and all positive weak solutions the least coefficient at zero defect is `(N − 1)²`.

[Book.Dirichlet](../LiYau/Book/Dirichlet.lean) closes compact Lipschitz functions in the sum of the pagewise Sobolev norms. [BookPageExtension](../LiYau/BookPageExtension.lean) proves `Book.pagewise_iff`. The domain consists exactly of functions in W¹,² on each open page with matching L² traces. [BookTraceUnique](../LiYau/BookTraceUnique.lean) constructs the bounded linear trace on the closed form domain. [BookBoundarySlices](../LiYau/BookBoundarySlices.lean) identifies the trace as the value at height zero of the continuous L² version of the sections. [Book.Gamma](../LiYau/Book/Gamma.lean) identifies the energy density and [Book.Intrinsic](../LiYau/Book/Intrinsic.lean) recovers the glued metric.

[BookKirchhoff](../LiYau/BookKirchhoff.lean) proves `Book.Boundary.kirchhoff_iff` and `domain_iff`. The nonnegative form operator acts as minus the pagewise Laplacian. Its domain consists of W²,² pages with common values in the trace sense and zero sum of the outgoing normal traces. [BookBoundaryUnfold](../LiYau/BookBoundaryUnfold.lean) and [BookWeakPairing](../LiYau/BookWeakPairing.lean) derive second derivatives by reflection and Euclidean difference quotients. The domain results include one page and one-dimensional pages.

[Book.Residual](../LiYau/Book/Residual.lean) tests the two-image formula by unfolding pairs of pages. [Book.Representation](../LiYau/Book/Representation.lean) proves that the formula gives the kernel of this form. [Book.Optimal](../LiYau/Book/Optimal.lean) obtains sharpness by taking one-sided limits to the spine.

## Local and real trees

[Tree.Linear](../LiYau/Tree/Linear.lean) proves both parts of `thm:tree-linear` for the constructed arclength form. Start with a nontrivial proper geodesic space with locally finite one-dimensional Hausdorff measure. The local four-point property gives a countable atlas by [Tree.Skeleton](../LiYau/Tree/Skeleton.lean). The nontriviality assumption ensures full support, since a singleton has zero length. No form, kernel or resistance bound is an input.

[Tree.Dirichlet](../LiYau/Tree/Dirichlet.lean), [Tree.Absolute](../LiYau/Tree/Absolute.lean), [Tree.Gamma](../LiYau/Tree/Gamma.lean) and [Tree.Intrinsic](../LiYau/Tree/Intrinsic.lean) prove `lem:tree-form`. [Tree.Sufficiency](../LiYau/Tree/Sufficiency.lean) gives explicit constants from linear volume growth. With the global four-point condition, [Tree.Ahlfors](../LiYau/Tree/Ahlfors.lean) proves the scale-invariant equivalence using radii up to the extended diameter. [Tree.Weak](../LiYau/Tree/Weak.lean) treats all positive weak solutions.

[Graph.Estimate](../LiYau/Graph/Estimate.lean) gives scale-invariant Li–Yau for the arclength form of a finite metric graph. [MetricEdge](../LiYau/MetricEdge.lean) describes intervals or rays glued only at endpoints with distances given by infima over walks. Properness, geodesics, the local four-point property and a uniform linear bound follow in Lean.

## Bounded time changes

[Weight.Corollary](../LiYau/Weight/Corollary.lean) proves `cor:bounded-time-change` directly from the original form and its Li–Yau estimate. `Weight.bounded_time_change` constructs the weighted kernel, proves the estimate at the rescaled radius and gives the scale-invariant equivalence. `Weight.bounded_time_change_global` gives the zero-defect result. The output constants `speedA` and `speedDelta` depend only on the distortion and the original constants.

[Weight.Measure](../LiYau/Weight/Measure.lean) starts with almost everywhere bounds on a Borel function. [Weight.Graph](../LiYau/Weight/Graph.lean) renorms the domain and [Weight.Form](../LiYau/Weight/Form.lean) proves regularity, strong locality and equality of local domains. [Weight.Energy](../LiYau/Weight/Energy.lean) proves invariance of the core energy measures. [Weight.LocalGamma](../LiYau/Weight/LocalGamma.lean) proves the density identity for every function on its maximal region of local membership, with both densities zero outside.

[Weight.Distance](../LiYau/Weight/Distance.lean) proves both distance comparisons. [Weight.Metric](../LiYau/Weight/Metric.lean) gives a complete proper metric with the original topology. [Weight.Intrinsic](../LiYau/Weight/Intrinsic.lean) verifies the intrinsic identity for the form in this new metric.

[Weight.OperatorGraph](../LiYau/Weight/OperatorGraph.lean) and [Weight.Adjoint](../LiYau/Weight/Adjoint.lean) identify both generator domains and prove the inverse-square generator formula. [Weight.Poisson](../LiYau/Weight/Poisson.lean) transfers the weak Poisson equation and proves invariance of harmonicity.

[Weight.Kernel](../LiYau/Weight/Kernel.lean) constructs the strictly positive continuous weighted heat kernel from the original Li–Yau estimate. [PowerRowLimit](../LiYau/PowerRowLimit.lean) and [Weight.ApproxRow](../LiYau/Weight/ApproxRow.lean) prove local uniform convergence of the smoothed rows in L². [EvaluationPositive](../LiYau/EvaluationPositive.lean) gives nonvanishing via generator-domain cutoffs.

## From Lie group geometry to heat estimates

[CDFlowCalculus](../LiYau/CDFlowCalculus.lean) constructs the calculus for sums of squares from finite families of smooth one-parameter actions. [CDFlowBochner](../LiYau/CDFlowBochner.lean) proves the Bochner identity for commuting directions. For m mutually commuting flows on a compact manifold, [CDFlowFlat](../LiYau/CDFlowFlat.lean) gives the classical m/(2t) estimate for positive smooth solutions. [CDFlowKernel](../LiYau/CDFlowKernel.lean) and [CDFlowWeak](../LiYau/CDFlowWeak.lean) retain that coefficient for the associated kernel and positive weak solutions given smooth evolution of smooth data, agreement of the energy density and the indicated form assumptions.

[CD.Compact](../LiYau/CD/Compact.lean) and [CD.Positive](../LiYau/CD/Positive.lean) prove the two-gradient estimate directly by a maximum principle on compact manifolds. [CD.Kernel](../LiYau/CD/Kernel.lean) gives the Li–Yau and Poincaré corollaries for a smooth heat kernel satisfying the classical equation. [SymbolCompact](../LiYau/SymbolCompact.lean) derives the calculus, kernel equation and density identity directly from two smooth nonnegative symbols, smooth density, finite polar metric and smooth kernel rows. It assumes commutation and generalized CD. In Lean the curvature lower bound is −R.

[BG.Smooth](../LiYau/BG/Smooth.lean) passes differential estimates on smooth nonnegative densities to the heat kernel by strong convergence after half the heat time. [BG.Poincare](../LiYau/BG/Poincare.lean) derives Li–Yau and the real integral same-ball (1,1)-Poincaré inequality from the horizontal part of the Baudoin–Garofalo semigroup estimate. [Symbol.Classical](../LiYau/Symbol/Classical.lean) proves the two-gradient estimate under the standing hypotheses, including stochastic completeness and bounded heat gradients. The abstract input is explicit in `Kernel.BG.Semigroup` with b = 1 + 3κ/(2ρ₂) and R = max(0, −ρ₁).

[SymbolKernelTwo](../LiYau/SymbolKernelTwo.lean) passes both gradients to the kernel by shrinking smooth densities to a point. [SymbolCDWeak](../LiYau/SymbolCDWeak.lean) transfers the signed-curvature estimate to the unique heat-potential representative of each positive weak solution. It uses derivatives along smooth gradient flows. [SymbolDualTwo](../LiYau/SymbolDualTwo.lean) proves equivalence with the pointwise formula on smooth logarithmic slices. [SymbolCDSmooth](../LiYau/SymbolCDSmooth.lean) applies it to arbitrary positive classical solutions. At nonnegative curvature the coefficient is b and the cost is Nb²/(2t).

### Deriving the generalized CD heat assumptions

Keep the complete polar metric, smooth density, smooth positive form kernel, commutation and generalized CD with ρ₂ > 0, κ ≥ 0 and 0 < N < ∞. The following results give ways to apply `cd_li_yau`, `cd_poincare` and `cd_weak` without separately proving conservation and pointwise heat-gradient estimates.

* In model dimension one, [SymbolLineAnalytic](../LiYau/SymbolLineAnalytic.lean) proves both heat assumptions for arbitrary coupling. [SymbolEffectiveCD](../LiYau/SymbolEffectiveCD.lean) gives an ordinary curvature-dimension bound with effective dimension M = N(1 + κ/ρ₂) on nontrivial spaces. When ρ₁ ≥ 0 this gives the kernel estimate with M/(2t) and time derivative coefficient one. [SymbolLineWeak](../LiYau/SymbolLineWeak.lean) gives this estimate and the two-symbol estimate for the same heat potential with unique initial trace. [SymbolLinePoincare](../LiYau/SymbolLinePoincare.lean) gives the same-ball inequality at all radii.
* In higher dimensions, [SymbolBandConsequences](../LiYau/SymbolBandConsequences.lean) proves the heat assumptions and both manuscript corollaries under Gaussian growth on selected annuli. [SymbolDirectional](../LiYau/SymbolDirectional.lean) gives a separate criterion using just one exhaustion differential. The unrestricted higher-dimensional implication for κ > 0 remains open.
* [SymbolSplitAnalytic](../LiYau/SymbolSplitAnalytic.lean) proves both heat assumptions for arbitrary κ ≥ 0 if the two symbols satisfy a uniform comparison on their common range on a dense set. This includes disjoint ranges and the case Γᶻ ≤ C Γ. The latter requires no ordinary Bakry–Émery bound. [SymbolSplitCorollaries](../LiYau/SymbolSplitCorollaries.lean) gives the kernel estimate, ball Poincaré inequality and weak-solution theorem with the original constants.
* [SymbolProportional](../LiYau/SymbolProportional.lean) needs only that the auxiliary symbol equals a fixed nonnegative multiple C of the horizontal one outside some compact set. There, taking parameter 1 in generalized CD gives ordinary CD with curvature (ρ₁ − κ + ρ₂ C)/(1 + C) and dimension N(1 + C). The final Li–Yau constants are still the original generalized CD constants. On a compact manifold the exterior condition is vacuous.
* [SymbolExteriorAnalytic](../LiYau/SymbolExteriorAnalytic.lean) also works under ordinary finite-dimensional CD outside a compact set if the auxiliary energy is bounded there by a constant times the horizontal energy. [SymbolExteriorGradient](../LiYau/SymbolExteriorGradient.lean) uses a comparison theorem requiring the differential inequality only where the excess is positive. The Bernstein threshold absorbs the compact region.
* [SymbolGraphAnalytic](../LiYau/SymbolGraphAnalytic.lean) gives a separate sufficient condition on spatial operators. For smooth u with u, Lu and L²u uniformly bounded in both L² and L∞, require uniform L² bounds on the horizontal and auxiliary divergence operators applied to u and u². See `SquareGraph` in [SymbolSquareGraph](../LiYau/SymbolSquareGraph.lean). This condition is an additional hypothesis.
* With κ = 0, [SymbolUncoupled](../LiYau/SymbolUncoupled.lean) derives conservation and the horizontal gradient bound directly by sending the CD parameter to zero. This also gives the sharp N/(2t) kernel estimate for ρ₁ ≥ 0. [SymbolCutoffIff](../LiYau/SymbolCutoffIff.lean) completes the auxiliary estimate. `uncoupled_analytic` and `uncoupled_both_fourth` give both gradient bounds, conservation and both fourth moments, even without commutation. For arbitrary κ, `analytic_of_bakry` gives the same gradient and conservation conclusions if the horizontal operator also satisfies ordinary finite-dimensional CD.

#### Comparing the common directions

Write A and Z for the maps from covectors to tangent vectors. [CommonBound](../LiYau/SymbolCommonRange.lean) asks for one C ≥ 0 such that, on a dense set of points, every pair of covectors with Aη = Zξ = v satisfies η(v) ≤ C ξ(v). This compares squared lengths only for vectors belonging to both ranges. If the intersection is zero, C = 0 works. No constant rank, smooth choice of projections or uniform angle is required. For example, Z = B + a(x)A works for transverse B and a uniformly bounded nonnegative coefficient a. The transverse part may be unbounded. `overlap_iff_common` identifies this condition with `BoundedOverlap`, the lifting condition used in the proof.

[SymbolSplitMix](../LiYau/SymbolSplitMix.lean) combines the curvature inequalities at 4ν and ν/2. Pointwise corrections cancel the auxiliary derivatives of the cutoff. [SymbolFirstCut](../LiYau/SymbolFirstCut.lean) approximates intrinsic cutoffs with a weighted error small uniformly in time. Testing with g² for the horizontal energy and g⁴ for the auxiliary energy gives [integrated auxiliary energy](../LiYau/SymbolSplitVertical.lean). A second test with g² for both terms gives the pointwise bounds. Neither step requires an estimate on Lg. The resulting smooth proper function depends only on the horizontal geometry in its defining bounds. Thus `split_transfer` can use one admissible auxiliary symbol to prove both heat properties for another commuting CD symbol with the same horizontal operator.

#### Growth on distant annuli

[GaussianOverlap](../LiYau/SymbolGaussianOverlap.lean) fixes a pole o and B ≥ 0. For arbitrarily large R, require the common-direction comparison above with C = exp(BR²) on a dense subset of the annulus

    2R + 1 < dist(x,o) < 2R + 1 + exp(−BR²).

There is no comparison requirement between the selected annuli. The global bound exp(B(1 + dist(x,o)²)) on a dense set suffices by `gaussian_of_common`. The pole and growth rate do not enter the final Li–Yau constants. See `gaussian_li_yau`, `gaussian_poincare`, `gaussian_uniform`, `gaussian_weak` and `gaussian_weak_nonnegative`.

[SymbolHeatTail](../LiYau/SymbolHeatTail.lean) controls the squared solution and its horizontal energy outside the inner radius for smooth compactly supported data. [SymbolBandCost](../LiYau/SymbolBandCost.lean) bounds the integrated cutoff error by a multiple of C¹¹ exp(−R²/(4T)) for bands of width proportional to 1/C. Enlarging the exponent from B to B + 1 allows the required width. A short enough T absorbs that growth. [SymbolRestartBounds](../LiYau/SymbolRestartBounds.lean) extends the estimates to later times by restarting with truncated data and passing to the limit.

#### Rigidity and directional tests

* [SymbolDenseScalar](../LiYau/SymbolDenseScalar.lean) allows Z = B₀ + aA on a dense subset outside a compact set, where the smooth nonnegative symbol B₀ is transverse to A everywhere outside that set. It suffices to have the equality of quadratic energies for every smooth function at each such point. No factor is prescribed. [SymbolPolarPoint](../LiYau/SymbolPolarPoint.lean) proves A is nonzero at every point of a nontrivial space with finite subunit distances. This recovers the factor locally as a continuous ratio. [SymbolScalarRigidity](../LiYau/SymbolScalarRigidity.lean) uses contact tests and commutation to bound it at infinity. With global proportionality on a dense set, `proportional_constant` gives one nonnegative constant.
* [SymbolLiftCubic](../LiYau/SymbolLiftCubic.lean) tests a covector ξ using representatives w, y with Aw = Aξ and Zw = Ay. It bounds just ξ(Aξ) and y(Zy). For a smooth positive f with compact sublevel sets, `directional_analytic` asks that both costs for ξ = df be at most C f² on a dense set. For example, Z df = 0 and Γ(f) ≤ C f² suffice. No bound on Lf enters this criterion.
* In `layers_analytic`, use separated open level bands (aᵢ, aᵢ + Wᵢ) with the sublevels at aᵢ covering the space. The endpoint costs can be as large as Dᵢ² on a dense subset of each band if the partial sums of Wᵢ/Dᵢ are unbounded. [SymbolLiftHeight](../LiYau/SymbolLiftHeight.lean) assembles the cutoffs without intersecting the dense sets.

#### Spatial criteria

[SymbolExhaustion](../LiYau/SymbolExhaustion.lean) proves `analytic_iff_bumps`. Under the hypotheses above, both heat assumptions hold exactly when there is a uniform B such that every compact set admits a smooth compactly supported cutoff g equal to 1 there, with 0 ≤ g ≤ 1, Lg ≤ B and Γ(g) ≤ B. Only an upper bound on Lg is needed. A sufficient condition is a smooth nonnegative function f with compact sublevel sets, Lf ≥ −Cf and Γ(f) ≤ Cf² for some C ≥ 0. No condition on the auxiliary derivatives of f is required.

[SymbolShellGrowth](../LiYau/SymbolShellGrowth.lean) proves `analytic_iff_height`. Equivalently, one smooth function f ≥ 1 with compact sublevel sets suffices, with Γ(f) bounded above and Lf bounded below. [SymbolStairs](../LiYau/SymbolStairs.lean) constructs such an f from nested cutoffs. There are three further sufficient conditions for arbitrary coupling.

* For nested smooth cutoffs χₙ covering the space, suppose Lχₙ ≤ C dₙ and Γ(χₙ) ≤ C dₙ² where dₙ > 0 and the partial sums of 1/dₙ are unbounded. Each later cutoff must equal 1 near every earlier support. The choice dₙ = n+1 gives `linear_shells_analytic`.
* [SymbolRadialAnalytic](../LiYau/SymbolRadialAnalytic.lean) uses finitely many smooth functions uᵢ with R = 1 + ∑ uᵢ² having compact sublevel sets. Outside a compact set it suffices that ∑ uᵢ Luᵢ ≥ −CR and ∑ Γ(uᵢ) ≤ CR. The constants in `radial_li_yau` are the original generalized CD constants.
* [SymbolProjection](../LiYau/SymbolProjection.lean) transfers the proper function along a smooth proper map φ to a base with such a function. Outside a compact set require L(g ∘ φ) = v · (L₀g ∘ φ) for all smooth g and a bounded nonnegative speed v. In `projection_bakry` the base satisfies ordinary finite-dimensional CD with complete polar metric and smooth positive form kernel. No comparison of auxiliary symbols is needed.

[SymbolWeightedTime](../LiYau/SymbolWeightedTime.lean) tests horizontal energy against g and auxiliary energy against g². [SymbolWeightedLimit](../LiYau/SymbolWeightedLimit.lean) obtains integrated auxiliary energy from the resulting bound. [SymbolLinearWindow](../LiYau/SymbolLinearWindow.lean) proves comparison with an L¹ bound on the positive part. [SymbolCutoffAnalytic](../LiYau/SymbolCutoffAnalytic.lean) applies it to a two-gradient Bernstein quantity. Conversely, [SymbolLYCut](../LiYau/SymbolLYCut.lean) constructs the cutoffs by evolving generator-domain cutoffs for one unit of time and applying a smooth threshold.

[SymbolAnalyticIff](../LiYau/SymbolAnalyticIff.lean) proves `analytic_iff_fourth`. The two standing heat assumptions together are equivalent to uniform bounds on the spatial integrals of Γ(Pₜf)² and Γᶻ(Pₜf)² on each closed positive-time interval for each smooth compactly supported f. Here Γᶻ denotes the auxiliary energy. No bound at time zero is required. With both pointwise gradient bounds given, conservation is equivalent to finite integrated auxiliary energy on those intervals. The general derivation of the fourth moments from generalized CD and commutation alone remains open in this formalization.

Run `lake env lean tools/CDAnalytic.lean` for checked examples including dimension one, Gaussian growth, exterior scalar sums, first-order exhaustion tests and positive weak solutions.

### Ordinary curvature-dimension bounds

[Symbol.Conservative](../LiYau/Symbol/Conservative.lean) derives conservation when the integrated vertical energy is bounded over compact positive-time intervals. In the ordinary Bakry–Émery case the auxiliary symbol is zero. [SymbolSquareComparison](../LiYau/SymbolSquareComparison.lean) proves comparison for smooth subsolutions with uniformly square-integrable positive parts. [SymbolInteriorGradient](../LiYau/SymbolInteriorGradient.lean) applies it to a square root of the Bernstein quantity and obtains the required gradient bounds from the horizontal energy.

[SymbolBakry](../LiYau/SymbolBakry.lean) collects the ordinary finite-dimensional CD results. For every real lower curvature bound, `bakry_conservative` proves conservation and `bakry_signed` gives a finite-defect kernel inequality. For nonnegative curvature, `bakry_kernel`, `bakry_smooth` and `bakry_weak` give the coefficient 1 and cost N/(2t). The weak result gives a unique initial measure, a continuous representative and the form estimate almost everywhere in space at each positive time in the strip.

[Two examples](../tools/BakryPoincare.lean) derive the same-ball L¹ Poincaré inequality from ordinary finite-dimensional CD for functions smooth near the closed ball. The first retains the radius-dependent exponential factor for an arbitrary curvature lower bound. The second gives a uniform constant depending only on the dimension parameter for nonnegative curvature. Run `lake env lean tools/BakryPoincare.lean` after building the library.

[LieCompact](../LiYau/LieCompact.lean) and [LieCompactSpectrum](../LiYau/LieCompactSpectrum.lean) prove the compact Lie group case. The optimal first-power gradient exponent on smooth functions equals the optimal exponent on the full form domain and the first positive eigenvalue of the smooth sum of squares with a minus sign. [LieEigenTranslate](../LiYau/LieEigenTranslate.lean) smooths by averaging left translations.

[CarnotTheorem](../LiYau/CarnotTheorem.lean) proves the dimension-only cylinder, kernel, weak-solution and first-power gradient estimates from stratification of the Lie algebra on a simply connected group. [CarnotLayers](../LiYau/CarnotLayers.lean) indexes the first layer by zero with weight one. [Lie.IntegrateEquiv](../LiYau/Lie/IntegrateEquiv.lean) integrates bracket-preserving linear equivalences to smooth group automorphisms. [CarnotVolume](../LiYau/CarnotVolume.lean) gives exact Haar ball volume at every radius.

[LieNilpotent](../LiYau/LieNilpotent.lean) proves global volume doubling, scale-invariant Li–Yau and the first-power H.-Q. Li gradient estimate for connected groups with nilpotent Lie algebra and any bracket-generating family. No grading, simple connectivity or volume hypothesis is required. [Lie.LargeLimit](../LiYau/Lie/LargeLimit.lean) uses weights from the descending central series. [PathContinue](../LiYau/PathContinue.lean) continues local inverses along paths by compactness, allowing the charts to be many-to-one. [Lie.LargeCover](../LiYau/Lie/LargeCover.lean) gives a fixed covering number at all sufficiently large radii.

[Lie.AdBracket](../LiYau/Lie/AdBracket.lean) identifies the infinitesimal adjoint action with Mathlib’s Lie bracket. [Lie.Hormander](../LiYau/Lie/Hormander.lean) proves that the standard Lie span condition is equivalent to `Horizontal.Generates`. Apply `Hormander.generates` to use the metric and heat results below.

[Lie.AdRank](../LiYau/Lie/AdRank.lean) gives a finite rank test for `Horizontal.Generates`. Start with the horizontal subspace and add its images under the infinitesimal adjoint operators. It suffices to perform as many steps as the manifold dimension. [Lie.AdDerivative](../LiYau/Lie/AdDerivative.lean) and [Lie.AdSmooth](../LiYau/Lie/AdSmooth.lean) prove stability of the span of arbitrarily short conjugates under these operators. This yields the control metric with its original topology and the exact open-ball criterion `Generates.travel_iff`.

[Lie.WeakGrowth](../LiYau/Lie/WeakGrowth.lean) and [Lie.WeakEntropy](../LiYau/Lie/WeakEntropy.lean) give weak-solution converses. With local doubling, scale-invariant weak Li–Yau is equivalent to global doubling. A kernel and a weak estimate force the squared volume entropy to be at most the defect. [Lie.GeneratedLY](../LiYau/Lie/GeneratedLY.lean) works directly with travel times for its pointwise cylinder conclusion.

[Lie.BallBox](../LiYau/Lie/BallBox.lean) and [Lie.LocalPower](../LiYau/Lie/LocalPower.lean) prove the local ball-box theorem and two-sided small-ball power growth directly from bracket generation. [Lie.GroupTheorem](../LiYau/Lie/GroupTheorem.lean) gives kernel, weak and smooth estimates on connected Lie groups. [Lie.Polynomial](../LiYau/Lie/Polynomial.lean) deduces global doubling, zero-defect Li–Yau and the first-power gradient estimate from a polynomial upper volume bound alone.

The large-scale proof goes through the adjoint representation. [Lie.AdBound](../LiYau/Lie/AdBound.lean) and [Lie.AdFlag](../LiYau/Lie/AdFlag.lean) give an invariant flag with bounded action on each quotient. [Lie.Levi](../LiYau/Lie/Levi.lean) splits off the compact-type quotient. [Blow.General](../LiYau/Blow/General.lean) combines separate finite covers for the solvable radical and the lifted rotations. The covering argument allows noninjective charts and does not assume simple connectivity.

[Haar.Smooth](../LiYau/Haar/Smooth.lean) constructs the smooth positive Haar density. [Lie.InvariantKernel](../LiYau/Lie/InvariantKernel.lean) applies parabolic regularity to the invariant fields and proves that every kernel section solves the classical equation. [Lie.SmoothIff](../LiYau/Lie/SmoothIff.lean) proves equivalence of the smooth and kernel inequalities with identical constants. [Lie.Characterization](../LiYau/Lie/Characterization.lean) gives polynomial growth equivalently for the kernel, positive weak solutions and positive smooth solutions.

[FormInfiniteTest](../LiYau/FormInfiniteTest.lean) proves that testing only positive weak solutions defined for all positive times recovers the kernel inequality with the same constants on complete intrinsic spaces. On connected Lie groups with bracket-generating fields, [LiePotentialEstimate](../LiYau/LiePotentialEstimate.lean) and [LiePositiveStrips](../LiYau/LiePositiveStrips.lean) identify one smooth heat potential on the entire finite or infinite strip. [LieForever](../LiYau/LieForever.lean) proves that zero defect for either weak or smooth solutions on the infinite strip characterizes polynomial growth.

[Lie.Frame](../LiYau/Lie/Frame.lean) derives local accessibility when the fields span the tangent space at the identity. [Lie.AdSpan](../LiYau/Lie/AdSpan.lean) handles the span of conjugates by arbitrarily short paths, or a single bounded budget for a graded group.

[Lie.Duration](../LiYau/Lie/Duration.lean) constructs a compatible control metric on a connected group from arbitrarily small local travel times. The travel infimum equals the smooth dual distance. [Lie.GradedAccess](../LiYau/Lie/GradedAccess.lean) obtains local accessibility from a single full-rank endpoint map or a countable closed cover with bounded travel on each piece.

[Lie.Reachable](../LiYau/Lie/Reachable.lean) constructs the compatible smooth dual metric from finite horizontal reachability and one graded automorphism. It gives dimension-only kernel, weak-solution, pointwise cylinder and first-power gradient estimates. [Lie.DualBaire](../LiYau/Lie/DualBaire.lean) supplies continuity by Baire category and dilation.

[Lie.GradedLY](../LiYau/Lie/GradedLY.lean) proves the pointwise sum-of-squares cylinder estimate and first-power gradient bound for a compatible control metric and one smooth graded automorphism. [Haar.Automorphism](../LiYau/Haar/Automorphism.lean) derives the Haar scaling factor from the Jacobian at the identity. [Lie.Grading](../LiYau/Lie/Grading.lean) gives the dimension exponent, metric scaling and unimodularity.

[Lie.ControlMetric](../LiYau/Lie/ControlMetric.lean) identifies the smooth dual distance with subunit travel time for a compatible control metric. [Lie.Growth](../LiYau/Lie/Growth.lean) gives kernel, positive weak and smooth strip estimates from small-scale power volume, with zero defect under two-sided power growth also at infinity. [Lie.ControlLY](../LiYau/Lie/ControlLY.lean) proves the doubling equivalence, polynomial upper bound and squared entropy obstruction.

[Lie.Generator](../LiYau/Lie/Generator.lean) identifies the differential operator including the Haar divergence correction. [Lie.Application](../LiYau/Lie/Application.lean), [Lie.Strip](../LiYau/Lie/Strip.lean) and [Lie.Gradient](../LiYau/Lie/Gradient.lean) derive pointwise estimates from the smooth horizontal heat equation, the dual distance and doubling or dilation. Smoothness of the solution is assumed. No form or kernel is supplied as input.

[Lie.ClosedForm](../LiYau/Lie/ClosedForm.lean) proves that the closure of a finite family of horizontal derivatives on smooth compact functions is a regular strongly local Dirichlet form for left Haar measure, without a bracket-generation or doubling assumption.

[Lie.Graph](../LiYau/Lie/Graph.lean) constructs the closed horizontal Sobolev graph. [Lie.Closable](../LiYau/Lie/Closable.lean) proves closability and strong locality by integration by parts, including the modular term for left Haar measure.

[Group.Dominance](../LiYau/Group/Dominance.lean) proves energy dominance from form invariance alone for left Haar measure. [Lie.Intrinsic](../LiYau/Lie/Intrinsic.lean) identifies the intrinsic distance with the smooth dual horizontal metric via smoothing by left translates.

[Group.LY](../LiYau/Group/LY.lean) proves scale-invariant Li–Yau and the first-power gradient inequality on globally doubling groups under the standing intrinsic form assumptions, a left-invariant metric, left Haar measure and left-invariant heat kernel. [Group.Endpoint](../LiYau/Group/Endpoint.lean) gives the pointwise estimate for continuous gradient representatives. A dilation scaling distance by two and measure by 2^Q gives a constant depending only on Q. [Lie.Form](../LiYau/Lie/Form.lean) proves kernel invariance for the closure of the horizontal energy of a Lie algebra family. [Lie.GammaSmooth](../LiYau/Lie/GammaSmooth.lean) identifies the energy density with the squared horizontal gradient on smooth functions. [Group.Construction](../LiYau/Group/Construction.lean) constructs the strictly positive kernel under local doubling at one radius. [Lie.Endpoint](../LiYau/Lie/Endpoint.lean) works directly with the closed form and intrinsic metric.
[Lie.Heat](../LiYau/Lie/Heat.lean) proves the pointwise first-power inequality with actual Lie derivatives on smooth compact data, including the dimension-only constant under dilation. Heat regularity here follows from smooth convolution.
[Group.LocalLY](../LiYau/Group/LocalLY.lean) proves the finite-scale estimates under local doubling without unimodularity, with an exponential time factor for the gradient.

## Dirichlet forms and intrinsic estimates

The [DirichletForms adapter](../LiYau/Form/Resolvent.lean) uses Yukaeru’s pinned library.
[Form.Recovery](../LiYau/Form/Recovery.lean) proves resolvent convergence in the graph norm
and recovers the form domain and bilinear energy in the original LiYau spaces.

[Form.HeatWeak](../LiYau/Form/HeatWeak.lean) constructs a local weak solution for every real L²
initial datum from the complete Dirichlet form alone. This includes a jointly measurable
version and the strong initial trace. See [Form.Smoothing](../LiYau/Form/Smoothing.lean) for
the positive-time derivative estimate and [Form.HeatSmooth](../LiYau/Form/HeatSmooth.lean)
for infinite time differentiability in the form norm.

For compact spaces, [FormMeasureHeat](../LiYau/FormMeasureHeat.lean) proves both
directions of the positive weak solution representation from a complete Dirichlet form
and its kernel. The assumptions include full support and a nonempty compact Borel
metric space with an s-finite reference measure. No kernel Li–Yau estimate is needed
for this representation.

[Form.OrbitLY](../LiYau/Form/OrbitLY.lean) transfers kernel Li–Yau to positive weak
solutions on compact spaces and to globally finite-energy solutions on locally compact
spaces. It uses the actual form heat kernel and preserves the kernel constants.

[Form.IntrinsicC](../LiYau/Form/IntrinsicC.lean) and [Form.GGBRows](../LiYau/Form/GGBRows.lean) prove Theorem C (i) ⇒ (iii), (iv), (v), (vi), and (iv), (v), (vi) ⇒ (iii) on the complete intrinsic form. The gradient and quadratic inequalities apply to all form elements. [VarianceData](../LiYau/Variance.lean) now isolates the quadratic interpolation proof from the bounded heat row hypothesis.

[Form.WBEGaussian](../LiYau/Form/WBEGaussian.lean) gives conservation, total variation smoothing and two-sided Gaussian bounds under (iii), with constants independent of the scale. The upper bound applies for 0 < t ≤ R². The lower bound extends to all t > 0 with a time penalty proportional to t/R² in the exponent.

[Form.GradientGauss](../LiYau/Form/GradientGauss.lean) proves (iii) ⇒ (iv) directly. It combines Gaussian control of the time derivative with a local generator estimate. [Form.SolClass](../LiYau/Form/SolClass.lean) constructs the regular solution class from the form. [Form.WBEPE](../LiYau/Form/WBEPE.lean) proves the Poisson estimate under (iii) for local weak solutions, allowing almost-everywhere bounds on the solution and source.

[Form.WBEPHI](../LiYau/Form/WBEPHI.lean) proves parabolic Harnack for nonnegative regular solutions directly from (iii). [Form.WBEReverse](../LiYau/Form/WBEReverse.lean) proves **(iii) ⇒ (i)** and the local Li–Yau estimate of Theorem D(c) at the original radius. All constants are independent of that radius. The proof uses local comparison with a truncated heat orbit and a geodesic chain through the center.

[Form.WBEElliptic](../LiYau/Form/WBEElliptic.lean) gives continuous versions of local elliptic chains and parabolic Harnack for integrated weak solutions. [Form.WeakLocalLY](../LiYau/Form/WeakLocalLY.lean) proves the weak-solution conclusion of Theorem D from (iii), with the same constants as for regular solutions.

[Form.TheoremCD](../LiYau/Form/TheoremCD.lean) proves **all six equivalences of Theorem C and all three local characterizations of Theorem D** directly for the complete intrinsic form with its kernel. The entry points are `FormData.IsDirichlet.Kernel.theoremC` and `theoremD`. Use a singleton of radii for a fixed scale and the universal set with `LY_infinite_iff` for the scale-invariant result. The constants are chosen before the radius.

[Form.EllipticWBE](../LiYau/Form/EllipticWBE.lean) proves (ii) ⇒ (iii) at the original radius. It uses signed harmonic differences of dyadic Poisson corrections, followed by differentiation of the squared excess of the gradient. This route applies to arbitrary form representatives. It requires neither an independent heat kernel lower bound nor a harmonic continuity hypothesis.

[Form.NashPair](../LiYau/Form/NashPair.lean) bounds the time derivative of bounded heat evolution under doubling and PI. [Form.GreenLocal](../LiYau/Form/GreenLocal.lean) constructs local Poisson corrections with uniform size and energy bounds, including on balls that cover the space.

[Form.NashRow](../LiYau/Form/NashRow.lean) derives weighted square-integrability of heat rows and an on-diagonal upper bound from local doubling and same-ball Poincaré alone. The constants are independent of the scale.

[Form.PatchOrder](../LiYau/Form/PatchOrder.lean) proves heat-semigroup domination for positive weak solutions under kernel LY without any global energy condition. [Form.SliceMoment](../LiYau/Form/SliceMoment.lean) gives finite later heat moments everywhere and reduces equality to the reverse inequality for one later moment.

[Form.GoodTimes](../LiYau/Form/GoodTimes.lean) proves exact heat evolution between every pair of times in a common full-measure set under kernel LY alone on a complete intrinsic space with the standing form and kernel hypotheses. It uses no global L² condition on the solution.

[Form.PositiveTrace](../LiYau/Form/PositiveTrace.lean) proves **unique representation of every positive weak solution** on a finite or infinite strip by a nonzero regular initial measure, assuming kernel LY with A, δ positive and Λ nonnegative on the complete intrinsic form. The potential is finite and strictly positive everywhere and jointly continuous. The original measurable representative agrees a.e. No global energy, PHI or finite total mass assumption enters this direction.

[Form.PositiveLY](../LiYau/Form/PositiveLY.lean) transfers the original kernel constants to every positive weak solution and gives jointly continuous time derivatives of every order. [Form.JetDom](../LiYau/Form/JetDom.lean) dominates each time derivative by a multiple of any slightly later heat kernel, uniformly away from time zero.

[Form.PositiveIff](../LiYau/Form/PositiveIff.lean) proves the converse for regular nonzero initial measures whose heat potentials are finite everywhere on the strip. [Form.TraceRegular](../LiYau/Form/TraceRegular.lean) gives one representative on the whole time interval, agreeing almost everywhere for the product measure. Every time derivative solves the weak equation and is smooth in the form norm after localization.

[Form.EnergyMeasure](../LiYau/Form/EnergyMeasure.lean) constructs regular energy measures
for bounded form elements. [Form.EnergyMass](../LiYau/Form/EnergyMass.lean) proves the
total mass identity on the continuous core. [Form.EnergyUnique](../LiYau/Form/EnergyUnique.lean)
proves uniqueness using compact cutoffs.

[Form.GammaGlobal](../LiYau/Form/GammaGlobal.lean) extends the Radon–Nikodym density
from the continuous core to the complete form domain under energy dominance on
the core. Its integral is the energy, and its square root is subadditive.

[Form.GammaTest](../LiYau/Form/GammaTest.lean) proves the defining test identity for
bounded elements. [Form.GammaLocality](../LiYau/Form/GammaLocality.lean) proves strong
locality for all form elements.

[Form.LocalGamma](../LiYau/Form/LocalGamma.lean) and [Form.LocalIdentity](../LiYau/Form/LocalIdentity.lean)
construct a local Borel version, recover the global energy and prove invariance under
adding constants. The local domain uses open neighborhood representatives.

[Form.GammaAbsolute](../LiYau/Form/GammaAbsolute.lean) proves the local absolute-value
rule using a pointwise heat increment comparison and graph convergence.

[Form.EnergyStructure](../LiYau/Form/EnergyStructure.lean) constructs the compatible
energy interface. Its geometric inputs are the intrinsic Rademacher and local
slope properties. The C¹ chain rule and the sharp product rule are proved.

[Form.IntrinsicEnergy](../LiYau/Form/IntrinsicEnergy.lean) derives both geometric inputs
from the intrinsic-distance formula for this density. The resulting
`intrinsicEnergy` is compatible with the original form.

[Form.IntrinsicHeat](../LiYau/Form/IntrinsicHeat.lean) derives properness, geodesics
and the heat-kernel interface. [Form.IntrinsicLY](../LiYau/Form/IntrinsicLY.lean)
transfers the differential inequality directly from the form kernel on compact
spaces and for globally finite-energy solutions on complete intrinsic spaces.

[Form.GradientKernel](../LiYau/Form/GradientKernel.lean) constructs the gradient
interface from the same data, using the canonical bilinear density.

[Form.BridgeKernel](../LiYau/Form/BridgeKernel.lean) adds the bridge derivative and
exact Leibniz rule, yielding the compatible bridge interface.
[Form.GaussianKernel](../LiYau/Form/GaussianKernel.lean) supplies the averaged
Davies–Gaffney bounds. [Form.EntropyKernel](../LiYau/Form/EntropyKernel.lean)
proves the entropy derivative for bounded positive-time rows, a condition
proved on compact spaces and under the kernel Li–Yau estimate with δ > 0.

[Form.OrbitConverse](../LiYau/Form/OrbitConverse.lean) characterizes finite-energy weak solutions by L² evolution. [Form.InitialData](../LiYau/Form/InitialData.lean) characterizes L² initial values by an essential norm bound near zero. [Form.GlobalIff](../LiYau/Form/GlobalIff.lean) proves both directions of the measure representation on finite and infinite strips under LY with A, δ > 0 and Λ ≥ 0, with global energy on compact time windows on the solution side and L² potentials on the measure side. [Form.UniqueTrace](../LiYau/Form/UniqueTrace.lean) proves uniqueness under LY, allowing infinite total mass.

[Form.IntrinsicA](../LiYau/Form/IntrinsicA.lean) and [Form.IntrinsicAP](../LiYau/Form/IntrinsicAP.lean) prove Theorem A(a)–(d) from the intrinsic form and kernel LY. The normalized same-ball estimate uses an explicit constant independent of the exponent and accepts arbitrary representatives on the closure of the ball.

[Form.IntrinsicB](../LiYau/Form/IntrinsicB.lean) and [Form.IntrinsicBF](../LiYau/Form/IntrinsicBF.lean) prove Theorem B(a) and (b) from the intrinsic form and its kernel LY estimate with the same explicit constant for both conclusions. The domain version accepts arbitrary a.e. representatives.

[Form.SharpDecay](../LiYau/Form/SharpDecay.lean) proves the compact proposition from short-time kernel LY for the original form. [Form.SharpSpectrum](../LiYau/Form/SharpSpectrum.lean) identifies the first positive eigenvalue using the form generator and proves the exact centered operator norm.

[Form.PartDirichlet](../LiYau/Form/PartDirichlet.lean) constructs the regular zero-trace form on every open subspace and its strongly continuous L² heat semigroup. [Form.PartCK](../LiYau/Form/PartCK.lean) gives its jointly measurable kernel with pointwise composition and domination by the original kernel.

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

## Initial measure for positive weak solutions

The fixed-space proofs use a complete intrinsic Dirichlet form, its heat
kernel and kernel Li–Yau. On a nonempty space,
[positive_trace](../LiYau/Form/PositiveTrace.lean) gives a unique nonzero
regular initial measure for a positive weak solution. Its heat potential
is finite at every positive time in the strip and at every spatial point.
The measure can have infinite total mass.
[positive_iff](../LiYau/Form/PositiveIff.lean) also proves the converse.

[regular_positive](../LiYau/Form/TraceRegular.lean) constructs the time
derivatives of the representative on the whole strip. This yields
`Main.C_strip` and `Main.C_forever`, including a single version for the
infinite strip. [Form.WeakLocalLY](../LiYau/Form/WeakLocalLY.lean) gives the
local cylinder conclusion used by `Main.D_weak`. See the
[comparison of exceptional sets](MANUSCRIPT.md#c-and-d).

The [earlier conditional proofs](INTERFACES.md#conditional-weak-solution-proofs)
require extra assumptions. Their limitations matter even when the kernel is
smooth.

## Further examples

[Form.WBEReps](../LiYau/Form/WBEReps.lean) proves the same-ball (2,2)-Poincaré inequality directly from the intrinsic form, kernel, doubling and weak Bakry–Émery at a positive scale. [Form.RowBound](../LiYau/Form/RowBound.lean) supplies the required row bounds without LY or PHI.

[OU.Counterexample](../LiYau/OU/Counterexample.lean) proves the remark after Theorem C.
For the standard Gaussian line with generator `f'' − x f'`, the Mehler kernel
represents the form heat flow on all of L². The weak, quasi and quadratic
Bakry–Émery estimates hold with constant 1 at every scale. At each fixed
positive radius the doubling ratios are unbounded over centers. At each
positive time even an arbitrary finite additive cost cannot give the kernel
Li–Yau estimate for any nonnegative time derivative coefficient.

## Proof notes (routes that differ from the text)

* For the control metric, [Vector.BracketAccessible](../LiYau/Vector/BracketAccessible.lean)
  uses a reachable slice of maximal dimension. A transverse field would increase the
  dimension. Tangency passes to brackets, so full bracket rank makes the slice open.
  [Vector.TravelDistance](../LiYau/Vector/TravelDistance.lean) identifies the resulting
  travel time with the infimum of integrated polar speed bounds on absolutely continuous paths.
* For weighted dilations, [Vector.TriangularScaling](../LiYau/Vector/TriangularScaling.lean)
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
