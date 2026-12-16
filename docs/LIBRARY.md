# Guide to the Li–Yau library

For the main statements, start with the [theorem table](../README.md#main-theorems)
and the [index of manuscript results](MANUSCRIPT.md#statement-index). This guide
lists the supporting modules behind those statements, by topic. The [layout](#layout)
section explains the folders.

* [Compact bracket-generating systems](#compact-bracket-generating-systems)
* [Heat kernel construction](#constructing-the-heat-kernel)
* [Euclidean books](#euclidean-books), [trees](#local-and-real-trees) and [time changes](#bounded-time-changes)
* [Curvature-dimension estimates](#curvature-dimension-estimates) and [Lie groups](#lie-groups)
* [Dirichlet forms](#dirichlet-forms-and-intrinsic-estimates) and [weak solutions](#weak-solutions-from-a-dirichlet-form)
* [Initial measures](#initial-measure-for-positive-weak-solutions)

## Where to start

| Goal | Start here | Inputs that matter |
|---|---|---|
| Heat flow and weak solutions | [Form.HeatWeak](../LiYau/Form/HeatWeak.lean) | A complete Dirichlet form. The heat flow is constructed. |
| Heat kernel and initial measures | [Form.KernelExistence](../LiYau/Form/KernelExistence.lean) | Local doubling and Poincaré give a unique positive-time kernel. Adding Cheng–Yau gives weak Li–Yau and representation with a unique initial measure. |
| Positive solutions and unique initial measures | [Form.PositiveIff](../LiYau/Form/PositiveIff.lean), [Form.TraceRegular](../LiYau/Form/TraceRegular.lean) | Complete intrinsic space, standing kernel hypotheses and kernel Li–Yau. No global energy bound on the solution. |
| Theorems A and B | [Form.IntrinsicA](../LiYau/Form/IntrinsicA.lean), [Form.IntrinsicAP](../LiYau/Form/IntrinsicAP.lean), [Form.IntrinsicBF](../LiYau/Form/IntrinsicBF.lean) | The intrinsic form, its kernel and the stated Li–Yau estimate. |
| Theorems C and D | [Form.TheoremCD](../LiYau/Form/TheoremCD.lean) | Standing complete intrinsic form and kernel hypotheses. The equivalences are uniform over the chosen set of radii. |
| Lie groups | [Lie.GroupTheorem](../LiYau/Lie/GroupTheorem.lean), [Lie.Characterization](../LiYau/Lie/Characterization.lean), [CarnotTheorem](../LiYau/CarnotTheorem.lean) | Bracket generation on a connected group gives finite defect. Zero defect is equivalent to polynomial growth. Stratification and simple connectivity give dimension-only constants. |
| Smooth diffusion symbols | [Symbol.Metric](../LiYau/Symbol/Metric.lean), [Symbol.Corollaries](../LiYau/Symbol/Corollaries.lean) | Smooth positive density and finite polar metric inducing the topology for the intrinsic form. The generalized CD results use completeness, a smooth positive heat kernel, commutation and bounds on both gradients of heat evolutions of compact smooth data on closed positive-time windows. |
| Smooth vector fields on manifolds | [Vector.SmoothDensity](../LiYau/Vector/SmoothDensity.lean), [Vector.BracketJoint](../LiYau/Vector/BracketJoint.lean) | Smooth positive density gives the form. Full bracket rank gives the intrinsic metric. [Vector.OpenHormander](../LiYau/Vector/OpenHormander.lean) gives a jointly smooth kernel when the control metric is complete. [Parabolic.Hormander](../LiYau/Parabolic/Hormander.lean) proves the required distributional regularity. |
| General bracket-generating systems | [Vector.HormanderAll](../LiYau/Vector/HormanderAll.lean) | Smooth positive density and bracket generation give the local theorem and both all-time compact conclusions at arbitrary bracket length. |
| Weighted homogeneous fields | [Vector.WeightedAll](../LiYau/Vector/WeightedAll.lean), [Vector.BracketJoint](../LiYau/Vector/BracketJoint.lean) | Positive integer weights, degree one and bracket generation at the origin give the control metric, jointly smooth kernel and all-scale Li–Yau estimates at arbitrary bracket length. |
| Smooth flows and curvature | [CD.Kernel](../LiYau/CD/Kernel.lean), [BG.Poincare](../LiYau/BG/Poincare.lean) | Direct compact maximum principle or bounded comparison via heat barriers on complete conservative spaces. |

## Layout

Every module is a file under `LiYau/`. A family of modules on one topic has its own folder.
The module `LiYau.Form.Weak` is the file `LiYau/Form/Weak.lean`.

| Folder | Modules | Contents |
|---|---:|---|
| `Form/` | 371 | Strongly local Dirichlet forms: weak solutions, the density Γ, the intrinsic metric, the heat flow and its kernel, and Theorems A–D for the intrinsic form. |
| `Regular/` | 16 | Construction of the heat kernel from local doubling and the Poincaré inequality. With `Form/KernelExistence` this proves Lemma 2.4. |
| `Row/`, `Nash/` | 14 + 9 | Gaussian and weighted L² estimates for the rows p_t(x,·) of a kernel under local doubling. |
| `Weak/` | 8 | Weak solutions for an abstract kernel: comparison, evolution between positive times, regularity. |
| `Compact/` | 13 | Compact spaces: Proposition 4.10 and the mechanism of Proposition 5.3 on one compact cylinder. |
| `OU/` | 18 | The Ornstein–Uhlenbeck semigroup on the Gaussian line: the remark after Theorem C. |
| `Weight/` | 28 | Bounded time changes (Corollary 6.9). |
| `Symbol/`, `CD/`, `BG/` | 84 + 9 + 6 | Smooth diffusion symbols and the generalized curvature-dimension condition (Proposition 7.1, Corollaries 7.2 and 7.3). |
| `Interval/` | 41 | The Neumann form on an interval. It enters through the parabolic comparison in `CD/Maximum`. |
| `Vector/` | 268 | Smooth vector fields on manifolds: the associated form, the control metric and bracket-generating systems (Propositions 7.5 and 7.7, Theorem 7.6, Example 7.9). |
| `Parabolic/`, `Subelliptic/`, `Varying/`, `Signature/` | 37 + 34 + 75 + 13 | Regularity for bracket-generating systems: hypoellipticity of the heat operator, subelliptic estimates, estimates uniform over compact families of operators, and a model with iterated-integral coordinates for arbitrary step. |
| `Lie/`, `Group/`, `Haar/` | 149 + 42 + 13 | Lie groups with left-invariant bracket-generating fields: Haar measure, the invariant form and its kernel, the control metric, Theorem E, Theorem 7.10 and Corollary 7.13. The Carnot case, Proposition 7.12, is in the top-level [CarnotTheorem](../LiYau/CarnotTheorem.lean). |
| `Growth/`, `Rotation/`, `Levi/`, `Balanced/`, `Blow/` | 6 + 14 + 23 + 12 + 32 | Structure of Lie groups of polynomial growth, reached only through `Lie/Polynomial` and `Lie/Characterization`, that is, Theorem E and Theorem 7.10: invariant flags with bounded action, semisimple and nilpotent parts of derivations, Levi sections, conjugation-invariant neighborhoods and doubling at infinity. |
| `Tree/` | 46 | Arclength forms on local and real trees (Theorem 8.2). |
| `Graph/` | 8 | Finite metric graphs (Example 8.4). |
| `Book/` | 64 | Euclidean half-spaces glued along their boundary (Proposition 8.5) and the family of four books. |
| `Operator/`, `Smooth/` | 6 + 6 | Smooth families of bounded operators, of integrals and of L²-valued maps. |

The 154 files directly under `LiYau/` are of three kinds. The entry points are
[Main](../LiYau/Main.lean), [MainTheorems](../LiYau/MainTheorems.lean),
[AcrossSpaces](../LiYau/AcrossSpaces.lean), [Paper](../LiYau/Paper.lean) and the
[named axiom checks](../LiYau/Axioms.lean). The results for an abstract heat kernel
are named after the statements of the paper, for example [HeatKernel](../LiYau/HeatKernel.lean),
[Harnack](../LiYau/Harnack.lean), [Gaussian](../LiYau/Gaussian.lean), [PoincareA](../LiYau/PoincareA.lean),
[TheoremB](../LiYau/TheoremB.lean), [ThmC](../LiYau/ThmC.lean) and [TheoremD](../LiYau/TheoremD.lean).
The remaining files are auxiliary results on analysis, Lie algebras and paths.

`LiYau.Main` imports 801 modules, among them 124 of the top-level files and 352
of the 371 modules of `Form/`. It imports no module of `BG/`, `Book/`, `CD/`, `Compact/`, `Graph/`, `Interval/`, `OU/`, `Parabolic/`, `Regular/`, `Signature/`, `Subelliptic/`, `Symbol/`, `Tree/`, `Varying/` or `Vector/`.
[Paper](../LiYau/Paper.lean) imports 1565 modules and reaches these folders except `Regular/`, `OU/` and `Graph/`.
The library root [LiYau](../LiYau.lean) imports every module except the named checks.

## Compact bracket-generating systems

For smooth global fields and a smooth positive density on a nontrivial compact connected manifold without boundary, the following results use bracket generation at every point.

* [Parabolic.Hormander](../LiYau/Parabolic/Hormander.lean) proves `VectorForm.hormander` for the homogeneous distributional equation in charts. [Subelliptic.Interior](../LiYau/Subelliptic/Interior.lean) obtains a smooth representative from local integrability, the test identity and space-time bracket rank.
* [Vector.BracketGap](../LiYau/Vector/BracketGap.lean) identifies the first positive smooth eigenvalue λ₁ with the bottom of the positive form spectrum.

[Vector.HormanderAll](../LiYau/Vector/HormanderAll.lean) proves `SmoothDensity.compact_hormander`. It gives the kernel and solution bounds for all positive times with some δ ≥ 1 and zero defect, and the optimal gradient decay exponent λ₁. The same file proves the local result `SmoothDensity.local_hormander` without compactness. Neither theorem requires transverse symmetries or a uniform bound on bracket length as an input.

[Vector.OpenHormander](../LiYau/Vector/OpenHormander.lean) proves `SmoothDensity.local_weak_hormander` on a nontrivial connected manifold without boundary. The integrated weak equation on an open time set times an open spatial set gives a unique continuous representative there. For positive solutions this representative is smooth, strictly positive, regular in the form sense and satisfies pointwise Li–Yau at every admissible cylinder center. The constants and maximum radius can be chosen uniformly on a compact set of centers. Completeness is only needed for the separate global kernel construction `complete_smooth_kernel`.

### How the small-radius estimate works

1. [Varying.Parabolic](../LiYau/Varying/Parabolic.lean) bounds every space-time derivative by local L¹ mass, uniformly over compact smooth families of operators. [Varying.Harnack](../LiYau/Varying/Harnack.lean) proves a comparison between earlier and later values on a fixed neighborhood. [Varying.SmoothDrift](../LiYau/Varying/SmoothDrift.lean) allows arbitrary smooth horizontal drift.
2. [Varying.Chow](../LiYau/Varying/Chow.lean) gives a common neighborhood reachable in a prescribed positive time. [Varying.Limit](../LiYau/Varying/Limit.lean) transfers the comparison through a smooth family of scaled maps. It suffices to check bracket rank at the limiting center.
3. [Varying.StepTwo](../LiYau/Varying/StepTwo.lean) constructs such maps at step-two points.

4. For arbitrary order, [Signature.Model](../LiYau/Signature/Model.lean) uses coordinates indexed by nonempty words up to a finite length. Differentiating a coordinate along a generator removes the matching initial letter.

5. [Signature.Induction](../LiYau/Signature/Induction.lean) proves that evaluation at the projected point agrees to the required order with a finite series of iterated derivatives. [Varying.Approximate](../LiYau/Varying/Approximate.lean) corrects the error in an extra copy of the target space. [Signature.Interior](../LiYau/Signature/Interior.lean) proves `Signature.dg08` for smooth bracket-generating fields with smooth horizontal drift.

### Weighted homogeneous systems

[Vector.WeightedAll](../LiYau/Vector/WeightedAll.lean) proves `VectorForm.weighted_all` for smooth fields on a nonempty finite coordinate space with positive integer weights. Its proof uses a graded basis of bracket fields and scaled maps. The constants work at every center and every positive radius. [Vector.Grushin](../LiYau/Vector/Grushin.lean) and [Vector.Martinet](../LiYau/Vector/Martinet.lean) check the hypotheses in explicit families.

## Constructing the heat kernel

[Form.KernelExistence](../LiYau/Form/KernelExistence.lean) proves `lem:kernel-from-VD-PI` from local doubling and the same-ball (2,2)-Poincaré inequality on a single positive range of radii. It constructs a strictly positive symmetric kernel representing the heat semigroup at every positive time, with joint continuity and pointwise Chapman–Kolmogorov.

[Regular.Heat](../LiYau/Regular/Heat.lean) obtains local bounds from the Nash iteration before a kernel is available. [Regular.Small](../LiYau/Regular/Small.lean) and [Regular.Raise](../LiYau/Regular/Raise.lean) use a De Giorgi sublevel iteration and a logarithmic test to raise the essential infimum. [Regular.Decay](../LiYau/Regular/Decay.lean) controls oscillations uniformly for initial data in the unit ball of L². [Regular.Evaluation](../LiYau/Regular/Evaluation.lean) constructs continuous evaluation rows and [Regular.Barrier](../LiYau/Regular/Barrier.lean) excludes zero rows by applying the sublevel estimate to resolvents of ball indicators.

## Euclidean books

[Book.Theorem](../LiYau/Book/Theorem.lean) proves `prop:euclidean-books` for every page dimension `d + 1` and `N ≥ 2` pages. For both the kernel and all positive weak solutions the least coefficient at zero defect is `(N − 1)²`.

[Book.Dirichlet](../LiYau/Book/Dirichlet.lean) closes compact Lipschitz functions in the sum of the pagewise Sobolev norms. [Book.Gamma](../LiYau/Book/Gamma.lean) identifies the energy density and [Book.Intrinsic](../LiYau/Book/Intrinsic.lean) recovers the glued metric.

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

## Curvature-dimension estimates

[CD.Compact](../LiYau/CD/Compact.lean) and [CD.Positive](../LiYau/CD/Positive.lean) prove the two-gradient estimate directly by a maximum principle on compact manifolds. [CD.Kernel](../LiYau/CD/Kernel.lean) gives the Li–Yau and Poincaré corollaries for a smooth heat kernel satisfying the classical equation.

[BG.Smooth](../LiYau/BG/Smooth.lean) passes differential estimates on smooth nonnegative densities to the heat kernel by strong convergence after half the heat time. [BG.Poincare](../LiYau/BG/Poincare.lean) derives Li–Yau and the real integral same-ball (1,1)-Poincaré inequality from the horizontal part of the Baudoin–Garofalo semigroup estimate. [Symbol.Classical](../LiYau/Symbol/Classical.lean) proves the two-gradient estimate under the standing hypotheses, including stochastic completeness and bounded heat gradients. The abstract input is explicit in `Kernel.BG.Semigroup` with b = 1 + 3κ/(2ρ₂) and R = max(0, −ρ₁).

[Symbol.Conservative](../LiYau/Symbol/Conservative.lean) derives conservation when the integrated vertical energy is bounded over compact positive-time intervals. In the ordinary Bakry–Émery case the auxiliary symbol is zero.

## Lie groups

[CarnotTheorem](../LiYau/CarnotTheorem.lean) proves the dimension-only cylinder, kernel, weak-solution and first-power gradient estimates from stratification of the Lie algebra on a simply connected group. [CarnotLayers](../LiYau/CarnotLayers.lean) indexes the first layer by zero with weight one. [Lie.IntegrateEquiv](../LiYau/Lie/IntegrateEquiv.lean) integrates bracket-preserving linear equivalences to smooth group automorphisms.

[Lie.AdBracket](../LiYau/Lie/AdBracket.lean) identifies the infinitesimal adjoint action with Mathlib’s Lie bracket. [Lie.Hormander](../LiYau/Lie/Hormander.lean) proves that the standard Lie span condition is equivalent to `Horizontal.Generates`. Apply `Hormander.generates` to use the metric and heat results below.

[Lie.AdRank](../LiYau/Lie/AdRank.lean) gives a finite rank test for `Horizontal.Generates`. Start with the horizontal subspace and add its images under the infinitesimal adjoint operators. It suffices to perform as many steps as the manifold dimension. [Lie.AdDerivative](../LiYau/Lie/AdDerivative.lean) and [Lie.AdSmooth](../LiYau/Lie/AdSmooth.lean) prove stability of the span of arbitrarily short conjugates under these operators. This yields the control metric with its original topology and the exact open-ball criterion `Generates.travel_iff`.

[Lie.WeakGrowth](../LiYau/Lie/WeakGrowth.lean) and [Lie.WeakEntropy](../LiYau/Lie/WeakEntropy.lean) give weak-solution converses. With local doubling, scale-invariant weak Li–Yau is equivalent to global doubling. A kernel and a weak estimate force the squared volume entropy to be at most the defect. [Lie.GeneratedLY](../LiYau/Lie/GeneratedLY.lean) works directly with travel times for its pointwise cylinder conclusion.

[Lie.BallBox](../LiYau/Lie/BallBox.lean) and [Lie.LocalPower](../LiYau/Lie/LocalPower.lean) prove the local ball-box theorem and two-sided small-ball power growth directly from bracket generation. [Lie.GroupTheorem](../LiYau/Lie/GroupTheorem.lean) gives kernel, weak and smooth estimates on connected Lie groups. [Lie.Polynomial](../LiYau/Lie/Polynomial.lean) deduces global doubling, zero-defect Li–Yau and the first-power gradient estimate from a polynomial upper volume bound alone.

The large-scale proof goes through the adjoint representation. [Lie.AdBound](../LiYau/Lie/AdBound.lean) and [Lie.AdFlag](../LiYau/Lie/AdFlag.lean) give an invariant flag with bounded action on each quotient. [Lie.Levi](../LiYau/Lie/Levi.lean) splits off the compact-type quotient. [Blow.General](../LiYau/Blow/General.lean) combines separate finite covers for the solvable radical and the lifted rotations. The covering argument allows noninjective charts and does not assume simple connectivity.

[Haar.Smooth](../LiYau/Haar/Smooth.lean) constructs the smooth positive Haar density. [Lie.InvariantKernel](../LiYau/Lie/InvariantKernel.lean) applies parabolic regularity to the invariant fields and proves that every kernel section solves the classical equation. [Lie.SmoothIff](../LiYau/Lie/SmoothIff.lean) proves equivalence of the smooth and kernel inequalities with identical constants. [Lie.Characterization](../LiYau/Lie/Characterization.lean) gives polynomial growth equivalently for the kernel, positive weak solutions and positive smooth solutions.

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
by zero in time.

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
* The direct bounded time change uses the same underlying set with two compatible metrics.
