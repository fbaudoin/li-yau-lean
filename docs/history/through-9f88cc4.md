> Historical development notes through commit 9f88cc4. For current results see [PROGRESS.md](../../PROGRESS.md).

# Li–Yau formalization | 14 December 2026

The sharp compact-space proof builds on local commit `04618ac` in
[fbaudoin/li-yau-lean](https://github.com/fbaudoin/li-yau-lean).
The current manuscript is `tex version/Li_Yau_formalized.tex`.

## Current status

* [SymbolLineAnalytic](../../LiYau/SymbolLineAnalytic.lean) proves both standing heat properties in model dimension one at arbitrary coupling, with no overlap hypothesis. [SymbolLineWeak](../../LiYau/SymbolLineWeak.lean) proves the signed estimate and, for nonnegative curvature on a nontrivial space, both the two-symbol estimate and the ordinary estimate with effective dimension N(1 + κ/ρ₂) for the same unique trace.
* For arbitrary dimension, [SymbolBandConsequences](../../LiYau/SymbolBandConsequences.lean) allows Gaussian growth on arbitrarily distant thin annuli. [SymbolDirectional](../../LiYau/SymbolDirectional.lean) tests a single proper function. [SymbolDenseScalar](../../LiYau/SymbolDenseScalar.lean) proves the conclusion from a dense exterior scalar decomposition with a transverse remainder. The remaining priority is the noncompact higher-dimensional implication for κ > 0 without any of these additional conditions.

* [SymbolSplitCorollaries](../../LiYau/SymbolSplitCorollaries.lean) derives both standing heat assumptions from generalized CD and commutation on a complete polar space with smooth positive density and smooth positive form kernel, provided the common directions satisfy a uniform length comparison on a dense set. This covers transverse symbols and uniformly dominated auxiliary energies, including κ > 0. The case without an additional condition remains open.

* [SymbolShellGrowth](../../LiYau/SymbolShellGrowth.lean) proves equivalence of the two standing heat assumptions with existence of one smooth proper function ≥ 1 with bounded horizontal energy and a lower bound on its Laplacian. New sufficient conditions cover nonuniform nested cutoffs, proper projections and growth bounds on finitely many coordinates.

* [SymbolCutoffIff](../../LiYau/SymbolCutoffIff.lean) proves both heat assumptions and both fourth moments for κ = 0. For arbitrary coupling, [SymbolExhaustion](../../LiYau/SymbolExhaustion.lean) proves equivalence to uniform smooth cutoffs with upper bounds on Γ(g) and Lg. The remaining noncompact problem for κ > 0 is constructing these cutoffs without a bound on the overlap or another spatial criterion.

* [OUCounterexample](../../LiYau/OUCounterexample.lean) proves the Ornstein–Uhlenbeck remark after `thm:elliptic-LY`. The gradient estimates in (iii), (v) and (vi) hold at every scale on the Gaussian line. Uniform local volume doubling fails at every positive scale and there is no kernel Li–Yau bound.

* [LiePositiveStrips](../../LiYau/LiePositiveStrips.lean) identifies the smooth representative of a positive weak solution on a finite or infinite strip. [LieForever](../../LiYau/LieForever.lean) proves `Horizontal.Hormander.forever_iff`, `polynomial_forever` and `entropy_forever`. Testing on solutions defined for all positive times suffices for the same constants, the zero-defect characterization and the entropy lower bound on the defect.

* [SymbolBakry](../../LiYau/SymbolBakry.lean) gives conservation of mass from ordinary finite-dimensional Bakry–Émery CD on a complete polar space with smooth positive density and a smooth strictly positive form heat kernel. No heat-gradient bound is assumed. When the curvature lower bound is nonnegative, the coefficient of the logarithmic time derivative is 1 and the cost is N/(2t). This holds for the kernel, positive classical solutions and the continuous representatives of positive weak solutions, with the form inequality almost everywhere in space.
* [SymbolAnalyticIff](../../LiYau/SymbolAnalyticIff.lean) characterizes the two heat assumptions by spatial fourth moments on closed positive-time windows. [SymbolProportional](../../LiYau/SymbolProportional.lean) derives both from generalized CD and commutation when the symbols are proportional off a compact set. [SymbolGraphAnalytic](../../LiYau/SymbolGraphAnalytic.lean) gives an alternative sufficient condition involving only the spatial operators. [SymbolUncoupled](../../LiYau/SymbolUncoupled.lean) derives conservation and horizontal gradient bounds for κ = 0 without an assumption at infinity.
* [SymbolMetric](../../LiYau/SymbolMetric.lean) proves `prop:intrinsic-id`. [SymbolCorollaries](../../LiYau/SymbolCorollaries.lean) proves `cor:BG-LY` and `cor:BG-Poincare` directly from generalized CD, commutation and the standing analytic hypotheses. [SymbolCDWeak](../../LiYau/SymbolCDWeak.lean) gives the two-gradient estimate along flows for the unique heat-potential representative. The general two-symbol argument uses gradient bounds for compact smooth data on closed positive-time windows and conservation of mass. [SymbolConservative](../../LiYau/SymbolConservative.lean) can supply conservation given bounded integrated vertical energy on those windows.
* [ParabolicHormander](../../LiYau/ParabolicHormander.lean) proves `VectorForm.hormander` with the exact `HormanderInput` signature. [VectorBracketJoint](../../LiYau/VectorBracketJoint.lean) constructs jointly smooth heat kernels on compact bracket-generating manifolds and for weighted homogeneous systems.
* [VectorWeightedAll](../../LiYau/VectorWeightedAll.lean) proves `VectorForm.weighted_all`, both parts of `prop:homogeneous-LY` for positive integer weights and arbitrary bracket length. Explicit examples include `grushin_all` and `martinet_all`.
* [VectorStepAll](../../LiYau/VectorStepAll.lean) proves `SmoothDensity.local_step_two` and `SmoothDensity.compact_step_two_all` for systems whose fields and first brackets span. Both parts of `thm:compact-LY` hold for all positive times in this case, with no supplied DG estimates or transverse symmetries.
* Under general bracket generation, [VectorBracketTail](../../LiYau/VectorBracketTail.lean) gives compact Li–Yau with time coefficient 1 and sharp gradient decay at the first positive eigenvalue after every positive waiting time. Constants may depend on the waiting time. [VectorGlobalL1](../../LiYau/VectorGlobalL1.lean) gives global L¹ Poincaré under the same geometric hypotheses.
* [SignatureInterior](../../LiYau/SignatureInterior.lean) proves `Signature.dg08` at arbitrary bracket length. [VectorHormanderAll](../../LiYau/VectorHormanderAll.lean) gives `SmoothDensity.local_hormander` and `SmoothDensity.compact_hormander` with no extra analytic input, completing both parts of the compact theorem.
* [LiePolynomial](../../LiYau/LiePolynomial.lean) proves global doubling and the first-power gradient inequality on connected Lie groups from the polynomial volume upper bound. [LieCharacterization](../../LiYau/LieCharacterization.lean) proves Theorem E(b) for the kernel, positive weak and positive smooth solutions.
* [VectorOpenHormander](../../LiYau/VectorOpenHormander.lean) proves the pointwise local estimate on the positive smooth representative of an integrated weak solution. It also supplies jointly smooth kernels on complete bracket-generating manifolds.
* [BookPageExtension](../../LiYau/BookPageExtension.lean), [BookBoundarySlices](../../LiYau/BookBoundarySlices.lean) and [BookKirchhoff](../../LiYau/BookKirchhoff.lean) give the matching trace description of the Euclidean book and its full Kirchhoff generator domain.

## Compact spaces

[CompactGap.lean](../../LiYau/CompactGap.lean) proves conservation of mass
(`GradientKernel.compact_mass`) and a positive L² spectral gap
(`GradientKernel.exists_spectralGap`) for compact spaces. For nonempty spaces
the proof takes the minimum of the time-one kernel and uses symmetry to
extend the exponential bound from [1, 2] to every positive time.
`TKernel.logp_floc_of_kernel` derives local form-domain membership by the
chain rule. Thus `TKernel.compact_abstract_a_of_short_time` proves
Proposition `prop:compact-abstract` (a) from the short-time inequality alone
within the compact `TKernel` interface.

[CompactSharp.lean](../../LiYau/CompactSharp.lean) completes both parts of
`prop:compact-abstract`. In `CDKernel.compact_abstract`, the least positive
eigenvalue of the negative strong L² generator is the greatest gradient
decay rate. The proof works with `A, Λ ≥ 0`, `δ > 0`, `t₀ > 0` on nontrivial
compact spaces within the existing interface. The exceptional set can
depend on the time and the form-domain function.

- [CompactNorm.lean](../../LiYau/CompactNorm.lean) uses Arzelà–Ascoli to maximize
  the time-one L² contraction ratio on mean-zero data.
- [CompactSpectrum.lean](../../LiYau/CompactSpectrum.lean) proves positivity,
  all-time sharp decay and the pointwise heat eigenfunction identity.
- [CompactGenerator.lean](../../LiYau/CompactGenerator.lean) proves minimality among
  positive generator eigenvalues using the strong L² right derivative.
  `GradientKernel.compact_spectral_theorem` in CompactSharp includes the
  exact operator norm in `eq:spectral-gap` for every nonnegative time.
- CompactSharp derives form-domain membership and positive energy, then
  applies the two bounds from [CompactPositiveRate.lean](../../LiYau/CompactPositiveRate.lean).
  No spectral or eigenfunction hypothesis remains in the final proposition.

## Positive weak solutions

[WeakRepresentation.lean](../../LiYau/WeakRepresentation.lean) proves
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

- [FormWeak](../../LiYau/FormWeak.lean) and [FormIdentity](../../LiYau/FormIdentity.lean)
  give the local L²(J;F) formulation and the integrated equation for every
  lift. Strong locality justifies changing the lift.
- [FormLinear](../../LiYau/FormLinear.lean) and [FormDirichlet](../../LiYau/FormDirichlet.lean)
  prove a.e. invariance for measurable versions, linearity and the constant
  solution property using core approximation and Markov truncation.
- [FormMollify](../../LiYau/FormMollify.lean) proves the slice equation and its
  converse for smooth lifts. FormApprox, FormRealize and FormRegularize
  connect the form-valued and scalar convolutions by Fubini.
- [FormInterior](../../LiYau/FormInterior.lean) proves `Weak.approximants` for
  solutions admitting a continuous version. One sequence works on all
  interior boxes. Each time derivative has a smooth local form-domain lift.

- [FormMultiplier](../../LiYau/FormMultiplier.lean) extends the bounded Lipschitz
  product estimate from the core to the complete form domain. Under the
  identification of the form with the energy structure in `Compatible`,
  [FormCaloric](../../LiYau/FormCaloric.lean) proves `Weak.regular_approx`.
- [FormStrong](../../LiYau/FormStrong.lean) proves strong L² convergence in the
  form norm by time translation. [FormLogCompact](../../LiYau/FormLogCompact.lean)
  proves local L¹ convergence of logarithmic energy densities for continuous
  strictly positive solutions, assuming jointly measurable versions of the
  solution and log densities, including those of the mollifications.

[FormStrip](../../LiYau/FormStrip.lean) gives the translated cylinder property.
The original bridge uses `W.Weak = D.Cylinder`. The new proof in
[FormEvolution](../../LiYau/FormEvolution.lean) uses just regular approximation
for the comparison and evolution arguments. It assumes `D.AcceptsRegular G.S`
to apply the kernel's regular-solution comparison on interior boxes.
[FormPositive](../../LiYau/FormPositive.lean) derives strict positivity of a
continuous representative from a.e. positivity under the kernel LY hypotheses.
On a finite strip, `positive_form_representation` and `positive_form_LY`
now start from `D.PositiveWeak` and such a continuous representative,
without `WeakSolData` or any log-density measurability hypothesis.

## Continuous versions under weak PHI

[FormHarnack](../../LiYau/FormHarnack.lean) states `WeakPHI` for the integrated
equation and proves local boundedness. [FormOscillation](../../LiYau/FormOscillation.lean)
proves geometric decay of essential oscillation. [EssentialVersion](../../LiYau/EssentialVersion.lean)
takes limits along neighborhoods ignoring null sets, using second
countability for a.e. agreement. This proves continuity directly on open
products without separately gluing versions.
[FormVersion](../../LiYau/FormVersion.lean) proves `Weak.positive_version` and
`Cylinder.version`, including strict positivity. These regularity results
need no kernel or abstract solution predicate. They assume weak PHI
and prove continuity without a quantitative Hölder estimate.

[FormRepresentation](../../LiYau/FormRepresentation.lean) combines this result
with kernel LY, form compatibility and acceptance of regular solutions.
`form_LY_of_weakPHI` constructs a continuous version, representation
and Li–Yau bound together. `form_representation_forever_of_weakPHI`
gives the representation on the infinite strip.

## Regular PHI implies weak PHI under elliptic continuity

- [FormElliptic](../../LiYau/FormElliptic.lean) isolates `EllipticContinuity`.
  It asks only for a continuous representative of the first element in a
  sequence of successive weak Laplacians in the form domain on a ball.
  Baire category on the closed space of such sequences yields joint
  continuity of evaluation.
- [FormSlices](../../LiYau/FormSlices.lean) uses difference quotients to obtain
  pointwise derivatives and proves `Equation.regular_mollification`.
  [FormPositiveMoll](../../LiYau/FormPositiveMoll.lean) proves positivity
  preservation by testing averages. [FormSubsequence](../../LiYau/FormSubsequence.lean)
  extracts a common a.e. convergent subsequence using the graph norm.
- [FormTransfer](../../LiYau/FormTransfer.lean) derives `D.WeakPHI` from regular
  PHI with unchanged radii and constant. It uses no weak version theorem.
  [FormRepresentation](../../LiYau/FormRepresentation.lean) now gives
  `form_LY_of_elliptic` and `form_representation_forever_of_elliptic`.
  They retain the kernel LY, complete Dirichlet form, `Compatible` and
  `AcceptsRegular` assumptions and use elliptic continuity.
- [FormResistance](../../LiYau/FormResistance.lean) proves elliptic continuity
  under a local resistance bound on continuous core functions. This is
  a sufficient condition for a restricted class of spaces.

## Weak-solution foundations under kernel Li–Yau

[FormDual](../../LiYau/FormDual.lean) proves `Weak.cutoff_derivative` directly
from the definition for any compactly supported bounded form multiplier.
The derivative pairs with φ as −ℰ(u,χφ) and lies in L²(J;F*).

[FormKernelContinuity](../../LiYau/FormKernelContinuity.lean) proves
`LinkKernel.elliptic_of_LY`. FormHeatBounds starts with a polynomial
small-time bound for signed L² data. FormHeatCut confines the extra
Poisson terms to the cutoff region. FormHeatGain and FormHeatIteration
gain a power of √t at each step along the Laplacian sequence, giving
continuity without a resistance assumption or weak PHI.

[FormFoundations](../../LiYau/FormFoundations.lean) derives weak PHI, continuous
versions, initial measures, continuous time derivatives and the pointwise-in-time
Li–Yau bound on finite and infinite strips. Use `weak_foundations` or
`weak_foundations_forever`. These use kernel LY and the existing analytic
kernel interface, a complete Dirichlet form, `Compatible`, `AcceptsRegular`
and `AcceptsPoisson`. The last identification sends the integrated spatial
test identity on balls to the kernel's Poisson predicate.
[FormCharacterization](../../LiYau/FormCharacterization.lean) proves D(a) with
`D.WeakPHI`. Only the converse uses the assumption that regular solutions
on closed cylinders solve the integrated equation on a neighborhood.

[FormJointDensity](../../LiYau/FormJointDensity.lean), FormLogVersions,
FormLogSubsequence and FormCylinderDensity construct measurable densities
and prove local L¹ convergence with subsequential a.e. convergence.
FormLocalApprox and FormLocalEstimate transfer the regular estimate.
[FormLocalFoundations](../../LiYau/FormLocalFoundations.lean) proves D(c)
in the forward direction for the integrated equation. Its log density
agrees with Γ(log v) a.e. in space for almost every interior time.
The direct proof leaves the older `WeakSolData` interface unchanged and
does not assert global measurability for arbitrary exterior values.

## Converse of Theorem D(c) for the integrated equation

[FormLocalConverse](../../LiYau/FormLocalConverse.lean) proves
`LinkKernel.localChar_i_iff_c_form` for finite R₀ > 0 with C > 0 and δ ≥ 1.
The weak condition `FormLocLY` packages the continuous version, derivative,
locally integrable log density and product-a.e. quarter-cylinder estimate.
For the converse, `locLY_of_form` uses `Compatible`, `IsDirichlet` and
the identification of regular kernel solutions with `D.RegularOn` on an
open product neighborhood. It uses no kernel LY or PHI assumption.

Continuity identifies the representative and its derivative in the interior.
[FormTimeLimit](../../LiYau/FormTimeLimit.lean) selects good times approaching
each target, including the terminal time, with geometric convergence of
the cutoff lift in the form norm. `Compatible.rapid_density` and the log
chain rule pass the bound to the target for a.e. spatial point. The
constants are unchanged. `locLY_to_i` then recovers kernel LY.

## Concrete form and kernel compatibility

[ModelForm](../../LiYau/ModelForm.lean) verifies `IsDirichlet`, `Compatible` and
`AcceptsPoisson` for the Dirac probability measure on Unit, with domain ℝ,
constant inclusion and zero energy. The original `S1.Sol` requires global
constancy even when the equation is only imposed locally. The separate
`Model.localKernel` preserves the spatial data and uses the classical local
equation v′ = vt = 0 on a neighborhood of each point.

- [ModelEquation](../../LiYau/ModelEquation.lean) tests against 1 and integrates
  by parts in time. The fundamental lemma of the calculus of variations
  gives a zero derivative, first a.e. and then everywhere by continuity.
- [ModelLocal](../../LiYau/ModelLocal.lean) proves `accepts_regular_one`.
  [ModelLink](../../LiYau/ModelLink.lean) proves `regular_one` on an open product
  neighborhood of each closed cylinder and verifies PHI with constant 1.
- [ModelFoundations](../../LiYau/ModelFoundations.lean) applies both direct
  characterizations at every finite positive scale and derives
  `positive_constant_one` from the infinite-strip representation. These
  applications have no remaining abstract compatibility hypotheses.

The model has zero energy and lies outside the paper's two-point setting.

## Nontrivial example on the unit interval

- [IntervalForm](../../LiYau/IntervalForm.lean) constructs the complete graph
  domain in L² × L² for the weak derivative on [0,1]. It proves the exact
  graph norm and integral energy identities.
- [IntervalLocal](../../LiYau/IntervalLocal.lean) uses compactly supported tests
  and the fundamental lemma of the calculus of variations to prove
  locality of the derivative, injectivity of the value map and strong locality.
- [IntervalCore](../../LiYau/IntervalCore.lean) embeds classical functions,
  proves L² and uniform density by polynomial approximation and computes
  energy one for the coordinate function.
- [IntervalAC](../../LiYau/IntervalAC.lean) proves both directions of the
  absolutely continuous representative theorem. Subtracting a primitive
  of the weak derivative reduces uniqueness to testing against continuous
  functions of mean zero. [IntervalDirichlet](../../LiYau/IntervalDirichlet.lean)
  proves energy contraction for all 1-Lipschitz maps and assembles
  `Interval.dirichlet : form.IsDirichlet`.
- [IntervalNeumann](../../LiYau/IntervalNeumann.lean) proves `poisson_iff` for
  arbitrary L² data. The gradient has an absolutely continuous representative
  with zero endpoint values and derivative equal to the datum. The converse
  follows by integration by parts. `form_poisson_iff` identifies this global
  equation with the project's mass and energy tests for form-valued data.

## Neumann spectrum and heat evolution

- [IntervalCosine](../../LiYau/IntervalCosine.lean) proves `mode_poisson` using
  the endpoint characterization. The form eigenvalue is (nπ)² for −L.
  The squared norms are 1 for n = 0 and 1/2 for n > 0.
- [IntervalBasis](../../LiYau/IntervalBasis.lean) proves uniform density by
  Stone–Weierstrass. The product identity closes the cosine span under
  multiplication and cos(πx) separates points. `mode_complete` transfers
  density to L².
- [IntervalEvolution](../../LiYau/IntervalEvolution.lean) proves `wave_weak`
  and `finite_heat_weak` from the form equation on measurable products,
  using smooth form-valued paths on compact time windows.
- [IntervalKernel](../../LiYau/IntervalKernel.lean) constructs the cosine series
  with weights 1 and 2. A summable majorant on t ≥ a > 0 gives joint
  continuity and permits integration against continuous tests.
  [IntervalSemigroup](../../LiYau/IntervalSemigroup.lean) proves `kernel_mode`,
  `kernel_mass`, `kernel_semigroup` and `kernel_finite`.

## Time derivatives and the Neumann heat equation

[IntervalTime](../../LiYau/IntervalTime.lean) proves `kernel_iteratedDeriv` and
`timeSeries_continuous` for all orders k. On t ≥ a > 0 the majorant is
2(nπ)²ᵏ exp(−an), summable for every fixed k. This bound is uniform in
both spatial variables. [IntervalTimeIntegral](../../LiYau/IntervalTimeIntegral.lean)
passes the derivatives through integration against L¹ data. Positive-order
derivatives have zero mass and obey the differentiated semigroup law.

[IntervalHeatEquation](../../LiYau/IntervalHeatEquation.lean) extends the second
spatial argument by the cosine series on ℝ. `row_neumann` proves that its
ordinary derivatives at 0 and 1 vanish. `kernel_heat_equation` proves
the pointwise equation at every positive time, including the endpoints.
`kernel_poisson` uses the interval generator characterization to obtain
a form-domain row whose weak Laplacian represents the time derivative.

## Strict positivity on the interval

[IntervalGaussian](../../LiYau/IntervalGaussian.lean) proves absolute convergence
of the shifted image sum and uses Poisson summation with a purely imaginary
linear term to obtain `gaussian_identity`. Taking real parts gives the
period-two cosine series. [IntervalPositive](../../LiYau/IntervalPositive.lean)
combines the series at x−y and x+y, counting the zero frequency once.
`kernel_images` identifies the result with the original kernel.
`kernel_gaussian_lower`, `kernel_pos` and `kernel_uniform_lower` hold
for all t > 0 on the closed interval. The last bound is
exp(−1/(4t))/(2√(πt)), uniform in x and y.

## Strongly continuous Neumann semigroup on L²

[IntervalContraction](../../LiYau/IntervalContraction.lean) proves
`heat_sq_le` by integrating the tangent-line inequality against a
positive kernel row of mass one. Symmetry and Fubini give `heat_integral`
for integrable data, hence `heat_contraction` for all L² representatives.
[IntervalOperator](../../LiYau/IntervalOperator.lean) constructs the continuous
linear operator `P t`. It is defined as the identity for t ≤ 0, and the
semigroup statements use only nonnegative times. The kernel formula holds
a.e. at positive times. Equality on the dense cosine span gives `P_add`.

[IntervalStrong](../../LiYau/IntervalStrong.lean) proves `P_norm` using the
constant mode. Contraction controls the approximation error uniformly in
time, giving `P_continuous` on [0,∞) and `P_strong` at zero. The squared
integral formulation `heat_strong` applies to every real L² representative.
`Interval.l2_strong` matches the hypothesis in `GradientKernel`.

[IntervalDensity](../../LiYau/IntervalDensity.lean) constructs the local derivative
`slopeD` from continuous representatives. Its value is invariant under
constant shifts and local a.e. changes. [IntervalEnergy](../../LiYau/IntervalEnergy.lean)
proves `slopeD_lift`, `cross_energy`, `gamma_energy` and the sharp bound
Γ(f) ≤ k² a.e. on any open set where f is k-Lipschitz.
[IntervalGlue](../../LiYau/IntervalGlue.lean) proves the product rule and
`localForm_iff`. Together these establish both underlying compatibility
conditions for the closed form, including the converse for arbitrary
global representatives.

[IntervalGradient](../../LiYau/IntervalGradient.lean) proves `log_kernel_slope`
and `chain_log` for every t > 0 and x, with an exceptional set in y
that may depend on t and x. The Neumann identity `kernel_poisson` gives
`ibp_form` for all form tests and `ibp` for Lipschitz tests. None of
these interval proofs assumes an abstract gradient kernel.

## Interval gradient kernel

[IntervalSlope](../../LiYau/IntervalSlope.lean) proves `local_slope` from the
fundamental theorem of calculus on subintervals of a form patch. If
Γ(f) ≤ q a.e. on an open set and f and q are continuous there, each
k > √q(x) is a Lipschitz bound on a neighborhood of x. This includes
relative neighborhoods of the endpoints.

[IntervalCalculus](../../LiYau/IntervalCalculus.lean) proves local additivity
using a countable subcover, contraction under 1-Lipschitz maps and the
C¹ chain rule on the compact range of a continuous form representative.
[IntervalStructure](../../LiYau/IntervalStructure.lean) constructs the interval
`EnergyStructure`, `HeatKernelSpace` and `GradientKernel` and proves
`FormData.Compatible`. The resulting `multiplier` supplies the estimate
in Lemma `lem:Lipschitz-calculus` (b) on the complete domain.

[IntervalBridge](../../LiYau/IntervalBridge.lean) constructs `Interval.bridgeKernel`
from the Neumann form and cosine series. The proof of `bridge_time_deriv`
bounds the derivative on a compact window inside (0,t) for continuous
tests. For continuous form tests, `bridge_pair_deriv` applies the
Neumann identity to both terms, using `product_lift` for the tests.
The cross-energy formula `bridge_cross` and the Lipschitz-test identity
`bridge_deriv` verify equations `eq:bridge-cross` and
`eq:bridge-derivative` of Lemma `lem:bridge` for all 0 < s < t.
The construction does not use a Li–Yau bound.

## Interval entropy interpolation

[IntervalEntropy](../../LiYau/IntervalEntropy.lean) constructs `Interval.entropyKernel`.
The signed derivative identity `slopeD_chain` yields both bilinear chain
rules. The common differentiation argument `weighted_time_deriv` in
[IntervalBridge](../../LiYau/IntervalBridge.lean) now allows a C¹ transform
of the forward row. For C² transforms on (0,∞), `phi_pair_deriv` uses
the Neumann identity twice and `phi_deriv` cancels the mixed terms.
The entropy pairing holds for ε ≥ 0. At ε = 0, `entropy_deriv` gives
the negative integral of the backward row times Γ(u)/u and
`entropy_antitone` gives monotonicity on the open time interval.
These results require no Li–Yau bound and concern kernel rows only.

## Sharp Li–Yau bound on the interval

[IntervalLiYau](../../LiYau/IntervalLiYau.lean) proves geodesicity, sums the
Gaussian Harnack comparisons and applies `LY_iff_kernel_harnack` to
obtain `li_yau` with parameters (1/2, 0, 1). The theorem
`li_yau_pointwise` uses continuity and full support to give the classical
derivative inequality at every point of [0,1]. Both bridge endpoint
limits now hold for all continuous tests. [IntervalSharp](../../LiYau/IntervalSharp.lean)
proves that for Λ ≥ 0 and δ ≥ 1, the inequality holds iff A ≥ δ/2.

[IntervalFlow](../../LiYau/IntervalFlow.lean) proves `flow_li_yau` for arbitrary
nonzero finite measures, including singular ones. The theorems
`flow_representation` and `evolution_li_yau` apply on (0,T) to continuous
positive evolutions satisfying the semigroup identity. The uniform lower
bound on a single kernel row ensures finiteness of the initial trace.

## From the integrated interval equation to Proposition `prop:positive`

[IntervalWeakModes](../../LiYau/IntervalWeakModes.lean) applies time mollification
to each form lift. Testing against `mode n` makes the backward exponential
times the corresponding coefficient constant. Almost-everywhere convergence
of mollifications and `mode_complete` give `window_evolution`.
[IntervalSlices](../../LiYau/IntervalSlices.lean) intersects the good sets for
countably many rational windows. [IntervalSmoothing](../../LiYau/IntervalSmoothing.lean)
and [IntervalWeakFlow](../../LiYau/IntervalWeakFlow.lean) construct a continuous
version by restarting from an earlier good time. The operator law ensures
independence of that choice. No sign hypothesis enters `weak_evolution`.

[IntervalWeakPositive](../../LiYau/IntervalWeakPositive.lean) derives strict
positivity, finite initial trace representation and the sharp Li–Yau
estimate from `form.PositiveWeak` on the full spatial interval.
[IntervalForever](../../LiYau/IntervalForever.lean) propagates the trace from
(0,1) to every longer strip by Fubini and the kernel semigroup law.
`weak_li_yau` and `weak_li_yau_forever` give a continuous version with
continuous time derivative and the estimate at each time, spatially a.e.
Neither a continuous representative nor an evolution law is assumed.

## Local Neumann interval

[IntervalCutoff](../../LiYau/IntervalCutoff.lean) localizes the flux by a Lipschitz
cutoff. [IntervalLocalPoisson](../../LiYau/IntervalLocalPoisson.lean) recovers the
test identity by integration by parts and characterizes it on relative open
sets and balls, including balls meeting either reflecting endpoint.

[IntervalSliceEquation](../../LiYau/IntervalSliceEquation.lean) derives the equation
at every time from the integrated equation for smooth local form lifts.
[IntervalClass](../../LiYau/IntervalClass.lean) constructs `localClass`, proves
`accepts_regular`, `spatial_iff` and `accepts_poisson`, and verifies the
weighted Riemann sum limit and logarithmic chain rule. The interval form
also satisfies `elliptic_continuity` by absolute continuity of representatives.
Theorem `local_approx_ae` starts with the weak equation alone on a neighborhood
of the cylinder. The stronger locally uniform convergence in `local_approx`
requires a continuous representative.

## Local estimates and regularity on the interval

[IntervalPE](../../LiYau/IntervalPE.lean) proves the Poisson estimate with
constant 8, including the version with locally lifted unknown and
essentially bounded measurable datum. [IntervalMixed](../../LiYau/IntervalMixed.lean)
derives the mixed derivative of a regular solution by expressing the
localized flux through bounded linear functionals. The maximum argument
in [IntervalBernstein](../../LiYau/IntervalBernstein.lean) and the straight-line
comparison in [IntervalHarnack](../../LiYau/IntervalHarnack.lean) give
`regular_phi` with constant exp(2162) at every scale.

[IntervalLocalEstimate](../../LiYau/IntervalLocalEstimate.lean) proves
`integrated_phi`, `continuous_version`, `positive_version`, `regular_HG`,
`regular_local_li_yau` and `local_weak_li_yau`. For regular solutions the
log energy estimate holds spatially a.e. for each specified time. For
integrated positive solutions it holds a.e. in space-time with a measurable
log density. Both use C = 5760 and δ = 2. The generic
`EnergyStructure.transfer_local` retains the constants from the regular
estimate. Existing `LinkKernel` theorem statements are preserved.

[IntervalGevrey](../../LiYau/IntervalGevrey.lean) proves `gevrey_version` for
a.e. nonnegative weak solutions on arbitrary open products, with one
version for all time derivative orders. The proof uses local uniform
convergence of derivatives of the time mollifications and a nested
cylinder estimate. The bound is of Gevrey order two in time.

## Pointwise interval estimates and smooth form paths

[IntervalClassical](../../LiYau/IntervalClassical.lean) proves `weak_classical_all`
by passing to locally uniform limits of fluxes and their spatial derivatives.
This preserves the zero normal derivative at included reflecting endpoints.
[IntervalEveryTime](../../LiYau/IntervalEveryTime.lean) proves
`local_weak_every_time` on the inner open cylinder of radius R/4, with
C = 5760 and δ = 2. The classical estimate holds everywhere there and the
form-density estimate holds spatially a.e. for each interior time.

[IntervalCutPath](../../LiYau/IntervalCutPath.lean) and
[IntervalWeakRegular](../../LiYau/IntervalWeakRegular.lean) prove smoothness
in the form norm after arbitrary admissible Lipschitz cutoffs.
`weak_regular` needs continuity of the weak representative and allows
either sign. [IntervalRepresentative](../../LiYau/IntervalRepresentative.lean)
obtains `regular_version` directly for nonnegative weak data.
[IntervalPointwise](../../LiYau/IntervalPointwise.lean) proves `weak_pointwise`
and `weak_pointwise_forever`, the sharp estimate with coefficient 1/2 at
every point of a single regular representative on each strip.

## Interval kernel interfaces

[IntervalPoincare](../../LiYau/IntervalPoincare.lean) constructs `poincareKernel`
and `weightedKernel`. [IntervalClosure](../../LiYau/IntervalClosure.lean) controls
the full graph norm on smaller patches. [IntervalClosed](../../LiYau/IntervalClosed.lean)
uses Fatou and compact exhaustion to prove `local_closed` on arbitrary open
sets. [IntervalTKernel](../../LiYau/IntervalTKernel.lean) proves the joint kernel
gradient and energy continuity requirements and constructs `tKernel`.
[IntervalTheoremB](../../LiYau/IntervalTheoremB.lean) derives Theorem B(b) for
all interval form elements via their continuous versions.

[IntervalCompatibility](../../LiYau/IntervalCompatibility.lean) proves
`no_link_accepts_regular`. No `LinkKernel X` can accept every arbitrary
off-domain extension required by `form.AcceptsRegular`. The proof uses
a non-Borel slice on the empty product. The unchanged local class accepts
all regular data. [IntervalBorel](../../LiYau/IntervalBorel.lean) constructs a
second class that accepts zero extensions and proves measurability,
restriction, local energy finiteness, PHI, PE and local Li–Yau for it.

## Interval variance interpolation

[IntervalVariance](../../LiYau/IntervalVariance.lean) proves `heat_form`,
`heat_energy`, `cross_sq`, `cross_mul`, `heat_l2_zero` and `heat_l2_cont`.
[IntervalPairTime](../../LiYau/IntervalPairTime.lean) proves `heat_pair_time`
by differentiating the pairing of the forward heat flow with the square
of the backward flow. Both inputs may be integrable. The specialization
`set_pair_time` takes the first input to be an indicator. `poisson_pair`
converts the two generator terms to the required energy integrals for
Neumann Poisson pairs.

[IntervalHeatPoisson](../../LiYau/IntervalHeatPoisson.lean) constructs continuous
form-valued kernel rows. Integrating them against any L¹ datum proves
`heat_poisson` at each positive time. [IntervalVKernel](../../LiYau/IntervalVKernel.lean)
proves `heat_pair_deriv`, completes `vKernel` and derives the all-time
weak Bakry–Émery estimate `weak_bakry_emery` for bounded Borel functions.
[IntervalHeatContent](../../LiYau/IntervalHeatContent.lean) proves `inner_tendsto`,
the initial heat-content limit for every measurable subset of the interval.

## Davies–Gaffney and Gaussian gradients on the interval

[IntervalDaviesEnergy](../../LiYau/IntervalDaviesEnergy.lean) tests the generator
equation against the heat flow times an exponential weight. Completing
the square proves `weighted_antitone`. [IntervalDavies](../../LiYau/IntervalDavies.lean)
controls the initial excess using the L² error of the heat flow and optimizes
the weight to prove `davies_l2` with exponent −D²/(2t).
[IntervalRevKernel](../../LiYau/IntervalRevKernel.lean) proves `dg_L2` and
the double-integral estimate `davies_gaffney` with exponent −D²/(4t).
It constructs `shortTimeKernel`, `revKernel` and `cKernel`.
[IntervalScore](../../LiYau/IntervalScore.lean) constructs `scoreKernel` and
proves `theoremB_common`, with one constant for both parts of Theorem B
and a pointwise Gaussian bound for the classical derivative.

[IntervalPIKernel](../../LiYau/IntervalPIKernel.lean) constructs `piKernel`,
discharging all `PIKernel` fields for the interval. The dyadic kernels
in [IntervalSurvival](../../LiYau/IntervalSurvival.lean) exclude transitions
between distinct components even across a single missing point.
[IntervalKilled](../../LiYau/IntervalKilled.lean) proves convergence and
`killed_half`. [IntervalDuhamel](../../LiYau/IntervalDuhamel.lean) defines
`generatorBound` using `Poisson`, localizes it to individual components
and proves `killed_duhamel` pointwise. [IntervalJump](../../LiYau/IntervalJump.lean)
bounds the time derivative of the squared L² norm of $P_t f-2f$ by
twice the initial energy. The resulting `global_jump` and the gradient
restriction in `local_increments` give `killed_energy` for every relative
open set, with the original factor $2t$ and local form hypothesis.

[IntervalCutKernel](../../LiYau/IntervalCutKernel.lean) constructs `cutKernel`
for Lemma `lem:rev-cut`. [IntervalAverage](../../LiYau/IntervalAverage.lean)
integrates the weak Poisson equation in the form norm and identifies the
generator of the time average as $(P_{2s}f-P_sf)/s$ for integrable data.
[IntervalAverageGradient](../../LiYau/IntervalAverageGradient.lean) converts each
gradient bound to a Lipschitz bound before averaging, allowing the null
sets to vary with time. [IntervalGeneratorChain](../../LiYau/IntervalGeneratorChain.lean)
proves both composition bounds for arbitrary representatives by testing
against the derivative of the outer function times a form test. The cutoff
uses a rescaled smooth transition with bounded first and second derivatives.

[IntervalPEKernel](../../LiYau/IntervalPEKernel.lean) constructs `peKernel`.
[IntervalGenerator](../../LiYau/IntervalGenerator.lean) proves locality by
applying gradient locality twice and proves the product rule even for a
local spatial Poisson solution on a neighbourhood of the cutoff support.
[IntervalGeneratorHeat](../../LiYau/IntervalGeneratorHeat.lean) proves generator
commutation with heat flow and the fundamental theorem down to time zero.
The integral is finite almost everywhere by positivity, mass conservation
and Fubini. Under an integrable gradient envelope, `integrated_lip`
gives the spatial Lipschitz bound and `semigroup_int` follows.

[IntervalApprox](../../LiYau/IntervalApprox.lean) proves subsequential
almost-everywhere convergence of the heat energy density for generator
data. [IntervalJetGenerator](../../LiYau/IntervalJetGenerator.lean) gives the
Neumann equation for all time derivatives of kernel and heat sections.
[IntervalSection](../../LiYau/IntervalSection.lean) constructs their smooth
form lifts and proves regularity on arbitrary positive-time sets.
[IntervalLink](../../LiYau/IntervalLink.lean) constructs `linkKernel` for
`borelClass` and `cyKernel` using stationary harmonic solutions.
[IntervalGeometry](../../LiYau/IntervalGeometry.lean) proves doubling with
constant 2, `poincare_all` and `cheng_yau_all` with scale-independent
constants. It also proves `no_iiKernel`. On the empty open set,
`IIKernel.Poisson_const` and `Poisson_ae` would accept an arbitrary
non-Borel function, contradicting `LinkKernel.Poisson_meas`.

[IntervalConvolution](../../LiYau/IntervalConvolution.lean) and
[IntervalGrid](../../LiYau/IntervalGrid.lean) prove the convolution rules for
finite survival grids. [IntervalRefinement](../../LiYau/IntervalRefinement.lean)
rounds each cut of a fixed subdivision to the mesh of a uniform grid.
[IntervalKilledSemigroup](../../LiYau/IntervalKilledSemigroup.lean) proves
`killed_semigroup` for arbitrary positive times by comparing subdivisions
and inserting a midpoint. The extended integral version `killed_ck` agrees
with the formula in `IIKernel.pU_ck` and holds for all endpoints.

[IntervalGreen](../../LiYau/IntervalGreen.lean) proves joint measurability in
time and space of the killed kernel. The time integral `greenKernel`
is symmetric, measurable and nonnegative. On balls with uniform survival
mass at most $\theta<1$ at time $T>0$, `green_integrable` and `green_mass`
give integrability and the Tonelli identity. The geometric bound
$T/(1-\theta)$ uses `IIKernel.green_mass_of_ck`, which isolates the
part of the existing proof that needs only a `PIKernel` and composition.

[IntervalGeneratorCore](../../LiYau/IntervalGeneratorCore.lean) builds compactly
supported Neumann tests by uniform cosine approximation and smooth
composition. [IntervalKilledDerivative](../../LiYau/IntervalKilledDerivative.lean)
proves that the killed action has the original generator on these tests.
[IntervalGreenTest](../../LiYau/IntervalGreenTest.lean) proves $G^U Lf=-f$ on
a ball with uniform decay for Neumann tests supported there with continuous
generator. Symmetry gives `potential_tested`. Localized cosine tests in
[IntervalGreenPatch](../../LiYau/IntervalGreenPatch.lean) recover the form
representative and Neumann flux. [IntervalGreenOperator](../../LiYau/IntervalGreenOperator.lean)
proves `green_op`, the full Borel Poisson assertion in Step 1 of
Proposition `local-poisson`.

[IntervalBorelRules](../../LiYau/IntervalBorelRules.lean) proves local Poisson
linearity, invariance under changes almost everywhere, continuous
representatives and the global generator equation. [IntervalNearDiagonal](../../LiYau/IntervalNearDiagonal.lean)
gives the all-scale lower bound with constant $e^{-4}/(2\sqrt\pi)$.
[IntervalII](../../LiYau/IntervalII.lean) constructs `iiKernel` and `iicKernel`
with `PoissonScope.borel`. This option requires local form membership on
open sets and a measurable replacement in the extension law. The default
remains unrestricted. Theorem C and the time change proofs handle both
conventions. `ly_of_geometry` applies the compact reverse implication
of `thm:elliptic-LY` to the interval. The geometric inputs here use the
independently proved kernel estimate via weak Bakry–Émery.

[IntervalSine](../../LiYau/IntervalSine.lean) and [IntervalIntertwine](../../LiYau/IntervalIntertwine.lean)
identify the derivative of the Neumann flow with the sine kernel acting
on the initial weak derivative. [IntervalDecay](../../LiYau/IntervalDecay.lean)
and [IntervalBakry](../../LiYau/IntervalBakry.lean) prove the square-root and
quadratic Bakry–Émery estimates with constant 1 at every positive time
for every form element, including arbitrary versions. [IntervalSpectrum](../../LiYau/IntervalSpectrum.lean)
proves that the positive generator eigenvalues are exactly $(n\pi)^2$ for
positive integers $n$. [IntervalOptimal](../../LiYau/IntervalOptimal.lean)
proves that 1 is the smallest uniform contraction constant and $\pi^2$
is the greatest exponential rate with a time-independent prefactor.
`compact_decay` gives the extended integral formulation of
`eq:compact-decay`. These are direct proofs on the interval. The
abstract `CDKernel` interface requires measurable versions of all
domain elements.

[IntervalEndpoint](../../LiYau/IntervalEndpoint.lean) proves
`survival_trace_obstruction`. On $B(1,1)=(0,1]$ the grid construction
`killed` preserves 1 almost everywhere and has no continuous version
of that action with zero trace at 0. [IntervalExhaustion](../../LiYau/IntervalExhaustion.lean)
defines `partKernel` by exhaustion from inside and proves independence
of the cover. [IntervalPart](../../LiYau/IntervalPart.lean) proves joint
measurability, comparison, symmetry and Chapman–Kolmogorov.
[IntervalFourier](../../LiYau/IntervalFourier.lean) and [IntervalDifference](../../LiYau/IntervalDifference.lean)
give a short-time criterion for the Neumann form domain.
[IntervalSubHeat](../../LiYau/IntervalSubHeat.lean) bounds the row energy by
$p_t(x,x)/t$ for any symmetric nonnegative semigroup dominated by the
Neumann kernel. [IntervalPartTrace](../../LiYau/IntervalPartTrace.lean)
proves zero trace of the continuous representative of each exhausted
row at every excluded point, including null boundary sets.

[IntervalSubOperator](../../LiYau/IntervalSubOperator.lean) constructs the
symmetric L² contractions. [IntervalTraceDomain](../../LiYau/IntervalTraceDomain.lean)
proves zero trace from bounded short-time energy differences.
[IntervalInteriorMass](../../LiYau/IntervalInteriorMass.lean) gives uniform
$o(t)$ mass loss on compact subsets, and [IntervalTraceApprox](../../LiYau/IntervalTraceApprox.lean)
uses normal contractions to pass from compact support to zero trace.
For every open $U$, [IntervalPartForm](../../LiYau/IntervalPartForm.lean)
proves `part_form_iff`. The finite limit of
$\langle u-Q_tu,u\rangle/t$ exists exactly on the Neumann form elements
whose continuous versions vanish everywhere off $U$, and equals their
Dirichlet energy. `part_bilinear` recovers the polarized form.
[IntervalPartStrong](../../LiYau/IntervalPartStrong.lean) proves strong
continuity at zero on L²(U) by zero extension. [IntervalPartRegularization](../../LiYau/IntervalPartRegularization.lean)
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

[IntervalPartDecay](../../LiYau/IntervalPartDecay.lean) gives L² decay with
factor `exp (-t)` on **every proper relative open set**. This uniform
estimate uses one exterior point and does not claim optimality.
[IntervalPartResolvent](../../LiYau/IntervalPartResolvent.lean) integrates
the orbit in L² and proves the strong generator identity, symmetry and
the variational inverse on all supported L² data. For evaluation at a
fixed point, `part_row_estimate` bounds the action by
`t^(-1/2) exp(-t/2) ‖a‖₂`. The bound is integrable on positive times.

[IntervalPartGreenValue](../../LiYau/IntervalPartGreenValue.lean) proves that
the kernel integral itself gives the continuous zero-trace version of
this inverse, bounded everywhere by the L² norm of the datum.
[IntervalGreenContinuous](../../LiYau/IntervalGreenContinuous.lean) proves
pointwise time integrability even on the diagonal, `0 ≤ partGreen ≤ 1`,
joint continuity and a square-root modulus in each spatial variable.
For integrable data `partGreen_L1` gives a continuous potential with
zero exterior values, supremum bound and Hölder constant at most the
L¹ norm. The variational identity above is proved for L² data.

## Resuming on another computer

For a first checkout with GitHub access and Elan installed, run

```sh
git clone https://github.com/fbaudoin/li-yau-lean.git
cd li-yau-lean
lake exe cache get
lake build LiYau LiYau.Axioms
```

Open the cloned folder in Codex and read [AGENTS.md](../../AGENTS.md).
The original university checkout has no GitHub remote. Use a fresh clone for
synchronized work there as well, preserving the original checkout and its local history.
Before switching computers, commit and push the intended changes. On the other
computer, check for local edits before running `git pull --ff-only` on a clean tracking branch.

## Verified status

On the cloud Linux checkout, `lake build LiYau LiYau.Axioms` succeeded with Lean
`v4.37.0-rc2`. All 1245 entries in [the audit](../../LiYau/Axioms.lean) reported only
`propext`, `Classical.choice` and `Quot.sound`. The audit checks logical dependencies.
Analytic hypotheses passed as arguments or structure fields remain assumptions.

The abstract results of Sections 2–6 include Theorems A–D, the bounded time
change result, the sharp compact-space proposition and the positive weak-solution proposition.
See the [theorem table](../../README.md#main-theorems-lean-against-the-paper) for the
precise variants. The one-point model in [Model.lean](../../LiYau/Model.lean) checks
compatibility of the interfaces. It does not instantiate the nontrivial-space results.

## Open work

- Theorem E, the examples in Sections 7–8, Appendix A and the derivation of the
  analytic interfaces from Dirichlet form theory remain outside the verified scope.

- The original `IIKernel` cannot be instantiated on the interval. Its
  `Poisson_ae` field conflicts with global Borel measurability on the empty
  open set. The Borel option resolves this for the interval.
  The grid kernel fails zero trace on a punctured interval. The exhausted kernel passes that check.

## DirichletForms integration

The [Yukaeru adapter](../../experiments/yukaeru/README.md) builds upstream
commit `1af15f2` against LiYau's Mathlib pin. The adapter proves a
linear isometry of energy spaces, transfers regularity and obtains
positive variational resolvents and normal contractions in our notation.
The normal-contraction result requires local compactness, second countability,
Borel measurability and a regular measure. Strong locality remains available
through `IsDirichlet`. The library does not establish `FormData.Compatible`.

Lake now pins DirichletForms directly without changing Mathlib. In
`FormRecovery`, the proximal gap controls the squared graph norm of the
approximation error for shifts at least one. This proves convergence in F,
strong convergence on all of L² by density, bilinear recovery of the form,
and divergence of the diagonal off the form domain.

Michael Douglas's [StronglyContinuousSemigroup](https://github.com/mrdouglasny/hille-yosida/blob/680e9499ee866763e737c8d888c1248684ced667/HilleYosida/StronglyContinuousSemigroup.lean)
compiled standalone against our Mathlib with warnings. It derives resolvent
bounds from a given semigroup. Generation from the form requires the other
direction, so this file has not been added as a dependency.

## Possible next proof

For the general theory, use the transported sub-Markov resolvents and
prove the correspondence with the heat evolution under the project's
generator assumptions. Keep the operator construction separate from
the existence of an integral kernel.

### Optional interval follow-up

Prove the Green row identity for a point source. For each x in a proper
open U, show that the row at x belongs to the zero-trace form domain
and pairs in energy with every zero-trace test to give its continuous
value at x. Start with `greenTail_eq` and the uniform energy estimate
in `greenTail_estimate`, then pass to the limit using `greenTail_limit`.
This would also give an inverse theorem for finite signed measures.

## Operator associated with the form

`FormData.HasOperator f g` means that f = j u and E(u,v) = ⟨g,j v⟩
for all v. In `FormOperator` this graph is densely defined, single-valued,
closed and self-adjoint. Membership is equivalent both to the unit resolvent
identity and to strong convergence of the Yosida approximants to g. The
operator sign is nonnegative. The generator for the heat equation is its negative.

## Heat flow construction

`BoundedFlow.flow_compare` (Lean name `LiYau.flow_compare`) uses the
derivative of exp(sA) exp((t-s)B) on a vector for commuting dissipative
bounded operators. In `FormFlow`, apply this estimate on the dense
operator domain and use contraction to pass to all L² data. The resulting
`IsDirichlet.heatMap` is a linear contraction semigroup for nonnegative
times. Negative times are assigned the identity for convenience.
The build `lake build LiYau LiYau.Axioms` passed (1,282 audit entries).

## Strong heat equation

`FormHeatEquation` proves strong continuity, symmetry, preservation of the
operator domain, the integrated evolution identity, and `generator_iff`.
The right derivative at zero exists with value -g exactly when
`D.HasOperator f g`. The full build and audit passed for 1,290 declarations.

## Positive-time smoothing

In `FormSmoothing`, `heat_equation` gives P(t)f in the operator domain,
derivative -A P(t)f and t ‖A P(t)f‖ ≤ ‖f‖ for **all** real L² data and t > 0.
The estimate follows by differentiating a weighted sum of the squared norm
and the energy on the operator domain, then using closedness and density.
Full build and audit passed for 1,295 declarations.

## Weak solution from the form

`heat_smooth` and `heatLift_smooth` establish smoothness in real L² and
in F on positive times. `continuous_L2_version` constructs a jointly
measurable version of any continuous real L² path by geometric approximation
using a countable dense set of times. The a.e. equality holds for each
time, with a possibly time-dependent exceptional set. `heat_weak` combines
these to give a weak solution with the prescribed strong L² initial trace.
No kernel, doubling, regularity of the measure, or external weak solution
interface is needed. This is existence for L² data. It does not characterize
arbitrary local weak solutions. The full audit passed (1,303 entries).

## Sub-Markov semigroup

`FormMarkov` passes interval preservation through the exponential series
and the strong operator limit. Symmetry and testing against the truncation
of the negative part give positivity on arbitrary nonnegative L² data.
`heat_weak_nonneg` chooses an everywhere nonnegative representative.
No assertion of strict positivity is made. Full audit passed (1,307 entries).

## Short-time identification

For the semigroup constructed from D, `FormLoss.lean` proves that
(‖f‖² − ⟨P(t)f,f⟩)/t tends to E(u,u) for f = j u and tends to
+∞ otherwise. Eventual boundedness at zero therefore characterizes F.
`heat_form_limit` proves the bilinear version by polarization. All 1,314
audit entries passed. Next use the kernel representation assumed in
the manuscript to derive Lemma `lem:kernel-L2`.

## Lemma `lem:kernel-L2`

`IsDirichlet.Kernel` specifies positivity, symmetry, fixed-time spatial
continuity, Chapman–Kolmogorov, and representation of the form heat
semigroup. All four conclusions now follow for this kernel.

* (a) `formRow_continuous` proves continuity into F, also for higher derivatives.
* (b) `formRow_smooth`, `formRow_iteratedDeriv` and `rowD_operator` identify
  every derivative recursively with the negative form operator.
* (c) `point_joint`, `point_deriv`, `point_symm`, `point_version` give the
  pointwise derivatives, joint continuity, symmetry and version identity.
* (d) `continuous_version` yields a continuous version for every L² datum.

Only the spatial measurability of open sets is needed in addition to
the form and kernel assumptions. The main build and audit passed
(1,344 declarations). Next derive mass bounds and construct HeatKernelSpace.

## Kernel mass and abstract interface

`FormKernelMass` proves that every row has integral at most one by
testing the sub-Markov operator against indicators and using full support
and σ-finiteness. `Kernel.toHeatKernelSpace` supplies the existing abstract
interface given an energy structure with the same measure and finite balls.
The kernel is zero at nonpositive times to meet the all-time symmetry
convention. This constructor does not identify the abstract Γ with the form.
The full audit passed (1,350 entries). Next prove uniqueness of global
finite-energy weak evolutions and separate it from the local theory.

## Global finite-energy weak solutions

`FormOrbit` first proves uniqueness for strong solutions by norm dissipation,
then uses time mollification, form-core density and subsequence convergence
to obtain a continuous semigroup version of the integrated equation.
`FormGlobal` glues these versions on any open time interval. The only extra
condition on the local weak solution is `GlobalEnergy`, a global F-valued
L² lift on every compact time interval. On compact spaces this follows from
the definition itself. The subsequence lemma is shared with the interval proof.
The main build and audit passed for 1,362 declarations.

## Positive compact representation

`FormPointOrbit` constructs a continuous version and proves the pointwise
evolution law and convergence of heat-kernel pairings at time zero for
global finite-energy orbits. `FormCompactTrace` uses compactness to test
the extracted trace measure against each kernel row. On nonempty compact
spaces, `compact_positive_strip` and `compact_positive_forever` produce
one finite, regular, nonzero measure representing the weak solution for
a.e. time and a.e. spatial point, with an everywhere positive continuous
version at positive times. No Li–Yau estimate or Harnack assumption enters.
The full build and audit passed (1,373 entries).

## Converse for compact measures

`FormMeasureHeat` pairs the Bochner integral of earlier L² rows against
a later row. Every finite positive measure has a continuous heat potential
solving the local weak equation. `compact_positive_iff` and
`compact_positive_forever_iff` characterize positive weak solutions by
measurability and a.e. agreement with a finite regular nonzero measure's
potential. These are existence statements for the measure. They do not
assert uniqueness of the representing measure. Audit passed (1,380 entries).

## Direct Li–Yau transfer

`HeatKernelSpace.global_form_LY` and `compact_form_LY` use the actual
form kernel representation and the kernel Li–Yau inequality with δ > 0.
The proof integrates kernel Harnack against positive slices, passes to the
limit in the two kernel pairings, and applies the Harnack characterization.
`FormOrbitRegular` gives joint continuity of every time derivative.
The conclusion uses the original constants and the canonical continuous
version. Spatial assumptions include geodesicity, second countability,
Borel measurability and s-finiteness. No initial measure, PHI or separate
regular-solution comparison input enters. The full audit passed (1,387 entries).

The [EID library](https://github.com/HubHubHubHubHub/energy-image-density-lean/tree/6dec50153fe32d3691611dbe8b9e2825e51225c5)
targets Lean 4.32.1. Its carré-du-champ structures take the density,
nonnegativity and product identity as inputs. They do not construct the
density from energy dominance, which is what is needed here.

## Local form algebra

The bounded algebra and compact cutoff constructions in `FormAlgebra`
use normal contractions, the common continuous core and completeness.
`FormLocalDomain` defines membership by open-neighborhood representatives.
`FormGlue` builds one form representative for any bounded local function
on a compact subset and proves global membership for continuous compactly
supported local functions. This discharges the compact lifting clause of
`Compatible` once the local domain is identified. The energy-density
identity still needs proof. These results assume local compactness,
second countability, Borel measurability and regularity of the measure.
Full build and audit passed (1,402 entries).

## Energy measures from the form

For bounded form elements, `FormEnergyPositive.energy_functional_nonneg`
(in namespace `LiYau.FormData.IsDirichlet`) follows from the semigroup
square inequality and short-time recovery. `FormCore` supplies continuous
core tests and products. `FormEnergyMeasure.exists_energy_measure` uses
positive extension and Riesz representation. `FormEnergyMass.coreMeasure_mass`
uses strong locality to identify the total mass for continuous core
elements. `FormEnergyUnique.core_ext` proves uniqueness among regular
measures by cutoff-localized uniform approximation, even for infinite
measures. The hypotheses are those of the local algebra above. No kernel
or absolute continuity is needed here. Next use assumption (a) on the core
and extend densities to the complete domain.
Verification passed with `lake build LiYau LiYau.Axioms` (1,413 checks).

## Global carré du champ

`FormGammaCore` takes absolute continuity only for the core measures
(`IsDirichlet.EnergyDominant`, the core part of ass:analytic(a)) and
sigma-finiteness. `FormGammaQuadratic` and `FormGammaTriangle` prove the
pointwise quadratic law and square-root bounds. `FormGammaExtension`
extends the square root to a 1-Lipschitz map from F into L².
`FormGammaGlobal.formGamma_mass` gives the energy identity on the whole
domain, with homogeneity, the quadratic law and the square-root triangle
inequality. Identifying this extension with the bounded-element test
identity, proving locality, then constructing local densities remain.
Full build and audit passed (1,426 checks, standard axioms only).

## Identification and locality

`FormGraphLimit` proves weak energy convergence from bounded energy and
L² convergence, and graph convergence with matching upper energy bounds.
`FormBoundedCore` and `FormWeakProduct` handle uniformly bounded
approximation, squares and mixed products. `FormGammaTest.formGamma_test`
identifies the extended density against the core for every bounded
element. `FormGammaConstant` uses compact cutoffs and strong locality,
and `FormGammaLocality.formGamma_local` removes boundedness by clipping.
Global elements agreeing up to a constant a.e. on an open set have the
same density there a.e. Full build and audit passed (1,436 checks).
Next glue a local version and derive the compatibility identity.

## Canonical local energy density

`FormLocalGamma` glues over a countable subcover and chooses a nonnegative
Borel density on the maximal region admitting local representatives up
to constants, zero outside. `FormLocalIdentity` proves locality on
open sets, exact invariance under additive constants and a.e. changes,
and the global energy identity. `FormLocalLinear` derives the scalar and
triangle rules. Together with `FormGlue` this supplies both compatibility
proofs for the canonical domain and density. A constructor of the full
EnergyStructure still needs the nonlinear rules and metric results.
Full build and audit passed (1,446 checks).

## Normal contraction and absolute values

`FormHeatContraction` proves pointwise contraction of heat increments
using the sub-Markov estimate on a dense set of scalar parameters.
`FormTestContraction` takes the short-time limit, and `FormCoreOrder`
detects order on the core. `FormGammaContraction` proves the density
inequality for bounded form representatives. Exact clipping and graph
convergence in `FormGammaAbsolute` give the absolute-value rule at
every level for local functions, with no boundedness hypothesis.
Full build and audit passed (1,454 checks). Next handle C¹ composition
and bounded products.

## Nonlinear calculus and energy interface

`FormGammaChain.localGamma_chain` proves the C¹ chain rule on continuous
local functions by local Lipschitz extensions. `FormContinuousProduct`
obtains the sharp product bound via centered squares. `FormProductLimit`,
`FormProductZero` and `FormProductCauchy` prove graph convergence for
uniformly bounded core approximations with a.e. convergence. This gives
the sharp bound for arbitrary bounded form elements in `FormGammaProduct`
and for bounded local functions in `FormEnergyStructure`.

`IsDirichlet.toEnergyStructure` and `toEnergyStructure_compatible`
now derive all the analytic fields, with the two geometric conclusions
of lem:Lipschitz-calculus (a) and (c) explicit inputs, plus full support,
local compactness, second countability, sigma-finiteness, regularity,
completeness of the form domain and energy dominance on the core.
Next derive those geometric inputs from eq:intrinsic-distance.
Verification passed with `lake build LiYau LiYau.Axioms` (1,471 checks).

## Intrinsic metric and canonical EnergyStructure

`FormConvexLimit` proves stability of closed convex constraints under
bounded-energy L² convergence by Hilbert projection and the resolvent.
`FormUnitLimit`, `FormUnitCutoff` and `FormUnitApprox` yield compact
uniform closure of admissible functions. `FormLevelZero` and `FormLattice`
prove stability under finite extrema. `FormIntrinsicMetric.Intrinsic`
states eq:intrinsic-distance as an IsLUB for the canonical density.
`FormRademacher.intrinsic_rademacher` derives lem:Lipschitz-calculus (a)
by lattice approximation. `FormIntrinsicSlope` uses distance cones to
localize the unit estimate and `FormIntrinsicEnergy.intrinsic_slope`
derives (c). The existing multiplier theorem then applies via
`intrinsic_compatible`. The two geometric conclusions are no longer
inputs to `intrinsicEnergy`. No geodesic assumption is used here.

This uses the neighborhood convention for the local domain, which
suffices for the intrinsic formula on continuous functions by compact
gluing. Equivalence with compact-patch membership for arbitrary unbounded
functions has not been used. Full build and audit passed (1,492 checks).
Next use completeness and local compactness to obtain properness and
geodesics, and assemble the kernel space directly.

## Proper geodesic metric and direct Li–Yau transfer

`FormIntrinsicBalls` proves that open balls meet when the distance
between centers is less than the sum of their positive radii.
`BallProper` uses completeness and local compactness to prove properness.
`BallInterpolation` and `BallGeodesic` construct exact geodesics by compact
finite interpolation. Thus both geometric typeclasses follow in Lean.

`Kernel.intrinsicHeat` now builds the entire HeatKernelSpace from
the complete form, energy dominance, complete intrinsic metric and
kernel assumptions. Finite ball mass and log-kernel local membership
are derived. `intrinsic_global_LY` and `intrinsic_compact_LY` transfer
the differential estimate (with δ > 0) directly between the kernel
and a positive version of a weak solution with unchanged constants.
The noncompact result requires global finite energy on interior time
intervals. No auxiliary energy or kernel interface needs to be supplied.
Full build and audit passed (1,510 checks). Next construct the bilinear
density and the GradientKernel interface.

## Bilinear calculus and GradientKernel

`FormBilinear` polarizes the canonical local energy density on the
common local region, with zero elsewhere and Cauchy–Schwarz for every
pair of functions. `FormBilinearRules` proves bilinearity, symmetry
and recovery of the original form. `FormBilinearChain` uses a countable
family of affine remainders to obtain the exact C¹ rule.
`FormBilinearProduct` gives Leibniz by polarizing squares for continuous
local functions. `FormKernelPair` proves mass monotonicity and the pairing
derivative for all L² data. `Kernel.intrinsicGradient` assembles all
GradientKernel fields including integration by parts. Full build and
audit passed (1,528 checks). Next differentiate bridge pairings.

## BridgeKernel from the form

`FormBridgePair` uses the form-valued kernel derivative and the
Lipschitz multiplier to differentiate the bridge pairing. The multiplier
is symmetric in the L² pairing. `FormBridgeKernel` gives the weak
row derivative with arbitrary L² data and assembles
`Kernel.intrinsicBridge` under the same assumptions as the gradient
interface. Full build and audit passed (1,532 checks). Next derive
Davies–Gaffney by exponential weights, then use kernel row bounds in
the entropy interpolation.

## Davies–Gaffney from the form

FormDaviesWeight through FormGaussianKernel prove the exponential
weight inequality and heat decay, then use truncated distance to the
support to get the squared L² bound with exp(−R²/(2t)). The kernel
form intrinsic_dg allows measurable data, including infinite RHS.
Kernel.intrinsicGaussian and Kernel.intrinsicShort supply both averaged
bounds with exp(−R²/(4t)) and the heat content limit from strong continuity.
No LY assumption. Full lake build LiYau LiYau.Axioms passed with
1,544 checks, standard axioms only. Next prove entropy interpolation
for bounded positive-time rows and discharge boundedness under LY.

## Entropy interpolation from form calculus

FormEntropyTaylor, Lift, Estimate and Pair prove the paired first
variation of regularized entropy. The Taylor remainder is bounded
by squared L² increments of the two rows. Only the earlier fixed
row bounds are needed, propagated forward by the mass bound.
FormEntropyKernel supplies the entire EntropyKernel under RowBound,
automatic on compact spaces or from LY with δ > 0. The sup-kernel
proof in LogTimeUpper now applies already to GradientKernel.
Full lake build LiYau LiYau.Axioms passed with 1,555 checks,
standard axioms only. Next use these results for noncompact traces.

## Noncompact initial measures, uniqueness and L² initial values

FormInitial, FormInitialData and FormOrbitConverse prove the equivalence
of the integrated equation with global energy and continuous L²
evolution for measurable versions. Essential boundedness of the L²
norm near zero is equivalent to evolution from unique L² data.
FormGlobalTrace and FormGlobalIff prove existence and equivalence on
finite strips and forever for positive solutions under kernel LY
(A, δ > 0, Λ ≥ 0), on a nonempty complete intrinsic space with
assumptions (a)–(c). No total mass bound is imposed. FormPotential
and FormPotentialWeak prove the reverse direction without LY, assuming
finite heat integrals and L² potentials at positive times.
VagueHeat, VagueBound and VagueTrace prove convergence against every
continuous compactly supported test, with domination by a single
integrable heat row. FormUniqueTrace proves uniqueness even from
almost-everywhere agreement, with the same LY assumptions.
The unrestricted noncompact forward direction still needs removal
of GlobalEnergy, which imposes a global form-norm bound in L² on
each compact time window. Next derive Poincaré and the weighted
gradient interfaces. Full lake build LiYau LiYau.Axioms passed with
1,578 checks (1,577 standard, one axiom-free).

## Poincaré, weighted tests and closedness

FormTruncation proves the gradient bound for truncations on the entire
local domain. FormBoundedLift and FormTestFunction give compactly
supported tests without assuming continuity of the input.
FormPoincareKernel constructs PoincareKernel from the intrinsic form
kernel, and BKernel and WKernel with bounded positive-time rows
(automatic under LY with δ > 0). FormClosedLevel, FormDominated,
FormPatchEnergy, FormPatchLimit and FormPatchClosed prove local
closedness by localization and closed convex sublevels. The result
patch_closed even allows unbounded open sets. Full lake build LiYau
LiYau.Axioms passed with 1,594 checks, standard axioms only.
Next supply the joint gradient version and assemble TKernel.

## Theorem B from the intrinsic form

L2Version now works with general second-countable parameter spaces.
FormKernelSlope gives jointly measurable kernel slopes for every
column and uniform continuity in energy. FormTKernel supplies TKernel
and ScoreKernel. FormIntrinsicB proves Theorem B(a) and the bounded
Borel local-domain case of (b) under the form assumptions and kernel
LY. FormSlopeHeat and FormIntrinsicBF extend (b) directly to every
domain element by continuity of the square-root density in L², for
arbitrary a.e. representatives. All three use CBmain A δ (thetaA A).
Full lake build LiYau LiYau.Axioms passed with 1,607 checks,
standard axioms only. Next construct the variance interface.

## Variance interpolation and reverse interface

FormBoundedLeibniz proves the exact product identity even for bounded
discontinuous local functions. FormVariation factors out the common
quadratic error estimate from entropy and variance. FormVarianceFlow
derives the variance pairing derivative from the heat equations.
FormKernelL2 and FormVarianceKernel supply the integral versions and
strong continuity. FormVKernel builds VKernel and RevKernel from the
form kernel with bounded positive-time rows. Full lake build LiYau
LiYau.Axioms passed with 1,618 checks, standard axioms only. Next
prove the exponential volume growth criterion for conservativity.

## Conservativity on the complete intrinsic space

FormExterior and FormExteriorHeat estimate the energy outside a large
ball by testing the heat equation with a squared exterior cutoff and
applying Davies–Gaffney. FormFlux through FormMassWindow bound and
integrate the flux through a second cutoff. FormSturm proves the
exponential volume growth criterion for each positive time a.e.,
without LY or bounded rows. Kernel.intrinsicC adds this proof to
the reverse interface under its row bound. Full lake build LiYau
LiYau.Axioms passed with 1,627 checks, standard axioms only.
Next express Theorem A directly for the intrinsic form.

## Theorem A from the intrinsic form

FormIntrinsicA proves pointwise conservativity, volume growth with
exponent 2A/δ, volume entropy and both heat kernel bounds. PoincareScale
absorbs the polynomial scale factor into an exponential independent of
the integrability exponent. FormIntrinsicAP proves the normalized same-ball
inequality for every real exponent ≥ 1 and every local representative on
the closure. Integrability of the function follows from local lifts and
compactness. Infinite right sides are allowed. The explicit constants
for the different parts can be enlarged to a common maximum.
Full lake build LiYau LiYau.Axioms passed with 1,638 checks,
standard axioms only. Next construct the Borel form-domain interface
for the sharp compact result.

## Sharp compact decay from the original form

BorelNear, BorelEnergy and BorelKernel restrict the kernel calculus to
locally Borel representatives. FormEnergyDecay proves energy contraction
for general domain elements via approximation by operator-domain data.
FormCDKernel proves all domain and density fields. FormSharpSpectrum
identifies the compact orbit spectrum with the positive eigenvalues
of D.HasOperator and gives the sharp L² operator norm. FormSharpDecay
proves prop:compact-abstract including optimality over arbitrary
representatives for a nontrivial compact space under the intrinsic
form hypotheses and short-time kernel LY. Full lake build LiYau
LiYau.Axioms passed with 1,650 checks, standard axioms only.
Next develop the zero-boundary domain and part heat flow on open sets.

## The part form on every open subspace

PartRestriction, FormPartSpace and FormPartCore define restriction on L²
and the graph closure of the continuous core supported compactly in U.
FormPartMarkov proves stability under normal contractions. PartExtension,
FormPartUniform and FormPartDense give uniform and L² density on U.
FormPartDirichlet proves all IsDirichlet fields and constructs the
strongly continuous energy-contracting part heat semigroup, without LY,
intrinsic assumptions, kernel or boundedness of U. Full lake build
LiYau LiYau.Axioms passed with 1,667 checks, standard axioms only.
Next prove domination by the ambient flow and construct a part kernel.

## The killed kernel on general open sets

FormPartIdeal to FormPartDomination compare the two flows using the
squared L² norm of the positive excess. HilbertRows, HilbertEvaluation
and HilbertRowOrder turn almost-everywhere evaluation bounds into
strongly measurable Hilbert-space rows. FormKilledFlow to
FormKilledEvolution choose versions on a countable family of times,
then propagate them to every positive time. FormPartKernel and
FormPartCK prove pointwise nonnegativity, symmetry, domination,
vanishing outside the open set, joint measurability and the full
Chapman–Kolmogorov law. Kernel.killedRows_exists uses the ambient
form kernel and σ-finiteness, without LY. Full lake build LiYau
LiYau.Axioms passed with 1,689 checks, standard axioms only.
Next derive the Duhamel and local energy estimates of PIKernel.

## Duhamel estimate for the part semigroup

FormHeatCeiling controls time integrals of L² heat flow by a closed
convex constraint. FormPartDuhamel restricts the ambient generator to
the part form on compactly supported continuous representatives and
proves KilledRows.duhamel for the actual GeneratorBound predicate.
Full lake build LiYau LiYau.Axioms passed with 1,695 checks, standard
axioms only. Next prove the same-set jump bound in PIKernel.energy.

## Killed energy and the intrinsic Poincaré kernel

FormJumpPoint through FormJumpOperator derive the same-set estimate
with constant 2 by time doubling and comparison with ambient heat.
The short-time argument uses bounded measurable tests, including
the indicator of the open set, without a null-boundary assumption.
FormHeatApprox, FormJumpFatou, FormJumpBounded and FormJumpLocal
pass to arbitrary local representatives by heat approximation and
shifted truncation. Kernel.intrinsicPI in FormPIKernel now supplies
all PIKernel fields with the actual GeneratorBound predicate, under
the hypotheses of intrinsicC (including RowBound). The jump estimate
itself only needs compact closure and the ambient kernel.
Full lake build LiYau LiYau.Axioms passed with 1,712 checks, standard
axioms only. Next construct the cutoff calculus of CutKernel.

## Time integration and slope estimates

L2TimeIntegral and FormTimeIntegral identify the Bochner integral of
a continuous L² path with pointwise integration of jointly measurable
versions. Kernel.time_ftc uses the actual generator with L = −A.
FormTimeOperator and FormAverageSlope prove avg_dom (nonempty space)
and grad_avg. FormSlopeCone integrates a variable slope bound by
closed convexity in F × ℝ. FormSlopeResolvent proves semigroup_int
for every generator-domain function via positive windows and strong
form convergence at zero. No gradient estimate is assumed in these
calculations beyond the specific bound on the integrand in the statement.
Full lake build LiYau LiYau.Axioms passed with 1,728 checks, standard
axioms only. Next prove the generator chain rule for the cutoff.

## Intrinsic cutoffs

FormMeasurableLevel proves zero energy on level sets without continuity.
FormValueChain and FormValueBilinear use localization in the range to
derive the C¹ chain rule on arbitrary representatives. FormOperatorTests
to FormGeneratorChain prove the generator identity Aφ(f) = φ′(f)Af −
φ″(f)Γ(f) for the smooth cutoff class and the quantitative bound.
CutTransition extracts the shared scalar construction while retaining
its original names. FormCutKernel supplies Kernel.intrinsicCut on
nonempty spaces under the same form hypotheses as intrinsicPI.
Full lake build LiYau LiYau.Axioms passed with 1,745 checks, standard
axioms only. Next construct the generator product and locality rules
and identify a generator domain closed under the required products.

## The bounded generator algebra under weak Bakry–Émery

FormGeneratorLocal and FormGeneratorFlow prove locality, heat stability,
the integral identity and a.e. gradient approximation for the full L²
generator. FormOperatorProduct proves the actual product law when the
cross term lies in L², in particular for bounded inputs with one bounded
slope. FormWBE extends (iii)'s gradient bound to bounded L² data by
compact exhaustion. FormWBEResolvent removes the support restriction
on the resolvent estimate. FormLaplacianAlgebra consequently proves
closure of BoundedLaplacian (bounded functions in Dom(L) with essentially
bounded Laplacian) under products and heat. Kernel.intrinsicPE uses
this algebra, with bounded cutoffs from FormBoundedCut, under HasWBE
at a positive scale and RowBound. This does not claim that the full
L² generator domain is an algebra. Full lake build LiYau LiYau.Axioms
passed with 1,762 checks, standard axioms only. Next remove RowBound
from the reverse direction using doubling, weak smoothing and the
Davies–Gaffney tail bounds.

## Short-time row bounds and the same-ball Poincaré inequality

RowTail and RowVolume control the exponential cost of moving inverse
volumes through annuli. RowFar and RowNear give the two error terms
in a heat step. RowIterate eliminates the starting supremum by iterating
a factor of 1/2. FormRowLip, FormRowApprox and FormRowBound apply this
to bounded truncations of rows. Kernel.rowBound_wbe requires only
doubling and weak Bakry–Émery at one positive scale in addition to
the intrinsic form and kernel hypotheses. In particular no PHI,
Gaussian upper bound or Li–Yau estimate enters the argument.
Kernel.wbePE and Kernel.wbe_PI remove RowBound in this direction.
Kernel.wbe_poincare proves Proposition semigroup-PI for arbitrary
local representatives on the closure, with wbePIConstant depending
only on the two constants of (iii).
Full lake build LiYau LiYau.Axioms passed with 1,782 checks, standard
axioms only. Next pursue unrestricted noncompact positive solutions
via comparison with compactly supported truncations of backward heat.

## Local weak solutions and comparison without global energy

FormExcess and FormDini compare a smooth local solution to truncated
heat tests by one-sided differentiation. Lift.nonneg_smoothTime in
FormPositiveMoll now gives positivity before any spatial continuity
theorem. FormPatchSmooth and FormPatchWindows give a common full set
of times in the interior of a compact time window, independent of the
spatial test. FormPatchCompare passes to the limit by Fatou.
FormTight and FormPatchOrder use kernel LY (A, δ positive, Λ nonnegative)
to prove semigroup domination a.e. in space for every ordered pair of
these times. FormPropagate gives the extended nonnegative semigroup law.
FormSliceMoment proves finiteness at every point up to any later good
time and Kernel.propagate_eq_of_moment. No global energy, PHI or prior
pointwise solution is required. Equality is still open. Next prove the
reverse moment bound by large spatial cutoffs and the generator product
formula. Full lake build LiYau LiYau.Axioms passed with 1,801 checks,
standard axioms only.

## Exact evolution of unrestricted positive weak solutions

LargeCut and FormLargeCut give bounds independent of radius by averaging
on [1,2]. FormCutRow and FormCutDerivative give the localized derivative
using the generator product rule. FormFarVolume, FormFarUpper and
FormFarLower compare Gaussian decay on short intervals against future
ball tests. FormCutError, FormCutInner, FormCutWindow and FormCutMoment
bound the boundary contribution by a constant times exp(−r²) times
a later ball integral. FormReverseMoment removes the cutoff, giving
equality on short intervals. FormPatchEvolution chains through dense
times. Kernel.good_times in FormGoodTimes
gives the exact evolution on a common full set in any open interval
under the same intrinsic form and LY hypotheses. Full build
lake build LiYau LiYau.Axioms passed with 1,822 checks, standard axioms
only. Next construct the every-time version and its initial measure.

## Unique representation without global energy

GoodTimes.version in FormGoodVersion is defined by integration from
any earlier good slice. It agrees with the solution a.e., is positive
everywhere and obeys the exact heat equation in semigroup form between
all ordered times. FormGoodContinuous gives joint continuity.
Kernel.positive_trace in FormPositiveTrace recovers the unique nonzero
regular measure on the entire space for every positive weak solution
on an open interval of positive times accumulating at zero. The potential
is finite at every point throughout the strip. This forward theorem
assumes kernel LY with A, δ > 0 and Λ ≥ 0 in addition to the complete
intrinsic form hypotheses, with no global energy, PHI, or L² potential
hypothesis. Full lake build LiYau LiYau.Axioms passed with 1,829 checks,
standard axioms only. Next prove all-order time regularity and Li–Yau
transfer, then the unrestricted converse for finite heat potentials.

## All time derivatives and sharp transfer

FormDerivativeDom bounds the first derivative at a fixed time by any
later row, uniformly in both points. FormJetDom uses operator symmetry
and convolution to extend this to all orders, uniformly for t ≥ a > 0
with any positive time lag. FormJetWindow and FormPotentialJet justify
differentiation of arbitrary finite potentials under the integral.
Kernel.positive_strip and positive_forever in FormPositiveLY specialize
the unique initial measure theorem. Kernel.positive_weak_LY supplies
the full SolutionLY conclusion with the same constants and joint
continuity at every derivative order. Full lake build LiYau LiYau.Axioms
passed with 1,840 checks, standard axioms only. Next localize the
measure integral in the form norm for the converse.

### Positive weak solutions in both directions

FormIMS and FormRowMultiplier bound the localized form norm of each
time derivative by a later heat kernel. L2Dominated and FormLocalPotential
integrate these localized rows against the initial measure. FormSliceWeak
and FormPotentialEquation establish the weak equation by compact testing.
FormPositiveIff now characterizes positive weak solutions on finite and
infinite strips under kernel LY by regular nonzero measures with finite
potentials. FormPotentialRegular and FormTraceRegular give regularity of
all derivatives and one representative on the entire strip, with the
original LY constants. Full lake build LiYau LiYau.Axioms passed with
1,857 checks, standard axioms only. Next connect the form to Theorem C.

### Theorem C from the form and Gaussian bounds under (iii)

VarianceData now extends PoincareKernel. The original VKernel combines
it with TKernel. This removes any need to assume bounded heat rows for
(v) ⇒ (vi) ⇒ weak Bakry–Émery. Radial integration of local slope bounds
gives bounded rows from (iv) alone. FormIntrinsicC and FormGGBRows give
the direct implications (i) ⇒ (iii)–(vi) and (iv)–(vi) ⇒ (iii).

RowIterate sends the additive constant in the weight to zero and
exhibits a smoothing constant depending only on c, C. RowDecay through
RowCenter give the Gaussian upper bound at one endpoint by splitting
the kernel integral at half time. RowLower, RowDiagonal, RowChain and
RowGlobal give the lower estimate via overlap and geodesic chaining.
FormWBEGaussian specializes these results directly to condition (iii).
Full lake build LiYau LiYau.Axioms passed with 1,882 checks, only
standard axioms. Next derive time and spatial gradient bounds under
(iii) for a direct approach to the remaining reverse implication.

### Gaussian gradients and weak Poisson estimates from (iii)

FormGaussianTime and FormGradientGauss prove Gaussian bounds for the
time derivative and spatial gradient and give Kernel.wbe_to_ggb.
FormClassMatch through FormSolClass generalize the interval argument
for differentiating patches, testing the equation and taking weighted
sums. FormClassKernel supplies kernel sections and heat orbits.
FormPoissonCut localizes weak Poisson data to the global generator
domain. FormPoissonWarm bounds the contribution from exterior data
by O(t), and FormInteriorLimit passes to a subsequence in the form norm.
FormScaledCut and FormWBEPE finish Kernel.wbe_poisson_ae and
Kernel.wbe_poisson with constant 4 * interiorCost c C up to radius R.
FormClassPatch supplies a differentiable extension on compact time windows.
Full lake build LiYau LiYau.Axioms passed with 1,916 checks, only standard
axioms. Next derive local comparison and parabolic Harnack from (iii).

### Theorem C, (iii) ⇒ (i) at the original radius

FormClassCompare and FormClassMean use a positive part of an evolved
indicator to bound local mass by one later value. FormMeanLower and
FormMeanFar separate the positive level on the interior and exterior.
FormMeanPair, FormMeanEdge and FormMeanError control the derivative of
the localized heat pairing. FormMeanLimit, FormMeanStep and FormMeanLocal
give a single short Harnack step. HarnackRadial and FormWBEPHI give PHI
for regular solutions up to R. FormWBEReverse proves Kernel.wbe_to_LY
and Kernel.wbe_local_LY with A = 4 * reverseCost hc hC and δ = reverseDelta
hc hC for the kernel, and C = reverseCost hc hC for the cylinder. Neither
PHI nor an elliptic regularity hypothesis is assumed for this implication.
Full lake build LiYau LiYau.Axioms passed with 1,937 checks, standard
axioms only. Next prove continuity of local iterates of the Laplacian
for the weak PHI transfer. The route from (ii) to (i) remains open.

### Theorem D, weak Harnack and local weak Li–Yau from (iii)

PowerGain, PowerChain and PowerLimit remove polynomial growth of the
regularized local elliptic chain by integrating derivative bounds.
FormChainRow through FormChainLimit use the localized heat equation in
the square root of time and identify the continuous limit by L² convergence.
FormWBEElliptic proves EllipticContinuity, WeakPHI and continuous versions.
FormWeakLocalLY supplies conditions (b), (c) and the weak-solution
conclusion of thm:local-characterizations for integrated tests.
Full lake build LiYau LiYau.Axioms passed with 1,952 checks, standard
axioms only. Next connect the converse statements at all scales.

### Uniform conditions of Theorems C and D

FormUniformLY, FormUniformC, FormUniformD and FormUniformHub work for
any family S of radii, using only its positive elements. The constants
are chosen before R. Kernel.LY_infinite_iff identifies the universal
case with zero additive loss. Kernel.LY_iff_wbe, LY_iff_ggb, LY_iff_qbe,
LY_iff_quadratic, LY_iff_hub, LY_iff_HG and LY_iff_local give both
directions of (i) versus (iii)–(vi) and (a)–(c). FormClassWeak gives
the integrated equation on the neighborhood and transfers weak to
regular PHI. FormStationary, FormChengYau and FormUniformII give
Kernel.LY_uniform_elliptic, including (ii) for arbitrary representatives.
The weak Poisson equation uses local form and L² representatives on
relatively compact open patches. Full lake build LiYau LiYau.Axioms
passed with 1,972 checks, standard axioms only. Next target (ii) ⇒
(iii), starting with local smoothing from doubling and Poincaré.

### Weighted Nash estimates under (ii)

* Proved the covering, packing and integrated overlap bounds for local nets.
  Same-ball PI gives a local Nash estimate. Applied this to heat evolutions
  of normalized ball indicators with an exponential distance weight.
* Iterated at decreasing scales and passed to kernel rows by continuity
  and Fatou. The resulting nash_row and nash_diagonal use VD and PI alone.
  NashExponential integrates the distance weight by annuli.
* Full build passed with 1,996 audited declarations. The reverse implication
  from (ii) still requires the harmonic gradient argument.

### From doubling and PI to local Poisson corrections

* Exponential off-diagonal decay follows by pairing two weighted rows.
  A second derivative estimate, positivity, recentering and annular integration
  give the uniform derivative bound nash_pair for bounded L² data.
* green_inverse constructs the inverse of a coercive generator by a fixed
  point of its resolvent. green_gap uses a second ball to establish coercivity.
  Killed heat domination and the diagonal bound control the correction.
* For balls without room for an exterior ball, subtract the mean on the
  whole space. green_local combines the two arguments with one constant.
  Full build and audit passed for 2,011 declarations. Next, apply Cheng–Yau
  to differences of corrections and pass to the small-scale limit.

### The missing elliptic implication and the complete C–D equivalences

* FormBoundedLog, FormBoundedCY and FormCYStep derive a gradient estimate
  for bounded signed harmonic differences by shifting and clipping on the
  range. No continuity of the input representative is needed.
* FormCYIterate, FormCYExcess, FormCYAverage and FormCYLimit bound gradients
  by dyadic harmonic replacement. Lebesgue differentiation of the squared
  excess gives cy_generator. FormJetPair identifies the differentiated orbit.
* FormEllipticWBE proves (ii) ⇒ (iii) at the original radius, with the
  explicit ellipticCost. FormTheoremCD packages theoremC and theoremD directly
  from the complete intrinsic form and its kernel. This closes the missing
  direction in thm:elliptic-LY. The positive weak conclusions are proved
  separately in FormTraceRegular and FormWeakLocalLY.
* lake build LiYau LiYau.Axioms passed, 2,028 audited declarations, standard
  axioms only. Next target is the homogeneous and group applications in
  Section 7, keeping the geometric and analytic inputs explicit.

### Doubling groups and the analytic part of the H.-Q. Li estimate

* GroupShift through GroupConvolution derive translation of the domain,
  generator and energy density from left invariance of the heat kernel.
  FormSlopeIntegral bounds gradients of form-valued Bochner integrals.
* GroupAutocorrelation and GroupMean prove a Nash estimate by averaging
  translates. The original weighted iteration now also accepts this
  heat-specific Nash inequality. The prior PI statements are unchanged.
* FormWeightedGradient and NashGradientL1 give integral gradient estimates.
  GroupWBE proves weak Bakry–Émery on unimodular groups under local doubling.
  GroupModular derives unimodularity from global doubling.
* GroupLY proves group_LY and group_gradient with only the doubling constant
  in the estimates. GroupEndpoint proves group_pointwise for continuous
  gradient representatives and homogeneous_endpoint under a single dilation
  of ratio 2 with measure factor 2^Q. No reverse Poincaré or Gaussian gradient
  input is required. The bridge from actual Lie algebra, differential and
  growth data to these hypotheses is still open.
* lake build LiYau LiYau.Axioms passed. 2,067 checks, standard axioms only.
  Next handle the local-scale argument without unimodularity.

### Finite-scale group estimates

* GroupHaarSwap, GroupRightControl and GroupDistortion control right
  translations on a small ball and inversion on the whole group via
  exponential volume growth. GroupNash now works with left Haar measure.
* GroupWeightedL1 and GroupLocalWBE absorb the loss from inversion using the
  weighted row gradient estimate. GroupLocalLY gives group_local_LY with
  defect A/R² and group_local_gradient with factor C exp(C A t/R²).
  A, C and delta depend only on the local doubling constant.
* lake build LiYau LiYau.Axioms passed with 2,079 standard or axiom-free
  checks. Next derive kernel invariance from form invariance.

### Translation symmetry and the Lie differential

* GroupLeftForm, GroupCoreShift and GroupSymmetry prove that the kernel
  is left invariant exactly when the form is. The forward construction
  of an invariant kernel from an existing kernel needs only energy control
  under translation on a dense core.
* LieHorizontal and LieDifferential use Mathlib's GroupLieAlgebra,
  mulInvariantVectorField and mvfderiv. For the closure of the sum of the
  horizontal energies on compactly supported smooth functions (LieForm),
  translation invariance follows. LieGamma and LieGammaSmooth identify
  localGamma almost everywhere with the squared horizontal gradient,
  first by smooth testing and then by localization.
* lake build LiYau LiYau.Axioms passed with 2,097 checks, standard axioms
  only. Next prove smoothness of heat convolution on compact smooth data.
  The existence of the closed form, intrinsic metric and kernel for a
  bracket-generating family is separate.

### Lie heat convolution and pointwise endpoint

* SmoothParameter to SmoothIntegralAll prove all orders of smoothness for
  compact parameter integrals against a continuous weight. LieConvolution
  uses manifold charts and locally uniform compact supports. LieHeat proves
  heat_smooth for smooth compact data with no kernel smoothness assumption.
* HorizontalForm.endpoint and homogeneous give the first-power gradient
  estimates at every x with actual horizontal derivatives for the closed
  horizontal energy under the standing intrinsic kernel assumptions and
  global doubling or a dilation. No gradient representatives are assumed.
* lake build LiYau LiYau.Axioms passed with 2,106 checks, standard axioms
  only. Next localize the pointwise comparison to smooth cylinders.

### Pointwise cylinders and kernel-free group smoothing

* LiePointwise and LieCylinder prove the horizontal Li–Yau bound at
  the center of a cylinder for a LocalSol whose top slice is smooth
  near the center. The dilation version depends only on Q.
* GroupFormShift through GroupMean now support left-invariant forms
  before a kernel is available, preserving the existing kernel lemmas.
  FormHeatL1 gives positive L¹ contraction from the form. GroupContinuous
  to GroupBumpIteration yield a uniform L² estimate for heat applied to
  normalized Lipschitz bumps via the Nash inequality.
* GroupTent, GroupAverage, HilbertUltra, GroupEvaluation, GroupRows prove
  continuousRows_exists from local doubling at one radius and left
  invariance of the form under the standing metric and measure hypotheses.
  No kernel is required. The evaluation functional uses weak ultralimits
  of small-ball averages and Lebesgue differentiation.
* lake build LiYau LiYau.Axioms passed with 2,136 checks, standard axioms
  only. Next construct a strictly positive kernel from the rows.

### Strict positivity and kernel construction

* ContinuousKernel proves symmetry, continuity, nonnegativity, representation
  and Chapman–Kolmogorov. ContinuousDiagonal proves positivity on the
  diagonal by time halving. FormJetBound and FormHeatTaylor give factorial
  estimates and continuation of a zero pairing. ContinuousPositive combines
  these facts with geodesic connectedness to prove strict positivity.
* GroupConstruction proves LeftForm.kernel_exists, uniqueness for positive
  times, kernel_LY and weak_LY under local doubling. LieEndpoint proves the
  pointwise horizontal inequality directly on the form heat flow and the
  dimension-only kernel and cylinder estimates under a dilation.
* lake build LiYau LiYau.Axioms passed with 2,167 checks, standard axioms
  only. Next derive energy dominance for invariant forms. Existence of the
  closed form and its intrinsic metric identification remain separate.

### Energy dominance and the Lie metric

* FormMeasureQuad, GroupCoreMeasure and GroupDominance prove energy
  dominance from left invariance, independently of Lie theory and without a
  kernel or volume doubling. The key inputs are the measure parallelogram
  identity, strong continuity in form norm, covariance and Fubini.
* GroupUnitShift and GroupUnitAverage preserve local unit energy bounds.
  LieProbability, LieSmoothMetric and LieIntrinsic prove intrinsic_iff for
  the horizontal energy. HorizontalMetric uses smooth test functions with
  pointwise bounds on the sum of squares of the Lie derivatives. These
  arguments no longer require properness.
* lake build LiYau LiYau.Axioms passed with 2,187 checks, standard axioms
  only. Next construct the closed horizontal form from smooth data.
  Equivalence with the horizontal curve metric and the Lie growth inputs
  are still separate.

### Horizontal Sobolev graph on a finite-dimensional Lie group

* Take the closure of smooth compact data with all horizontal derivatives in the finite Hilbert sum of L² spaces. Differentiate the mass of right translates against left Haar measure to obtain the constant divergence correction. Test the distributional identity by smooth functions to prove locality and closability, including on non-unimodular groups.
* Identify the energy on the smooth core and prove both L² and uniform density, the latter by compactly supported smooth convolution. Prove lower semicontinuity along sequences with a converging energy bound by weak Hilbert compactness.
* `lake build LiYau LiYau.Axioms` passed with 2,210 checks, standard axioms only. The Markov property is the remaining condition for the constructed form.

### Markov contraction and horizontal Dirichlet form

* Smooth the two absolute values in the expression for clipping to [0,1], normalizing at zero to preserve compact support. Bound the scalar derivatives by one, apply the manifold chain rule and pass to the closed graph using dominated L² convergence and lower semicontinuity.
* `Horizontal.dirichlet μ V` assembles all nine defining fields of the regular strongly local form from the finite family on a second-countable locally compact finite-dimensional real Lie group with left Haar measure. No bracket generation or metric identity is used at this step.
* `lake build LiYau LiYau.Axioms` passed with 2,222 checks, standard axioms only. Next identify the differential operator including the constant Haar divergence term.

### Differential solutions and pointwise Lie group estimates

* Prove joint smoothness of horizontal differentiation. Identify the operator in `eq:Hormander-L` on the smooth compact core by integration by parts. The Haar divergence is the negative of the integrated derivative coefficient.
* Prove smooth dependence into L² on a common compact support, lift into the closed graph component by component and localize by a smooth spatial cutoff. `Horizontal.Solution.localSol` now derives form regularity and the local equation directly from joint smoothness and the differential equation. Prove completeness for a compatible left-invariant distance.
* `Horizontal.Solution.local_LY`, `dimension_LY`, `strip_LY` and `global_LY` give the pointwise statements for smooth positive solutions. `Horizontal.local_gradient`, `global_gradient` and `dimension_gradient` give the first-power estimates on compact smooth data for a constructed kernel. These use the smooth dual metric with local doubling, global doubling or a single volume-scaling dilation, respectively. No supplied closed form, kernel, completeness or form-valued regularity assumption.
* `lake build LiYau LiYau.Axioms` passed with 2,250 checks, standard axioms only. Next connect horizontal control curves to the dual metric. Bracket-generation consequences including ball-box estimates and hypoellipticity remain external.

### Control distance, volume growth and unrestricted positive solutions

* Define travel by concatenating differentiable subunit arcs with time-dependent controls. Prove left invariance and the smooth dual formula using mean value estimates, local integral curves of constant controls, and convolution of the distance function. ControlDistance requires a finite compatible metric equal to the infimum of those travel times.
* Prove each row is positive weak, then prove the kernel and positive weak Li–Yau assertions equivalent with identical constants on complete intrinsic spaces. Prove the full real limsup formulation of the squared entropy obstruction and a polynomial upper bound when the defect vanishes.
* `Horizontal.ControlDistance.doubling_iff` characterizes scale-invariant kernel Li–Yau by all-scale doubling. `small_volume`, `power_volume`, and `dimension` give the kernel, weak and smooth estimates under small-scale power growth, two-sided power laws at both ends, and a homogeneous dilation, respectively. The growth theorem turning a polynomial upper bound into two-sided power growth for connected Lie groups remains external. No ball-box or hypoellipticity theorem is presumed proved.
* `lake build LiYau LiYau.Axioms` passed with 2,280 checks, standard axioms only. Next derive geometric scaling from the differential of a Lie group automorphism.

### Graded automorphisms and the dimension exponent

* Compare Haar mass of inverse coordinate patches to additive Haar mass using Fubini, translated charts and uniform local Jacobian bounds. The local comparison constants disappear by iteration on shrinking neighborhoods. `HaarChart.char_det` identifies the Haar modulus of a smooth automorphism with the absolute determinant at the identity.
* A weighted tangent eigenbasis gives modulus 2 to the sum of the weights. The action on horizontal directions gives distance scaling by smooth duality. Deduce doubling, unimodularity and zero divergence. `Horizontal.Grading.local_LY` takes the pure sum-of-squares equation and gives the pointwise cylinder inequality. The corresponding kernel, positive weak, smooth strip and first-power inequalities are `Grading.estimates` and `Grading.gradient`.
* `lake build LiYau LiYau.Axioms` passed with 2,311 checks, standard axioms only. This version takes one graded automorphism and a compatible control metric. The next geometry step is to derive metric compatibility from horizontal reachability. Integrating a Lie algebra grading and establishing Chow accessibility from brackets are separate problems.

### Graded estimates without a supplied horizontal metric

* LieDual, LieDualBaire and LieDualSpace use finite subunit travel from the identity, Baire category on closed test sublevels, dilation and smooth bumps to construct the left-invariant smooth dual metric with the original topology.
* LieReachable derives proper geodesic geometry, doubling, unimodularity, kernel and positive solution estimates, the pointwise cylinder inequality for the differential sum of squares and the first-power gradient estimate. These statements require no supplied control distance, form or kernel. The cylinder uses dual distance. Bracket generation alone has not yet been shown to give reachability.
* lake build LiYau LiYau.Axioms passed with 2,331 checks, standard axioms only. Next construct the travel-time metric under local accessibility.

### Travel-time geometry and regular endpoints

* LieControl now defines velocities and paths using only the original topology and charts. LieReverse, LieAccessible and LieDuration prove reversal, the triangle inequality and local-to-global accessibility on a connected group. The new metric is compatible, realizes the infimum and coincides with the smooth dual distance.
* LieEndpointMap uses a surjective derivative in an endpoint chart and a strict travel-time budget to give an open set of attainable endpoints. LieScaleTangent and LieContract prove exact time halving under the inverse dilation. LieGradedAccess deduces arbitrarily short local access from a single such family or a countable closed cover with bounded travel times.
* lake build LiYau LiYau.Axioms passed with 2,357 checks, standard axioms only. Next produce endpoint families from horizontal directions.

### Horizontal endpoint families

* LieArc establishes C¹ regularity and two-sided travel estimates for integral curves of constant horizontal velocity. LieWord and LieWordRank construct finite products of paths and calculate the rank by restricting to coordinate axes.
* LieFrame derives accessibility when the original fields span the Lie algebra. LieConjugate and LieAdSpan extend this to full span of adjoint translates by arbitrarily short horizontal paths. One fixed budget suffices under a grading. Linear independence bounds the required number of arcs by the manifold dimension.
* lake build LiYau LiYau.Axioms passed with 2,375 checks, standard axioms only. Next pass to infinitesimal adjoint derivatives.

### Infinitesimal generation, graded estimates and volume converses

* LieAdAction, LieAdDerivative and LieAdSmooth construct the smooth adjoint representation, differentiate it along constant subunit arcs and prove stability of the span of arbitrarily short conjugates. LieGeneration derives accessibility and a compatible travel-time metric from infinitesimal generation at the identity. LieAdRank gives an equivalent test using at most dim G iterations.
* LieGeneratedLY gives the closed-cylinder differential inequality with C(Q)/R², kernel and positive-solution estimates with 4C(Q)/t, and a first-power gradient inequality under generation and one graded dilation on a connected group. The hypotheses do not require a supplied metric adapted to the fields, a Dirichlet form, a heat kernel or a volume estimate.
* LieDoublingIff, LieWeakGrowth and LieWeakEntropy characterize simultaneous kernel, weak and smooth strip estimates by local doubling (finite defect) and global doubling (zero defect). The weak-only converse uses existence of a kernel, automatic under local doubling. Volume entropy squared bounds the defect from below.

### End of the eight-hour run, 13 December 2026

Starting revision `052a102`. The pinned Yukaeru adapter now feeds the heat, energy and weak-solution constructions. For the direct proofs use FormIntrinsicA, FormIntrinsicAP, FormIntrinsicB, FormIntrinsicBF, FormTheoremCD, FormPositiveIff, FormTraceRegular and FormSharpDecay. The standing intrinsic form, completeness and kernel hypotheses are explicit. The positive trace and transfer results use kernel Li–Yau. The general form construction alone gives L² heat evolution without requiring a pointwise kernel.

Verification with `lake build LiYau LiYau.Axioms` passed (20,101 jobs). Of 2,410 checks, 2,409 depend only on propext, Classical.choice and Quot.sound, one is axiom-free. The project sources have no proof placeholders. The README lists the principal entry points.

Next prove that `Horizontal.infinitesimal` in LieAdSmooth agrees with the Mathlib Lie bracket after the tangent-space identification. Then derive local doubling for bracket-generating groups and global doubling from polynomial growth to finish the general Lie group statement. The graded application still needs the construction of a smooth graded automorphism from the traditional Carnot data. Separate tasks include the time-changed form and kernel, the remaining manifold applications, nonsmooth examples and Appendix A.

### Standard Lie bracket generation, 13 December 2026

* LieMixed, LieProductChart, LieLeftChart, LieRightChart and LieAdBracket prove `Horizontal.Bracket.infinitesimal_eq_bracket` by symmetry of the second derivative of chart multiplication. The formula uses the bracket of left-invariant vector fields in Mathlib.
* LieHormander proves equivalence of the standard Lie span condition with infinitesimal generation and the finite rank test. This supplies the generation hypothesis in the control metric, graded cylinder and growth results from the manuscript hypothesis in thm:Lie-groups.
* `lake build LiYau LiYau.Axioms` passed with 2,428 declarations, standard axioms only. Next derive local doubling for arbitrary bracket-generating groups.

### Weighted Lie algebra and normalized adjoint transport

* WeightBasis, WeightScale and WeightOperator select a basis adapted to the horizontal filtration. An operator raising filtration by k admits a continuous extension of its rescaling by r^k down to zero. LieWeightBracket uses the Jacobi identity to establish the required degree estimate.
* LieWeightLimit proves that the horizontal vectors still generate the limiting model. LieAdODE, LieLocalFlow and LieWeightFlow identify the rescaled adjoint action of local integral curves, including inverse transport, with operator exponentials. No existence of a Lie group exponential map is assumed.
* `lake build LiYau LiYau.Axioms` passed, 2,467 checks, standard axioms only. Next construct two families of rescaled maps for the ball inclusions.

### Two families of coordinate maps

* LieFrameProduct, LieScaledFamily and LieScaledArc prove the left-trivialized product law and transport in anisotropic coordinates. LieWeightedChart produces a fixed C¹ chart candidate with derivative the identity and rescaled differential close to the identity.
* LieAttain, LieFamilyConjugate, LieAttainExp and LieAttainFull realize the same limiting differential using paths of cost O(r). The subspace of attainable directions is invariant under exponentials of the limiting horizontal adjoint maps. Differentiating gives all directions by LieWeightLimit.
* `lake build LiYau LiYau.Axioms` passed with 2,490 checks. Next quantify the image of these two maps and their Haar volume.

### Local ball-box theorem

* PathBarrier and PathCover prove speed control and quantitative image coverage when the derivative bound is available only in the target neighborhood. LieWeightInverse through LieWeightBounds construct the inverse coordinate chart and control the rescaled inverse.
* LieBoxLower places the entire weighted coordinate box in a control ball of radius C r. LieWeightSpeed and LieWeightPath bound every subunit path, including finite concatenations and varying controls. LieBallBox puts the ball of radius c r in the same box. Neither doubling nor a graded automorphism is required.
* `lake build LiYau LiYau.Axioms` passed, 2,510 checks, standard axioms only. Next compute the Haar volume of these boxes.

### Connected Lie groups and Haar volume

* WeightVolume, LieInverseVolume and LieBallVolume convert both box inclusions to Haar bounds. LieLocalPower derives local two-sided power growth.
* Hormander.estimates in LieGroupTheorem proves thm:Lie-groups (a) for the kernel, positive weak and smooth solutions. LieGroupGrowth proves (c), the doubling characterization and polynomial necessity. The converse from polynomial upper growth alone still needs a proof. LieGroupGradient gives cor:poly-gradient (a) and a global version under doubling.
* lake build LiYau LiYau.Axioms passed with 2,530 checks and only standard axioms. Next construct the bounded time change at form level.

### Bounded Borel time changes

* WeightMeasure through WeightForm construct weighted L² and an equivalent complete graph norm, preserve the energy pairing and prove the Dirichlet axioms and equality of local domains.
* WeightEnergy proves equality of core energy measures and transfers dominance. WeightGamma uses core approximation and subsequences. WeightLocalGamma proves the full local density formula in eq:time-change-form even for weights with only almost everywhere bounds.
* lake build LiYau LiYau.Axioms passed with 2,542 checks, standard axioms only. Next construct the intrinsic metric and establish the generator formula. The weighted heat kernel still has to be constructed.

### Intrinsic metric of a bounded time change

* WeightUnit and WeightDistance give both estimates in eq:time-change-balls using the supremum of the weighted admissible functions. WeightMetric constructs the metric with the old topology and proves properness and completeness.
* WeightRebase and WeightRebaseGamma establish independence of energy measures and densities from the choice of compatible metric. Weight.intrinsic in WeightIntrinsic verifies the new form in its own metric.
* lake build LiYau LiYau.Axioms passed with 2,556 checks, standard axioms only. Next identify the generator and weak Poisson equations.

### Generator and harmonic functions

* WeightAdjoint identifies the adjoints of the forward and backward L² maps as multiplication by the weight squared and its reciprocal. WeightOperatorGraph proves equality of domains and eq:time-change-form via the generator graphs and the semigroup derivatives. WeightPoisson proves the local source transformation and invariance of weak harmonicity.
* lake build LiYau LiYau.Axioms passed with 2,564 checks, standard axioms only. Next construct the new kernel from smoothing of the original kernel and then transfer the estimates.

### Construction of the time-changed heat kernel

* WeightSmooth bounds the derivative of a smoothed row by its value in norm at half the weighted time. PowerControl and PowerRowLimit improve a power estimate until it gives a locally uniform Cauchy bound. WeightGrowth obtains the initial power estimate by Harnack. WeightApproxRow and WeightRowRep give continuous L² evaluation.
* The ContinuousKernel, ContinuousDiagonal and ContinuousPositive modules now separate the general EvaluationRows arguments from the homogeneous ContinuousRows specialization. EvaluationPositive rules out zero rows by a generator-domain barrier. WeightKernel.analytic (declaration Weight.analytic) proves the kernel part of the analytic assumptions directly from the original Li–Yau bound.
* SpeedChange extracts geometric transfer from TimeChange without assuming the IIKernel interface. SpeedChengYau works for almost everywhere positive weakly harmonic functions. SpeedTransfer and FormSpeedCost track constants through the elliptic estimates.
* lake build LiYau LiYau.Axioms passed with 2,611 checks and only standard axioms. Next match the two intrinsic heat spaces to SpeedChange and finish cor:bounded-time-change.

### Corollary cor:bounded-time-change

* SpeedInverse proves the reciprocal comparison. FormSpeedLink gives the finite and scale-invariant estimates with explicit dependence on the two original constants and the distortion. WeightTarget clips the Borel representative only on a null set and matches the intrinsic heat spaces.
* WeightTransfer proves the scale-invariant equivalence for any weighted kernel. Weight.bounded_time_change and Weight.bounded_time_change_global in WeightCorollary construct that kernel from the original assumptions. No IIKernel assumptions are required on either side. The general kernel-from-VD-PI lemma is separate.
* lake build LiYau LiYau.Axioms passed with 2,622 checks, standard axioms only. Next address the tree theorem, beginning with necessity of linear growth.

### Real-tree necessity

* TreeProjection uses the four-point definition of a real tree. TreeLength proves segment and ball estimates for Hausdorff measure. The projection coordinate is locally constant off the segment and has energy bounded by its length for any intrinsic form.
* TreeVariance, TreeDoubling and TreeConverse prove thm:tree-linear (b), with an explicit constant and all radii up to twice the scale. TreeVolume gives the lower half of the Ahlfors estimate and the forward doubling implication.
* lake build LiYau LiYau.Axioms passed with 2,638 checks, standard axioms only. Next construct the heat kernel from the resistance bound and develop sufficiency.

### Local resistance and thm:tree-linear (a)

* Resistance.kernel constructs the positive continuous heat kernel from the graph energy estimate. Tree.Radial.li_yau and Tree.Radial.global then give the forward estimates under intrinsicity, Radial and the linear ball bound. The proof derives same-ball Poincaré and log Lipschitz bounds for positive harmonic functions by an arctangent test at the scale of the log oscillation.
* lake build LiYau LiYau.Axioms passed with 2,662 checks, standard axioms only. Next construct the arclength form and prove Radial directly.

### Arclength coordinates for lem:tree-form

* Segment.map_eq and ae_iff transport Hausdorff measure and null sets along unit speed segments. LocalTree uses the four-point inequality on sufficiently small balls. LocalTree.atlas covers the entire skeleton by countably many open segments, using stability of interior points under endpoint perturbation.
* Segment.overlap recovers absolute derivatives by metric difference quotients on the support of the overlap measure. Atlas.oriented fixes the sign on arbitrary segments by polarization with the distance coordinate. Atlas.abs_independent proves independence of the absolute gradient from this choice.
* lake build LiYau LiYau.Axioms passed with 2,675 checks, standard axioms only. Next close the Lipschitz graph and prove the interval fundamental theorem for every graph element.

### Closed graph for lem:tree-form (a)–(b)

* TreeGraph through TreeMarkov construct the graph closure of compact Lipschitz pairs and prove the Markov property by weak lower semicontinuity. Segment.pull and Segment.test express endpoint increments as continuous linear tests of the gradient.
* Atlas.version proves existence of a continuous representative for every graph pair. Primitive.absolute gives absolute continuity along each compact segment and its derivative, Primitive.resistance gives the sharp resistance inequality. Primitive.identify and Atlas.injective prove closability. Atlas.local_energy gives strong locality and Primitive.product identifies product derivatives.
* This uses the nontrivial geodesic case so arclength has full support. On a singleton Hausdorff length vanishes. No volume upper bound is needed. The full build lake build LiYau LiYau.Axioms passed with 2,695 checks using only standard axioms. Next finish regularity by compact Lipschitz approximation, then identify the energy measure.

### lem:tree-form and thm:tree-linear for the constructed arclength form

* TreeEnvelope gives support-preserving Lipschitz approximation. Atlas.dirichlet, measure_eq, dominant, gamma, radial and intrinsic establish the remaining regularity, energy density, local resistance, and metric assertions. Atlas.kernel constructs a continuous positive heat kernel.
* Atlas.li_yau, global, converse and global_converse give both directions with explicit constants. Atlas.scale_iff treats Ahlfors regularity up to the extended diameter. TreeWeak gives weak-solution versions. All hold for any countable atlas provided by LocalTree.atlas, on nontrivial proper geodesic spaces with locally finite Hausdorff length. The converse requires FourPoint.
* lake build LiYau LiYau.Axioms passed with 2,713 checks using only standard axioms. Next derive the separate bounded-harmonic estimate lem:tree-CY at its stated radii.

### lem:tree-CY for bounded weakly harmonic functions

* Radial.continuous_version glues local representatives on open sets. Radial.bounded_harmonic takes any essential bound M on the ball of radius 4s and gives a continuous version there with Lipschitz constant 4 logCost(K) M / s on the half-s ball for 0 < s ≤ R/2. This uses a positive translate, the logarithmic test and a cutoff centered at the first comparison point.
* lake build LiYau LiYau.Axioms passed with 2,718 checks and only standard axioms. Next derive the finite metric graph example by analyzing distances along edges.

### ex:finite-graphs

* MetricGraph.Network uses a nonempty metric space covered by finitely many compact intervals or rays, glued only at their endpoints, with the path metric specified as the infimum over walks. Network.exit, cover_ball and volume give the bound 2(N+1)r. Network.proper, geodesic and localTree derive the geometric hypotheses, including loops, by interpolation and the radial metric on small balls.
* Network.estimates proves scale-invariant Li–Yau for the arclength form, for the kernel and all positive weak solutions. This uses the variational definition of the graph form. A separate differential-operator domain characterization at vertices is not used.
* lake build LiYau LiYau.Axioms passed with 2,731 checks using only standard axioms. Next derive the optimal coefficient of the explicit Euclidean book kernel.

### prop:euclidean-books, pagewise inequality

* Book.kernel is the Gaussian reflection formula on N pages of dimension d+1. Book.criterion computes the two spatial derivatives and the time quotient from the function itself. Book.HasLY uses every source, every positive time and Lebesgue-a.e. target in each open page. Book.sufficient gives A = (d+1)δ/2 + δ + N − 1 whenever δ ≥ (N−1)². Book.optimal and coefficient_iff prove necessity via continuity up to the spine.
* This conclusion is for the explicit formula and pagewise gradient. The variational identification on the glued space remains separate. lake build LiYau LiYau.Axioms passed with 2,747 checks using only standard axioms. Next derive the Gaussian and gluing identities.

### Metric measure book

* Book.Point identifies all copies of the spine. BookGeometry proves properness and geodesicity, BookMeasure transfers arbitrary a.e. statements into full Euclidean coordinates, and Book.ahlfors bounds ball volumes between one half and N times their Euclidean counterparts.
* Book.heat is a single continuous, symmetric positive expression in distances. Book.image_eq and Book.heat_eq identify the method of images and product formulas. Book.glued_optimal proves optimality using the gradient in the isometric charts on the full-measure open pages.
* lake build LiYau LiYau.Axioms passed with 2,766 checks and only standard axioms. The remaining analytic issue is to construct the variational form, identify its density and link the explicit kernel to its semigroup.

### Euclidean books · closure and locality

* BookGraph closes the joint value and vector gradient in the Hilbert product. BookParts extends pagewise integration by parts by continuity of both L² restrictions.
* BookLocal proves uniqueness and strong locality by testing inside each open page. BookMarkov passes the normal truncation to the graph closure. BookDirichlet constructs a regular strongly local form for every nonempty finite collection of pages.
* `lake build LiYau LiYau.Axioms` passed with 2,786 checks and only the standard axioms. The energy density and heat semigroup identification remain to be linked to the formula.

### Euclidean books · energy measure

* BookProduct and BookDensity identify the energy measure by compact Lipschitz tests. The parallelogram estimate transfers absolute continuity to the continuous form core.
* BookGamma passes the squared gradient formula to the whole closed domain. BookPatch localizes it using compact Lipschitz extensions.
* BookFormLY proves the sharp coefficient for the explicit function in the project's form-level HasLY predicate. Semigroup representation and the intrinsic metric are separate obligations.
* `lake build LiYau LiYau.Axioms` passed with 2,798 checks and only the standard axioms.

### Euclidean books · intrinsic distance

* BookSmooth derives the unit Lipschitz bound on open convex sets by translating normalized smooth tests and differentiating the convolution.
* BookUnit applies weak integration by parts on each page. BookIntrinsic extends to the spine by continuity and splits the reflected segment at a zero of its normal coordinate. Distance functions supply the reverse inequality.
* `lake build LiYau LiYau.Axioms` passed with 2,807 checks and only the standard axioms.

### Euclidean books · mass

* BookMass normalizes the full Euclidean heat profile. BookSplit uses the row sums of the reflection matrix to integrate full-space expressions on pairs of pages.
* BookRows proves that each reflected row is continuous, integrable, square integrable and has mass one at positive time.
* `lake build LiYau LiYau.Axioms` passed with 2,816 checks and only the standard axioms.

### Euclidean books · time regularity

* BookGaussian bounds the two images by the radial Gaussian and gives a displacement estimate. BookRate compares the time derivative on a window with a wider Gaussian.
* BookLimit proves dominated convergence and strong differentiation in L² with almost-everywhere representatives. BookTime obtains the strong row derivative for every positive time.
* `lake build LiYau LiYau.Axioms` passed with 2,827 checks and only the standard axioms.

### Euclidean books · spatial domain

* BookRadial bounds row Lipschitz constants and proves compactness of positive superlevels. BookBellGradient computes the Euclidean gradient and proves square integrability.
* BookThreshold closes positive functions by subtracting a threshold and taking the positive part. BookRowDomain identifies both components of the graph limit for each reflected row.
* `lake build LiYau LiYau.Axioms` passed with 2,837 checks and only the standard axioms.

### Euclidean books · operator evolution

* BookLaplacian and BookEuclidHeat identify the Gaussian Laplacian with its time derivative and integrate by parts against compact Lipschitz tests.
* BookPairTest and BookResidual unfold the variational equation into two-page integrals. The reflection isometry transports both gradients and the row sums reassemble the full weak equation, without an extra boundary assumption.
* BookOperator proves the generator identity on the closed domain. FormHeatUniqueness uses backward testing to give the time-shift identity for positive-time rows.
* `lake build LiYau LiYau.Axioms` passed with 2,850 checks and only the standard axioms. Initial convergence, representation and Chapman–Kolmogorov remain.

### Euclidean books · sharp coefficient

* BookVariance proves contraction of the explicit integral operator. BookInitial gives quantitative convergence on Lipschitz data. BookSemigroup proves the pointwise composition law by the row time shift.
* BookRepresentation uses lower semicontinuity of the L² norm against dense Lipschitz comparisons to recover semigroup representation for arbitrary L² data. No kernel assumptions enter.
* BookTheorem proves `prop:euclidean-books` and the same optimal coefficient for positive weak solutions. The form is defined by Lipschitz closure. A separate trace-space characterization of its full domain is outside this proof.
* `lake build LiYau LiYau.Axioms` passed with 2,861 checks and only the standard axioms.

### Kernel-free estimates for lem:kernel-from-VD-PI

* FormDaviesFlow uses core density in the form norm in the weighted-energy argument. FormDavies and FormNashSplit now work without a kernel. FormNashData uses the L¹ contraction for indicator inputs.
* FormBallData supplies the finite-net volume and integration bounds independently of any heat kernel. FormNash through FormNashIterate now need only intrinsic geometry, local volume doubling and Poincaré. Updated callers, including GroupNash.
* lake build LiYau LiYau.Axioms passed with 2,866 checks using standard axioms only. Next derive local bounds, oscillation decay and continuous evaluation rows.

### Local heat bounds and De Giorgi sublevel iteration

* RegularAverage and RegularHeat prove almost-everywhere local bounds uniform over initial data in the unit ball of L², for the solution and its operator. The finite net proof uses Poincaré to control the excess over the dyadic mean bound.
* RegularSuper derives the integrated supersolution test from the operator identity for bounded affine transforms on a ball. RegularCut, RegularTest and RegularEnergy give the truncation Caccioppoli estimate by measurable level locality and the bounded Leibniz rule.
* RegularScale and RegularSmall prove that sufficiently small relative measure below 1 forces a lower bound of 1/2 almost everywhere on the half ball if the rescaled negative source is at most 1. The threshold is uniform over the allowed radii.
* lake build LiYau LiYau.Axioms passed with 2,881 checks using standard axioms only. Next use a logarithmic test, Poincaré and the small-sublevel result to contract oscillations.

### Lemma lem:kernel-from-VD-PI completed

* FormKernelExistence.kernel_from_VD_PI (namespace FormData.IsDirichlet) constructs the kernel from the standing complete intrinsic assumptions, VolumeBound and HasPoincare at any positive radius. The constants for the two hypotheses may differ. The all-scale case follows by restricting to radius one.
* RegularLog through RegularDecay prove the logarithmic energy bound, lower bound from half the ball and geometric oscillation decay. RegularRows and RegularEvaluation pass from normalized heat averages to continuous L² rows by duality. RegularBarrier applies the small-sublevel lemma to resolvents to rule out zero rows everywhere. ContinuousPositive and FormKernelTime then supply positivity and joint continuity.
* lake build LiYau LiYau.Axioms passed with 2,896 checks using standard axioms only. Next connect existence to the kernel-free elliptic and weak formulations of Theorems C and D.

### FormEllipticExistence

* Proved uniqueness of the kernel on positive times. On a nonempty complete intrinsic space, elliptic condition (ii) on any family containing a positive radius now gives heat kernel existence, uniform Li–Yau for all positive weak solutions and the characterization by finite potentials with unique initial measure, including infinite time intervals.
* weak_equivalences assumes doubling and Poincaré at just one scale. For every family of radii, uniform weak Li–Yau is equivalent to each of the elliptic, hub, harmonic-gradient and local Li–Yau conditions. No kernel argument is needed.
* lake build LiYau LiYau.Axioms passed with 2,901 checks using standard axioms only. Next address global doubling on nilpotent Lie groups.

### Connected groups with nilpotent Lie algebra

* LieGlobalFlow gives complete horizontal flows. LieTower bounds the descending horizontal series by Mathlib's lower central series. LieLargeScale and LieLargeLimit rescale the descending filtration in reciprocal radius, retaining bracket generation at the limit. LieLargeLine through LieLargeChart realize a uniformly invertible frame by horizontal paths of linear cost.
* PathContinue, LieLocalSection and LieLargeLift continue local inverses without an injectivity assumption. LieLargeCompare compares charts at two comparable scales. LieLargeCover obtains a uniform covering number at infinity. GroupGlobalDoubling joins the doubling ranges.
* LieNilpotent gives global doubling, kernel, weak and smooth solution estimates with zero defect, and the global first-power gradient estimate. No growth assumption, simple connectivity or dilation is required. This covers the nilpotent case of thm:Lie-groups (b) and thm:intro-Li. The general polynomial-growth converse remains open.
* lake build LiYau LiYau.Axioms passed with 2,925 checks, standard axioms only. Next construct the Carnot dilation directly from graded Lie algebra data.

### From Lie algebra maps to global smooth group maps

* LocalHomTrack, LocalHomPaths and LocalHomExtend extend a local multiplication law by products of increments along paths, using homotopy invariance and simple connectivity.
* LiePairedFrame through LieLocalLaw construct simultaneous exponential coordinates, compare maps by the derivative of their quotient, and deduce the local group law. LieIntegrate and LieIntegrateEquiv give smooth global endomorphisms and automorphisms with prescribed bracket-preserving differential on a simply connected finite-dimensional real Lie group.
* lake build LiYau LiYau.Axioms passed with 2,944 declarations checked, standard axioms only. Next apply integration to algebraically stratified groups.

### Carnot groups directly from the layers of the algebra

* CarnotLayers and CarnotDilation start from a direct sum of layers, horizontal spanning, successive bracket spans and vanishing final bracket. They prove generation, the homogeneous dimension formula and bracket preservation. CarnotGroup constructs smooth group automorphisms for every positive scale on a simply connected group. CarnotVolume gives exact ball volume.
* CarnotTheorem proves prop:Carnot-LY (local_cylinder and estimates), cor:poly-gradient (c) and the Carnot case of thm:intro-Li (gradient), with constants depending only on the sum of the weighted layer dimensions. Any spanning horizontal family is allowed, including an orthonormal basis for any chosen first-layer inner product.
* lake build LiYau LiYau.Axioms passed with 2,956 checks, standard axioms only. General polynomial upper growth implying doubling remains open. Next specialize sharp compact decay to Lie groups.

### Compact Lie group case of thm:compact-LY

* LieCompact proves zero-defect Li–Yau for bracket-generating families on compact connected groups. On nontrivial groups the best gradient exponent is attained, even for the full form domain. FormCoreRate and LieSmoothRate prove sharpness even if one tests only smooth functions, by passing to the limit in the closed form-slope inequality.
* FormHeatEigen and LieEigenTranslate give a continuous eigenfunction representative and then a nonzero smooth eigenfunction of the same eigenvalue by averaging left translations against a smooth test. LieEigenSpectrum and LieCompactSpectrum identify the positive spectrum of the form with the classical smooth spectrum of the negative sum of squares. This does not claim regularity of all eigenfunctions on general manifolds.
* lake build LiYau LiYau.Axioms passed with 2,971 checks, standard axioms only. Next address the heat-kernel limit and Poincaré conclusion from the quoted BG semigroup inequality.

### cor:BG-LY and cor:BG-Poincare from the quoted semigroup inequality

* BGApproximation, BGSplit, BGLimit and BGSmooth prove the point-source limit. Smooth nonnegative probability densities suffice, without derivative regularity assumptions on the kernel beyond those derived from the form. Strong convergence after half the heat time controls the form slopes, while the row derivative controls time differentiation.
* BGKernel and BGPoincare derive the two corollaries under the intrinsic form assumptions from BG.Semigroup, the smooth-data bound quoted in the paper from BG17 Theorem 6.1 and (6.1) after discarding its nonnegative vertical term. The constants use b = 1 + 3κ/(2ρ₂), R = max(0,−ρ₁). FormL1Poincare gives a real integral estimate on the same ball for the local form domain near its closure. Identifying smooth functions with this domain in full manifold generality remains separate.
* lake build LiYau LiYau.Axioms passed with 2,983 checks, standard axioms only. Next investigate a direct curvature-dimension argument on compact spaces.

### Compact curvature-dimension argument

* CDCalculus spells out linearity, smooth differentiation rules and the spatial maximum test. CDEvolution, CDWeights and CDQuantity prove the drifted equations, complete the curvature-dimension square, and bound the weighted combination of the two gradients and the time derivative. CDMaximum uses an elementary time maximum lemma from IntervalMaximum.
* CDCompact and CDPositive prove the two-gradient bound for any smooth positive heat solution on compact X, starting the argument at a positive time and then taking it to zero. CDSemigroup derives the smooth-data BG estimate for a smooth evolution. CDKernel proves the compact kernel and same-ball corollaries directly from generalized CD, commutation, a smooth classical kernel and agreement of the horizontal form on smooth functions, under the intrinsic assumptions. No BG semigroup estimate is assumed in this compact route.
* lake build LiYau LiYau.Axioms passed with 2,997 checks, standard axioms only. Next construct the smooth calculus for sums of squares from flows. Noncompact comparison under the BG standing assumptions remains open.

### Sums of squares from smooth flows

* CDFlow through CDFlowCalculus build the smooth operator calculus for a finite sum of squares. Each direction is specified by a smooth real action, with its zero and addition laws. The proofs use ordinary derivatives along these curves, mixed derivative symmetry and a scalar second derivative test at a maximum.
* CDFlowCommute and CDFlowBochner derive horizontal-vertical commutation and the square identity from commutation of actions. CDFlowFlat proves CD with dimension m for m mutually commuting horizontal directions. On compact manifolds Flow.flat_LY gives the coefficient m/(2t) for all smooth positive solutions without assuming bracket generation. BG.commuting_kernel and BG.commuting_weak transfer this to the kernel and positive weak solutions under the indicated smooth evolution, density identification and form assumptions.
* lake build LiYau LiYau.Axioms passed (20,661 jobs). Of 3,012 declarations checked, one is axiom-free and the others use only propext, Classical.choice and Quot.sound. Two unused section variable warnings remain in ContinuousPositive and FormExteriorHeat.

### Handoff after the four-hour run from dfd3947

The main new results are the doubling–Poincaré kernel construction, bounded time changes, trees, finite graphs, Euclidean books, the connected Lie group local theorem, nilpotent and Carnot estimates, compact group sharp decay, and the curvature-dimension routes above. The theorem table in README.md records the scope.

Next target prop:intrinsic-id for variable smooth vector fields. Start by closing the graph of compactly supported smooth functions via integration by parts with smooth density, generalizing the horizontal Lie group construction. The two directions of metric identification will require control-curve estimates and local smoothing with variable coefficients. General manifold interior estimates, homogeneous operators and the polynomial-growth-to-doubling direction on Lie groups remain open. The noncompact BG argument still uses the quoted smooth-data estimate.

### Smooth vector fields with variable divergence

* VectorGraph through VectorClosedForm construct the closed L² graph of a finite family of smooth fields on a metrizable second countable locally compact finite-dimensional manifold. The locally finite Borel measure must satisfy the displayed compact-test integral identity with a continuous negative divergence for each field.
* VectorForm.distribution passes the variable correction through the graph limit using a compact L² test. VectorForm.zero_on proves locality, hence injectivity. VectorForm.dirichlet proves the regular strongly local form properties, using smooth uniform approximation with support control and Markov contraction. No bracket generation is needed.
* lake build LiYau LiYau.Axioms passed with 3,027 checks, standard axioms only. Next derive the adjoint identities for concrete fields and the smooth generator.

### Adjoint calculus and energy measures

* VectorCombination and VectorWeight derive the correction for smooth linear combinations and changes by arbitrary smooth positive densities. VectorLie.frame_dirichlet applies this to variable coefficients in a left invariant frame with Haar measure. These results do not require uniform ellipticity.
* VectorGenerator.generator identifies the weak Laplacian on compactly supported smooth tests as the sum of Xᵢ² minus AᵢXᵢ, where Aᵢ represents negative divergence. VectorTest and VectorMeasure prove the energy measure formula on smooth compact tests and absolute continuity on the entire core by graph approximation.
* lake build LiYau LiYau.Axioms passed with 3,045 checks, standard axioms only. Next recover the explicit carré du champ on the whole closed domain.

### Closed-domain energy and control curves

* VectorGamma.gamma identifies the carré du champ on the entire graph, using continuity of localized L² norms. VectorLocal.gamma_smooth removes the support restriction by smooth cutoffs. Smooth functions with horizontal norm at most one are admissible.
* VectorControl proves the smooth bound for finite concatenations of differentiable subunit arcs. FormAdmissibleLimit proves stability on open sets of finite measure under bounded pointwise convergence to a continuous function.
* lake build LiYau LiYau.Axioms passed with 3,054 checks, standard axioms only. Next construct local envelopes and prove the viscosity criterion. Arbitrary absolutely continuous paths and locally Lipschitz factorizations in prop:intrinsic-id remain outside these statements.

### Local envelopes

* FormEnvelope and FormActive prove that a continuous compact maximum satisfies the local unit energy constraint when this holds in neighborhoods of the active branches. Finite lattice maxima, pointwise closure and localization also allow vanishing slack.
* CompactEnvelope and CompactPenalty show continuity and uniform concentration of maximizers of f(y) minus n times a continuous penalty on a compact set. The result controls both the approximation error and the scaled penalty.
* lake build LiYau LiYau.Axioms passed with 3,063 checks, standard axioms only. Next apply these results to squared distances in smooth coordinates.

### One direction of prop:intrinsic-id for smooth global systems

* VectorChart constructs local coordinates with Lipschitz coefficients from smoothness on a boundaryless finite-dimensional manifold. VectorCost, VectorContact and VectorActive estimate the mismatch between the horizontal derivatives at the two arguments of a squared-coordinate penalty.
* VectorViscosity.contact_admissible deduces unit energy from the smooth upper test inequality by compact maximization and local limits. VectorContactLip derives that inequality from a metric Lipschitz bound by testing short integral curves in opposite directions.
* VectorDistance.ControlDistance.lower exhibits the distance function itself as a witness. This assumes the ambient metric is the infimum of finite concatenations of differentiable controlled arcs, and a continuous integration-by-parts coefficient for each smooth field, with regular Borel measure. No kernel estimates or bracket conditions are used.
* lake build LiYau LiYau.Axioms passed with 3,080 checks, standard axioms only. Next prove the reverse direction using contact tests on the weak graph.

### Contact inequality and controlled oscillation

* RightComparison passes from interior forward variations to endpoint bounds. VectorArc applies it to active lower branches along a controlled arc, then removes the penalization. VectorTravel proves equivalence of the smooth upper-test inequality and the metric 1-Lipschitz bound for continuous functions under the control metric hypothesis.
* lake build LiYau LiYau.Axioms passed with 3,087 checks, standard axioms only. Next prove Contact from energy admissibility via a weak scalar chain rule.

### Weak graph comparison and intrinsic identification

* VectorDirection, VectorPairLimit and VectorWeakChain pass a bounded nonlinear chain identity to the graph via strong L² approximation. PositiveGlue and VectorWeakMaximum exclude a positive interior cap under strictly negative weak directional derivative, with the variable divergence absorbed by making the cap small.
* VectorTouch proves the viscosity inequality by subtracting a local smooth upper test with a small bump. VectorIntrinsic.admissible_contact and ControlDistance.admissible_iff give both directions. VectorForm.ControlDistance.intrinsic proves equality with the travel-time metric on smooth global systems, assuming full support and the continuous adjoint identities. The distance is assumed finite and compatible with the topology through the ambient metric. The proof does not assume a heat kernel or a smoothing estimate.
* lake build LiYau LiYau.Axioms passed with 3,106 checks, standard axioms only. Next extend from differentiable control arcs to absolutely continuous paths and the dual symbol norm. Local Lipschitz factorizations remain open.

### Absolutely continuous paths and dual symbol length

* VectorSubunit defines ACPath on a real interval by continuity, absolute continuity in smooth Euclidean coordinates, an integrable speed majorant and an a.e. tangent derivative obeying the polar cotangent bound. SubunitDistance takes the infimum of integrated majorants on [0,1]. It needs no constant-rank hypothesis.
* VectorEnvelopeAC bounds the coordinate maximum by a Lipschitz function of the coordinates on compact sets. VectorACIntegral identifies its derivative along a path a.e. via a touching branch. VectorACChart and VectorACUpper prove comparison with integrated speed. VectorACShort gives rescaled short controls for the other inequality.
* VectorACIntrinsic.SubunitDistance.intrinsic (namespace LiYau.VectorForm) handles the smooth global field case with the dual norm constraint in prop:intrinsic-id. The formulation optimizes over integrable speed bounds. It assumes neither equality with the differentiable-arc metric nor a heat kernel. Local Lipschitz square roots of general symbols still need separate work.
* lake build LiYau LiYau.Axioms passed with 3,123 checks, standard axioms only. Next construct the divergence from smooth density charts.

### Smooth measure charts remove the divergence hypothesis

* VectorDensityChart.SmoothDensity describes local integration against a smooth positive density times any additive Haar measure on the model space. VectorDensityMeasure derives local finiteness and full support. VectorEuclidean and VectorChartParts compute the coefficient by differentiating the coordinate flux using compact integration by parts.
* VectorAdjointLocal proves uniqueness on overlaps and VectorPartsGlue combines the identities by splitting each compactly supported test finitely many times. In LiYau.VectorForm, SmoothDensity.operator produces smooth coefficients and the weak generator on smooth compact tests. SmoothDensity.intrinsic now starts with the density and subunit distance alone in the boundaryless smooth global-field case.
* lake build LiYau LiYau.Axioms passed with 3,144 checks, standard axioms only. Next develop local smooth-solution estimates without assuming completeness.

### Local classical estimates on manifolds

* VectorJoint, VectorMixed and VectorCaloric prove mixed differentiation, the equation for the time derivative, and closure under the auxiliary linear combination. VectorDG and VectorDGUniform turn the two patchwise interior estimates in LocalInterior into the compact-uniform backward bounds of lem:DG-local.
* TemporalCompact uses just a compact enlarged ball. VectorBackwardStep and VectorCenter apply the temporal lower bound and integrate the optimal scalar projection with a square-root time substitution. VectorLocalLY proves prop:Hormander-local-LY for positive classical solutions, including the center point and uniform small radii on compact sets. The DG interior bounds are explicit external inputs. This does not derive hypoellipticity for weak solutions.
* lake build LiYau LiYau.Axioms passed with 3,177 checks and only standard axioms. Next transport classical estimates by dilation.

### Homogeneous classical solutions

* VectorDilationSpeed transports the polar speed of AC paths and deduces the metric bound. VectorDilationTime and VectorDilationCylinder prove covariance of the sum of squares, classical equation and logarithmic inequality.
* VectorExpansion derives properness and the all-scale cylinder estimate by contracting into one compact ball. VectorClassicalLY takes the lower time face to zero without loss of constant. The theorem homogeneous treats the classical solution conclusions of prop:homogeneous-LY under Expands, SubunitDistance and LocalInterior. It does not construct the distance or the heat kernel from the bracket condition.
* lake build LiYau LiYau.Axioms passed with 3,191 checks and only standard axioms. Next derive the classical kernel equation from the form generator and smoothness.

### From the form generator to classical kernel estimates

* FormLaplacianCongr and VectorLaplacian identify the generator locally on smooth functions, using a cutoff even on noncompact manifolds. VectorKernelEquation proves the row PDE from smoothness and the kernel representation. VectorKernelBound converts pointwise bounds to intrinsic form bounds.
* VectorCompact.compact_estimates (namespace VectorForm) proves thm:compact-LY on nontrivial compact manifolds under global smooth fields, adjoints, SubunitDistance, LocalInterior and a smooth form kernel. It includes pointwise kernel LY, versions of all positive weak solutions, and equality of the optimal form and pointwise smooth rates with the least positive eigenvalue. VectorHomogeneousWeak.homogeneous_weak in the same namespace gives all-scale, kernel and unrestricted positive weak estimates for the zero-drift dilation case. Smoothness, kernel existence and the local analytic input have not been deduced from Hörmander bracket generation.
* lake build LiYau LiYau.Axioms passed with 3,208 checks, standard axioms only. Next construct the local form-valued lift of classical solutions.

### Classical and form-weak solutions

* VectorSpaceTimeBump and VectorFormPath give a common compact extension, a smooth form-valued path, and the correct time derivative in L². VectorWeakEquation and VectorWeak test against the full form domain on relatively compact patches. Caloric.weak requires no smoothness theorem for weak solutions.
* VectorWeakSlice and VectorWeakConverse prove the reverse direction for jointly smooth solutions via slice_identity and separation by compact tests. VectorForm.caloric_iff applies to arbitrary open time and space sets. VectorVersion proves Caloric.of_version, giving pointwise classical LY on the original solution from a weak version.
* lake build LiYau LiYau.Axioms passed with 3,221 checks and only standard axioms. Next derive kernel existence from semigroup regularity instead of assuming a smooth kernel.

### Eliminating the manifold kernel hypothesis

* EvaluationClosed and EvaluationLipschitz combine the closed graph theorem on compact cutoffs and Banach–Steinhaus on difference quotients. VectorEvaluation and VectorKernelExistence turn smooth semigroup outputs into continuous Hilbert rows, prove they are nonzero using smooth test functions and bounded generators, then construct the positive kernel on complete subunit spaces.
* VectorWeakRegularity, VectorRegularKernel and VectorRegularSolution recover time slices, smooth kernel rows and everywhere classical positive versions from WeakRegular. VectorForm.WeakRegular.compact and WeakRegular.homogeneous now construct the kernel and give simultaneous pointwise kernel, classical and positive weak conclusions, with both sharp gradient rates in the compact case. They require global smooth fields with adjoints, subunit distance, strip regularity and LocalInterior. The latter two remain external inputs.
* lake build LiYau LiYau.Axioms passed with 3,238 checks and only standard axioms. Next derive distributional tests directly from the form definition.

### From separated form tests to the full distributional equation

* FormWeakL2 derives space-time square integrability on patches. VectorWeakTest proves the tensor identity. FormTimePairing and FormTimeTesting prove the varying-test equation by time mollification, integration by parts and the strong L² limit. VectorSpaceTimeTest, VectorDistributionL2 and VectorWeakDistributional handle every smooth compactly supported space-time test, including product integrability and signs.
* VectorForm.Hypoelliptic.weak_regular reduces WeakRegular to the distributional smoothness input on open strips. VectorForm.SmoothDensity.compact constructs the adjoints and positive kernel and proves both parts of the compact theorem from the polar subunit metric, that parabolic hypoellipticity input and the patchwise DG bounds. No bracket-to-regularity implication is asserted.
* lake build LiYau LiYau.Axioms passed with 3,261 checks and only standard axioms. Next derive the vanishing divergence for homogeneous fields.

### Homogeneous fields in volume coordinates

* VectorDilationAdjoint and VectorDilationFamily prove covariance of the negative divergence for constant-Jacobian maps, and its vanishing by contraction to the fixed point. The proof uses the scalar derivative identity, with no polynomiality assumption on coefficients.
* VectorLinearChart and VectorDilationTests identify the density and volume factor in global coordinates and recover the vector identity from scalar tests. VectorLinearHomogeneous and VectorWeightedCoordinates prove the conclusions of prop:homogeneous-LY for the specified anisotropic dilations given SubunitDistance, Hypoelliptic and LocalInterior. No divergence or kernel assumption remains.
* lake build LiYau LiYau.Axioms passed with 3,275 checks, standard axioms only. Next propagate bracket generation from the origin.

### Bracket generation and the travel metric

* In VectorBracketWord through VectorBracketPropagation, iterated manifold brackets scale under the inverse dilation pullback. Full rank is open, so full bracket span at zero propagates to all points under positive weighted dilations.
* VectorReachable and VectorTravelMetric construct a compatible metric on a preconnected manifold assuming arbitrarily short travel to a neighborhood at each point. Smooth test functions separate points for this metric. Deriving this accessibility from bracket generation remains open.
* `lake build LiYau LiYau.Axioms` passed with 3,296 checks, standard axioms only.

### From finite travel to the polar speed metric

* `Travel.path` realizes arbitrary finite concatenations, with finitely many exceptional times. `finite_lipschitz` and `projected_lipschitz` give Lipschitz bounds for smooth projections. `Travel.ac` reparametrizes on the unit interval with integrated cost equal to the original duration.
* `ControlDistance.subunit` combines this realization with the upper gradient estimate for distance functions, proving equality of both infima. `Accessible.subunit` produces the metric required in the smooth manifold theorems from local accessibility.
* `lake build LiYau LiYau.Axioms` passed with 3,306 checks, standard axioms only. Next derive local accessibility from brackets.

### Maximal reachable slices and the control metric

* `VectorForm.LocalFlows.accessible` in VectorBracketAccessible proves the small-time neighborhood conclusion of Chow–Rashevskii given full bracket rank everywhere and joint smoothness of local flows. `LocalFlows` asks for the local ODE with initial value and joint smoothness near each (0,x), without a group law, completeness, or any transport bound.
* A slice of maximal dimension in a short orbit must contain the generators in its tangent spaces, since a transverse field would give a larger slice by flowing for a short signed time. Tangency passes to brackets by a closed-subspace derivative argument. Full dimension gives an open set by the inverse function theorem. Reversing short trips brings that neighborhood back to the starting point.
* `LocalFlows.subunit` produces the compatible polar metric on preconnected manifolds. Joint smooth dependence of local ODE solutions on initial data is still needed. The ordinary pointwise local integral-curve existence result alone does not provide it.
* `lake build LiYau LiYau.Axioms` passed with 3,326 checks, standard axioms only. Independent replay passed. Next use the constructed metric in the two manifold estimates.

### Manifold estimates with the constructed metric

* `LocalFlows.intrinsic` and `LocalFlows.compact` use the travel metric constructed from joint local flows and full bracket rank. The compact theorem retains distributional hypoellipticity and the two local DG interior bounds. All balls in the analytic input use the newly constructed metric.
* `LocalFlows.weighted` does the same for positive integer coordinate weights using only rank at zero. Next derive smooth flows in the weighted case by finite iteration of the triangular coordinate equations.
* `lake build LiYau LiYau.Axioms` passed with 3,329 checks, standard axioms only.

### Weighted homogeneous theorem from degree one and rank at zero

* `VectorForm.triangular_of_scaling` proves that coordinate i depends only on coordinates of strictly smaller weight. For two inputs agreeing there, their dilates differ by at most a^σᵢ times the original distance for 0 < a < 1. Local Lipschitz continuity near zero and homogeneity then give a bound proportional to a for the original component difference.
* `Triangular.flow` solves the coordinate ODE by finite Picard iteration. The fixed point is jointly smooth by integration on a fixed interval. `DegreeOne.flows` transfers it to the manifold. Neither smooth flow dependence nor accessibility is assumed in `DegreeOne.estimates`.
* `VectorForm.weighted_euclidean` in VectorWeightedEuclidean specializes prop:homogeneous-LY to Lebesgue measure. Positive integer weights, the scalar degree-one identity, and full span of the iterated brackets at zero suffice to construct the compatible polar metric. The Li–Yau conclusion for the kernel, positive weak and classical solutions, and all-scale cylinders retains `Hypoelliptic` and `LocalInterior` for the resulting system.
* `lake build LiYau LiYau.Axioms` passed (20,953 jobs, 3,343 checks, standard axioms only). Separate Lean compilation into an independent output tree also passed for all 1,252 library files. No generated files are tracked.
* Next address the local analytic inputs. The first target is the chart and density reduction in the manuscript's DG appendix for `VectorForm.LocalInterior` in VectorDGUniform. The full general manifold case also needs a proof of joint smooth dependence for the local ODE. The locally Lipschitz factorization case of prop:intrinsic-id remains open.

### DG appendix, Euclidean extension and control balls

* `compact_bracket_bound` selects finitely many iterated brackets by compactness of the product with the unit dual sphere. `exterior_bracket_bound` adds a fixed frame off the compact set. `dg_extension` constructs the smooth system, proves bounds on every derivative and the quantitative bracket inequality, and proves accessibility from that of the original fields. The added fields are constant already at distance 3r/2, so the two neighborhoods for accessibility overlap.
* `Agrees.operator`, `Agrees.first`, `Agrees.speed` and `Agrees.caloric` give the identities inside the smaller ball. `Agrees.balls` uses transfer of short trips to get equality of closed control balls for nearby centers. `Agrees.interior` transfers the backward estimate with unchanged constants on a smaller patch.
* `dg_reduce_at` and `dg_reduce` reduce the Euclidean case of lem:DG-local to bounded uniform systems. `weighted_uniform` applies this reduction to prop:homogeneous-LY using only the scalar dilation identity, positive weights, rank at zero, distributional hypoellipticity and the bounded uniform Euclidean DG input. The latter is the interior estimate of Danielli and Garofalo (DG08, Theorem 1.1) in the form of eq:DG-interior, still assumed here in all dimensions.
* `lake build LiYau LiYau.Axioms` passed (20,977 jobs, 3,379 declarations, standard axioms only). Remaining tasks include the product reduction in dimensions one and two, flattening the density and transferring through a local manifold chart. The underlying analytic DG estimate and hypoellipticity remain external inputs.

### DG dimensions one and two

* The product argument in the DG appendix is proved in VectorLiftDivergence through VectorDGDimensions. Adding two constant directions preserves full bracket rank and accessibility. Orthogonal projection onto the original factor does not increase control distance. Lifting a solution unchanged in the added coordinates preserves the equation and the sum of absolute directional derivatives.
* `dg_dimensions` applies the increase in dimension before the cutoff extension. This works in all positive dimensions and avoids a second proof of uniform bracket bounds on a product. `weighted_dg` only requires the uniform DG input in dimension at least three, with distributional hypoellipticity retained separately.
* `lake build LiYau LiYau.Axioms` passed (20,991 jobs, 3,400 checks, standard axioms only). Next construct volume coordinates locally and transfer the Euclidean argument to a manifold.

### DG appendix, local volume coordinates and the compact theorem

* `SmoothDensity.volume_chart` uses a rank-one shear whose determinant is the positive coordinate density. The inverse function theorem and change of variables give local volume coordinates. `DensityChart.fields` supplies global smooth representatives on a smaller patch. Brackets, full rank, adjoint corrections, and the caloric equation transport through the chart.
* `DensityChart.extension` constructs an accessible bounded uniformly bracket-generating system. `Carries.window` controls inverse images of short trips for all nearby centers. The resulting cylinder inclusion suffices in `DensityChart.interior_of_extension`. `SmoothDensity.dg` proves the reduction in the appendix for positive model dimension, with the original time window and constants.
* `LocalFlows.compact_dg` constructs the control metric, proves the local estimate and gives the kernel, positive weak and classical results of thm:compact-LY together with the spectral characterization. The hypotheses still include smooth local flows, the Euclidean DG08 interior input for bounded uniform systems in dimension at least three, and distributional hypoellipticity for the kernel conclusions.
* `lake build LiYau LiYau.Axioms` passed (21,017 jobs, 3,434 checks, standard axioms only). Next remove the flow hypothesis by proving smooth local ODE dependence.

### Removing the smooth local flow assumption

* `SmoothODE.smooth_postcomp` proves smooth superposition on continuous maps from a compact space by a uniform derivative estimate. `SmoothODE.solve` inverts the parameter-dependent fixed point equation near zero time in a Banach space. Applied to the Volterra integral, this yields a smooth family of paths. Uniqueness under compression of the time interval identifies the smooth endpoint map with the actual ODE solution, including at time zero. See `SmoothODE.flow` in VectorSmoothODE.
* `DensityChart.flow` transports these solutions to the manifold and `SmoothDensity.control` constructs the polar distance under full bracket rank. `SmoothDensity.compact_bracket` in VectorCompactBracket eliminates the local flow assumption and derives positive model dimension from nontriviality and connectedness. The two analytic inputs left in this theorem are the bounded uniform Euclidean DG estimate and distributional hypoellipticity.
* `lake build LiYau LiYau.Axioms` passed (21,031 jobs, 3,454 checks, standard axioms only). Next formalize the time-translation and gluing argument of Step 1 in the DG appendix, so that the estimate need only be supplied for one solution on one open set at a time.

### Uniformity in the DG appendix

* `DGOrders.uniform` in VectorDGOrders proves Step 1 of the appendix. A failure at arbitrarily small scales gives a sequence of strict violations. A small additive constant ensures positivity on a neighborhood even when nonnegativity was given only on the closed cylinder. Time translation packs these examples into disjoint intervals accumulating at zero. The pasted solution on a bounded open set contradicts the two individual estimates.
* `DG08.input` converts those two inputs (Danielli and Garofalo 2008, Theorem 1.1 at orders zero and one) to the uniform version used by `weighted_dg` and `SmoothDensity.compact_bracket`. `SmoothDensity.local_bracket` now gives lem:DG-local and prop:Hormander-local-LY directly with those inputs, without a kernel, completeness or hypoellipticity assumption.
* `lake build LiYau LiYau.Axioms` passed (21,041 jobs, 3,468 checks, standard axioms only). Next localize the distributional hypothesis in VectorHypoelliptic and reduce it to Euclidean space.

### Distributional regularity in volume coordinates

* `DensityChart.measure` promotes the smooth test identity to equality of measures on corresponding measurable sets using compactly supported cutoffs and regularity. `chart_back` and `chart_fwd` prove measure preservation on the space-time patches. `chart_square` and `chart_integral` transport local L² and the zero test pairing, including integrability.
* `DensityChart.lift_test` extends compactly supported smooth tests by zero. `pull_adjoint_test` and `equation` transfer the distributional equation. `smooth_glue` uses agreement of continuous versions on overlaps and a countable subcover. `SmoothDensity.hypoelliptic` now requires only `HormanderInput` on Euclidean open strips for fields of full spatial bracket rank there.
* `SmoothDensity.compact_euclidean` and `weighted_euclidean_inputs` give thm:compact-LY and prop:homogeneous-LY from the geometric data and two explicitly stated Euclidean PDE inputs. The underlying Hörmander (1967) and Danielli–Garofalo (2008) analytic estimates themselves remain assumed. No manifold heat kernel, prescribed metric, flow or local analytic estimate is required.
* `lake build LiYau LiYau.Axioms` passed (21,057 jobs, 3,486 checks, standard axioms only). Next address prop:intrinsic-id for general smooth symbols with locally Lipschitz factorizations.

### Intrinsic identification, variational upper tests

* `DiffusionSymbol` in SymbolBasic represents the smooth symmetric positive semidefinite symbol by its action on covectors. `IsClosure` in SymbolClosure spells out the smooth core and integral identity for a given Dirichlet form. `IsClosure.dominant` and `gamma_smooth` prove energy dominance and the local density formula. `generator` derives integration by parts on the closed domain from the smooth density.
* `FormData.IsDirichlet.no_energy_cap` uses nonnegativity of the energy of a localized positive perturbation. `DiffusionSymbol.IsClosure.touch` uses this comparison to show that smooth upper tests of admissible functions satisfy the unit symbol inequality. This argument needs no regularity of columns of a square root.
* `DiffusionSymbol.SubunitDistance.contact` gives the same test condition for distance-Lipschitz functions by following the negative symbol gradient for a short time. This uses the polar norm on absolutely continuous paths, also at rank changes.
* `lake build LiYau LiYau.Axioms` passed (21,077 jobs, 3,513 checks, standard axioms only). A separate compilation into an independent output directory passed for the preceding 1,304 files including the 3,486-check audit. Next derive local bounds for the coordinate square-root seminorm from smoothness and apply the envelope argument to both directions of prop:intrinsic-id.

### Intrinsic metric of a smooth symbol (prop:intrinsic-id)

* SymbolRoot and SymbolRootUniform prove a local Lipschitz bound for the square root of a nonnegative C² function, uniform in a compact parameter. SymbolCoordinates and SymbolCoordinateBound apply it to the coordinate seminorm of the symbol, including at a change of rank.
* SymbolCost and SymbolEnvelope control the energy of active branches of the local sup convolution. SymbolUpper gives the integral inequality on polar absolutely continuous paths. SymbolContactEnergy proves the unit energy constraint from the same upper tests by local relaxation.
* In SymbolIntrinsic, `DiffusionSymbol.IsClosure.admissible_iff` and `intrinsic` give both directions for a finite polar metric inducing the manifold topology, on a boundaryless manifold with smooth positive density. No completeness or heat kernel hypothesis is needed. The starting form here is a regular strongly local Dirichlet closure on smooth compact tests. Next construct it directly.
* `lake build LiYau LiYau.Axioms` passed (21,095 jobs, 3,538 checks, standard axioms only).

### Constructing the form of a smooth symbol (sec:manifold-form)

* SymbolTests, SymbolGraph and SymbolSpace give the pre-Hilbert graph inner product on compact smooth functions, take the separated completion and extend the contraction to L². SymbolParts uses the smooth density adjoint of the symbol gradient to construct a smooth generator localized in any prescribed neighborhood of the test support. SymbolInjective proves closability by testing the kernel of the L² map against this dense space.
* SymbolProduct through SymbolLocality prove boundedness of compact smooth multipliers and localization of approximations, yielding strong locality on the completion. SymbolLower, SymbolClamp and SymbolMarkov prove lower semicontinuity and the Markov property. SymbolDirichlet assembles regularity and density.
* `DiffusionSymbol.isClosure` and `DiffusionSymbol.intrinsic` (SymbolMetric) remove the assumed form. The inputs for prop:intrinsic-id are now the symbol, smooth density and finite topology-inducing polar metric. The construction uses no quoted PDE estimates. Next specialize the BG corollaries to the resulting form with the classical symbol gradient and smooth kernel.
* `lake build LiYau LiYau.Axioms` passed (21,121 jobs, 3,571 checks, standard axioms only).

### Classical curvature corollaries (cor:BG-LY and cor:BG-Poincare)

* SymbolHeat differentiates heat averages of compactly supported data also on noncompact manifolds. SymbolLog and SymbolSemigroup convert the quoted BG17 horizontal estimate on smooth densities into the form inequality using positivity and the logarithmic chain rule. SymbolPointwise proves equivalence of pointwise and energy formulations for smooth rows. SymbolNear handles functions smooth only near a compact set.
* `DiffusionSymbol.bg_curvature`, `bg_poincare` and `bg_uniform` take a smooth symbol with smooth positive density, complete polar distance and smooth positive heat kernel, and the classical semigroup estimate `ClassicalBG` (BG17, Theorem 6.1 and (6.1)). The kernel bound holds everywhere and both integrals use the original ball. Generalized CD to the quoted semigroup estimate is still external in this generality.
* `lake build LiYau LiYau.Axioms` passed (21,135 jobs, 3,582 checks, standard axioms only). Separate compilation through SymbolMetric passed for 1,336 files and 3,571 checks. Next derive the smooth calculus from the symbol and use the project's direct compact maximum principle.

### Direct compact curvature theorem for smooth symbols

* SymbolFrame and SymbolMixed construct a local representation by two smooth families using cutoff coordinate directions and symbol gradients. SymbolOperator and SymbolDivergence construct the divergence from the smooth density adjoint and derive its mixed second order expression. SymbolLinear, SymbolLogRule, SymbolTime and SymbolOpTime prove linearity, logarithmic calculus and commutation of time derivatives.
* SymbolNoCap and SymbolMaximum prove the maximum principle by a positive perturbation and a smooth monotone test. SymbolCalculus constructs the two-symbol calculus. SymbolLaplacian and SymbolEquation identify the generator and prove the pointwise heat equation for smooth kernel rows.
* `DiffusionSymbol.compact_cd` and `compact_poincare` give cor:BG-LY and cor:BG-Poincare on compact manifolds directly from commutation, generalized CD with curvature lower bound −R, the smooth density, finite polar metric and positive heat kernel with smooth rows. No quoted semigroup gradient estimate enters these compact results.
* `lake build LiYau LiYau.Axioms` passed (21,163 jobs, 3,609 checks, standard axioms only). Next develop bounded subsolution comparison on complete noncompact conservative spaces for the BG argument.

### Noncompact parabolic comparison under conservation of mass

* SymbolRamp through SymbolWindow use a smooth increasing test of the positive part and integrate the energy inequality in time. SymbolWeight, SymbolClose and SymbolCutoff approximate intrinsic Lipschitz cutoffs in the graph norm with a uniform error estimate for bounded families of L² weights.
* `DiffusionSymbol.Comparison.majorized` gives comparison on a complete polar space with an upper majorant uniformly bounded in L² and L∞. SymbolEvolve and SymbolEvolveTime prove joint smoothness, the time derivative formula and the classical heat equation on compact smooth data.
* `Comparison.bounded` in SymbolComparison uses smooth heat barriers and stochastic completeness to remove the L² majorization assumption for smooth bounded-above subsolutions. This uses a smooth positive heat kernel and no volume growth assumption. Next apply comparison to the BG quantity multiplied by the solution.
* `lake build LiYau LiYau.Axioms` passed (21,191 jobs, 3,636 checks, standard axioms only). The earlier full kernel replay with leanchecker-paranoid completed successfully for the 1,304-module snapshot through f095a7f.

### Direct noncompact curvature theorem

* SymbolOpProduct through SymbolSubcaloric cancel the logarithmic drift by multiplying the weighted two-gradient quantity by the heat solution. SymbolControlled, SymbolCDWindow and SymbolCDEstimate apply bounded comparison on positive time windows.
* SymbolData, SymbolShift and SymbolCDPositive bound the evolved time derivative by evolving the generator of the initial datum, apply the estimate after adding a positive constant and pass to zero. SymbolClassical proves `bg_two` at every positive time on compact smooth nonnegative probability data.
* SymbolCorollaries proves `cd_li_yau`, `cd_poincare` and `cd_uniform` directly, superseding the earlier dependency on a quoted gradient estimate. The inputs are smooth symbols, smooth positive density, complete polar metric, smooth positive form heat kernel, mass one, bounded heat gradients over finite times on compact smooth data, horizontal–vertical commutation and generalized CD. The uniform result assumes nonnegative curvature.
* `lake build LiYau LiYau.Axioms` passed (21,215 jobs, 3,659 checks, standard axioms only).

### All-time kernel estimate retaining the vertical term

* SymbolShrinking through SymbolEnergyLimit use smooth probability densities in shrinking balls and compact differentiation under the integral to pass values, time derivatives and full spatial differentials to kernel columns. This works separately for every smooth symbol.
* `DiffusionSymbol.kernel_two` passes the full BG estimate to every point at every positive time, with the original signed curvature parameter. `nonnegative_two` and `nonnegative_ly` recover the coefficient b = 1 + 3κ/(2ρ₂) and cost Nb²/(2t) for nonnegative curvature.
* `lake build LiYau LiYau.Axioms` passed (21,229 jobs, 3,671 checks, standard axioms only). Separate compilation passed through 7c2364e (1,383 files, 3,659 checks).

### Two gradients for positive weak solutions

* SymbolDualTwo defines the estimate using derivatives along both families of gradient flows. Such flows exist and the dual inequality is equivalent to the usual one for smooth logarithmic slices. SymbolRowBound and SymbolDomination derive local integrable derivative bounds from the kernel inequality and the previously proved time derivative estimates.
* SymbolAlong, SymbolPotentialTwo and SymbolJetBound differentiate arbitrary finite-valued heat potentials in these directions and prove the pointwise dual inequality. The initial measure need not have finite total mass.
* SymbolWeakTwo and SymbolCDWeak combine this with the positive trace theorem. `cd_weak` and `cd_weak_nonnegative` give the unique initial measure, the form inequality and the pointwise dual estimate on the heat-potential representative. No global space-time norm bound is imposed on the solution. Full spatial smoothness is not asserted.
* `lake build LiYau LiYau.Axioms` passed (21,247 jobs, 3,689 checks, standard axioms only).

### Classical solutions of the symbol equation

* SymbolDivergence gives the mixed expression on a neighborhood. SymbolOpJoint proves joint smoothness on smooth families. SymbolFormPath lifts compactly supported paths into the form domain using the unit resolvent applied to the path minus its divergence operator.
* SymbolFormEquation and SymbolWeak prove the weak equation from the smooth pointwise heat equation by localization on compact space-time sets. SymbolCDSmooth proves `cd_smooth` and `cd_smooth_nonnegative` for all positive classical solutions on strips under the same hypotheses as SymbolCDWeak, with no bound at spatial infinity on the solution.
* `lake build LiYau LiYau.Axioms` passed (21,257 jobs, 3,700 checks, standard axioms only).

### Conservation from curvature and integrated vertical energy

* SymbolHeatEnergy, SymbolWindowSquare and SymbolEnergyWindow control the squared positive part of the weighted subsolution by the two energy densities and the squared time derivative. This gives another route through comparison without assuming conservation.
* SymbolFiniteHeat proves the horizontal and time bounds directly from the form. SymbolConservative derives conservation from finite vertical energy on compact positive-time intervals in place of mass one. Bounded heat gradients are still assumed.
* SymbolBE and SymbolBEClassical specialize to ordinary Bakry–Émery CD using a zero auxiliary symbol. The vertical energy condition is automatic. For nonnegative curvature this recovers the classical N/(2t) estimate for the kernel, unrestricted positive weak solutions and positive classical solutions.
* `lake build LiYau LiYau.Axioms` passed (21,271 jobs, 3,721 checks, standard axioms only).

### Ordinary Bakry–Émery CD without heat gradient or conservation inputs

* SymbolLocalizedCut and SymbolLocalWeight keep approximation errors within a fixed compact set. SymbolSquareWindow and SymbolSquareComparison prove comparison on complete polar spaces for smooth subsolutions with uniformly square-integrable positive parts. No global maximum bound or conservation is required.
* SymbolBEProduct through SymbolBEDual derive a dual self-improvement of the Bochner inequality by substituting normalized products. SymbolBernstein through SymbolExcess give a smooth square-root subsolution on short windows. SymbolBernsteinWindow and SymbolInteriorGradient bound the gradient away from time zero using only bounded values and finite horizontal energy.
* In SymbolClassical the heat gradient hypothesis is now restricted to compact positive-time intervals. SymbolBakry derives this bound for the horizontal symbol from ordinary finite-dimensional CD. The other inputs are smooth positive density, complete polar metric and a smooth strictly positive kernel for the constructed form. For any real lower curvature bound, `bakry_conservative` and `bakry_signed` give conservation and a finite-defect kernel estimate. Under nonnegative curvature `bakry_kernel`, `bakry_smooth` and `bakry_weak` give the classical coefficient 1 and cost N/(2t).
* `lake build LiYau LiYau.Axioms` passed (21,299 jobs, 3,756 distinct checks, one axiom-free and the others using only propext, Classical.choice and Quot.sound). The broader generalized CD theorem still uses bounded gradients on positive windows and either mass one or integrated vertical energy control. Separate compilation through ced38a2 passed for 1,411 files.

### Whole-library check

* `lake env lean tools/CheckAxioms.lean` passed over 12,812 constants including 9,102 theorem declarations in 1,424 imported LiYau modules. A separate negative test in a temporary module failed as intended on an unexpected axiom. The named audit still checks for the existence of the individual results.
* Separate compilation using a distinct build directory passed for 1,425 source files under LiYau, including the 3,756 named checks, through feda3cf.

### Verification of the 13 December proof tree

* `lake build LiYau LiYau.Axioms` passed (21,299 jobs, 3,756 named checks). The full `leanchecker-paranoid -v LiYau` replay passed for 1,426 modules. The normal build retains two unused-section-variable warnings in FormExteriorHeat and ContinuousPositive.
* Two independent output directories were built using the pinned dependencies. One used `-j1 -DElab.async=false`. Both passed after bringing their import sets up to date. A further build from a Git archive of 309a996 compiled the 176 changed Lean files with warnings treated as errors, reusing compiled unchanged dependencies. All four builds produced byte-identical printed signatures, with universe levels, for all 3,756 named checks.
* The full dependency scan passed in all four builds. Asynchronous and synchronous elaboration generated different numbers of internal helpers. The difference in declaration names was confined to generated proof, tactic and pattern-matching auxiliaries.
* After the library checks, `lake env lean -DwarningAsError=true tools/BakryPoincare.lean` passed. The two examples apply the library to obtain same-ball L¹ Poincaré bounds for ordinary CD, including the scale-independent constant for nonnegative curvature. They require neither conservation nor an additional gradient bound as input.

### From a local Sobolev gain to Hörmander regularity

* SobolevMoments and SobolevSmooth prove smooth representation for L² data in every Sobolev order, using Bessel potentials, integrability of Fourier moments and equality on Schwartz tests. SobolevLocal and SobolevGlue handle changes of Haar normalization, localization by cutoffs and countable gluing of the continuous versions.
* SobolevDual proves weak closedness with the original L² bound. SobolevTruncate and SobolevWeights characterize fractional orders by uniform L² bounds on frequency balls and prove that the approximations admit smooth representatives. SobolevAbsorb permits a quarter of the next doubled-radius norm on the right, using the at-most-linear growth for a gain of at most one.
* VectorSobolevGain and VectorFrequency reduce the previously quoted regularity step to a specific open estimate. In `VectorForm.hormander_of_frequency`, prove `FrequencyStep` on some neighborhood of each point with a fixed positive gain of at most one, uniformly in frequency radius. The gain may depend on the neighborhood. No such analytic estimate has been assumed in the library as an axiom.
* `lake build LiYau LiYau.Axioms` passed (21,319 jobs). `lake env lean tools/CheckAxioms.lean` checked 12,944 constants including 9,172 theorem declarations in 1,434 imported modules.

### Step-one Hörmander regularity from the equation

* ParabolicTest extends the distributional equation to complex tests. ParabolicPhase and ParabolicExpansion conjugate the adjoint by oscillations with temporal frequency r² and spatial frequency r. ParabolicPrincipal constructs a smooth reciprocal of the principal symbol near the product of the normalized directions and the cutoff support. This step uses full rank of the original fields.
* ParabolicFamily, ParabolicPair and ParabolicDecay prove uniform decay to all orders by iteration. ParabolicNormalize, ParabolicDual and ParabolicFourier transfer the estimate to Euclidean space-time Fourier variables with the correct Haar normalization. FourierRegularity proves inversion for the localized L¹ data by Schwartz duality.
* `Parabolic.regularity` proves smooth representation for variable-coefficient systems spanning at every point of the open set. `SmoothDensity.elliptic` transfers this to manifolds. `SmoothDensity.compact_elliptic` gives the compact conclusions assuming only DG08 among the two PDE inputs. The general bracket case is still open because the principal symbol can vanish.
* `lake build LiYau LiYau.Axioms` passed (21,345 jobs) and the whole-library audit passed on 13,205 constants including 9,278 theorems.

### Compact full-rank theorem without PDE inputs

* VectorSymbol connects the sum of squares to the diffusion-symbol calculus by the adjoint of a smooth linear combination. VectorBracketAction transports the commutator identity through charts. VectorFrameControl controls arbitrary smooth vector fields by the given spanning family on a compact manifold.
* VectorBochner and VectorBochnerBound expand Γ₂ and absorb the commutators using the sum of squares of ordered second derivatives. VectorCD obtains ordinary CD with some real curvature lower bound and dimension parameter 4(card ι + 1). VectorCDKernel obtains a finite-defect kernel estimate. VectorFullRank uses the compact abstract theorem to remove the defect and recover sharp spectral decay.
* `SmoothDensity.compact_full_rank` proves both parts of `thm:compact-LY` for smooth fields spanning the tangent space at every point of a nontrivial compact connected boundaryless manifold with smooth positive density. It uses neither the Hörmander nor the DG08 hypothesis. It does not assert the local interior estimate in `compact_elliptic`. The restrictive hypothesis here is original-field rank, not merely bracket rank.
* `lake build LiYau LiYau.Axioms` passed (21,361 jobs). `lake env lean tools/CheckAxioms.lean` passed on 13,295 constants including 9,339 theorem declarations in 1,455 imported modules.

### A subelliptic gain for families of compactly supported smooth functions

* SubellipticTest through SubellipticGrowth establish the formal adjoint identity, horizontal energy estimate with divergence sources and scale-dependent L² estimates on a fixed compact support.
* SubellipticBracket, SubellipticWords and SubellipticFrame obtain the time gain, use the Jacobi identity for arbitrary bracket words, and extract a common strictly positive gain ε from rank on the compact set. SubellipticDifferentiate and SubellipticIterate preserve the divergence source equation under differentiation.
* `Subelliptic.iterate_gain` bounds derivatives of order n by O(r^(n(1−ε))) in L² for a uniformly bounded family satisfying the differentiated equation and scale closure. The next step is to realize this family by kernels applied to the distributional solution.
* Both Lake targets passed (21,381 jobs). The whole-library check passed for 13,516 constants including 9,479 theorems.

### Applying the gain to distributional solutions

* SubellipticJet through SubellipticSupport prove the uniform kernel estimates by differentiating scaled differences. The kernels have fixed compact support and vanish when r‖x−y‖ > 1.
* SubellipticIntegral through SubellipticResolve construct smoothings of a locally integrable weak solution. The two-variable computation in `Subelliptic.Localizer.slice_adj` gives the precise source and divergence terms after testing the equation. `Subelliptic.Localizer.gain` now applies the common gain at all orders to these actual smoothings. Next convert this into rapid decay of the localized solution.
* Both Lake targets passed (21,401 jobs). The whole-library check passed for 13,702 constants including 9,566 theorems.

### Fourier decay from arbitrary bracket rank

* SubellipticFrequency through SubellipticDirections bound the Fourier transform by the L² norms of finitely many directional derivatives on a fixed compact support. SubellipticDilation and SubellipticConvolve identify the smoothing with a convolution and control its Fourier multiplier from below.
* SubellipticPowers and SubellipticRapid combine those estimates. For any requested decay power N the proof chooses n with nε ≥ N + dim. `Subelliptic.Localizer.smooth` obtains a smooth representative for a cutoff of the solution via Fourier inversion. Next specialize to chart equations.
* Both Lake targets passed (21,415 jobs). The whole-library check passed for 13,818 constants including 9,603 theorems.

### Closing the Euclidean parabolic regularity input

* `Subelliptic.Localizer.regularity` in SubellipticInterior covers locally integrable real solutions on open sets under the space-time rank condition and the stated homogeneous adjoint test identity. ParabolicBracket and ParabolicWeak establish both hypotheses for every compact subset of a chart strip. `VectorForm.hormander` in ParabolicHormander proves exactly `HormanderInput` (the homogeneous chart equation used in the paper, without an assertion for general distributional right-hand sides).
* `SmoothDensity.bracket_hypoelliptic` gives manifold regularity. `SmoothDensity.compact_kernel` and `weighted_kernel` construct kernels with smooth rows without DG08. `SmoothDensity.compact_dg08` and `weighted_dg08` give the Li–Yau conclusions conditional only on the indicated DG08 instances. Next isolate the smooth compact spectrum from the short-time estimates.
* Both Lake targets passed (21,429 jobs). The whole-library check passed for 13,896 constants including 9,624 theorems.

### Spectrum without the interior bounds

* `WeakRegular.eigen` in VectorEigen gives smooth representatives of every form eigenfunction using the heat evolution at time one. The positive form spectrum is the smooth spectrum of the differential operator with its density correction. VectorEigenGradient and VectorEigenBound use a maximum of the horizontal gradient of a smooth eigenfunction to bound every admissible gradient decay rate by its eigenvalue.
* `WeakRegular.gap` includes the exact centered L² operator norm at every nonnegative time. `SmoothDensity.compact_gap` in VectorBracketGap constructs the compact kernel and first positive smooth eigenvalue and bounds both gradient-rate sets by this number without DG08. Attainment of the gradient rate for all positive times remains conditional for general bracket rank.
* Both Lake targets passed (21,437 jobs). The whole-library check passed for 13,906 constants including 9,633 theorems.

### A global L¹ Poincaré inequality from the bracket condition

* TransportChart through TransportMotion control the change in a smooth function along a family of paths uniformly in the parameters, by integrating its horizontal gradient and comparing Jacobians. TransportExtend, TransportSlice and TransportEndpoint carry that control through the maximal-slice argument. TransportRectangle and TransportOscillation give a local estimate by averaging the endpoint comparison.
* VectorVolumeIntegral and VectorLocalOscillation transfer the estimate to a volume chart. TransportOverlap compares centering constants on intersecting neighborhoods. `SmoothDensity.global_l1` in VectorGlobalL1 proves a single global L¹ oscillation bound for smooth functions on the compact connected manifold, with no curvature assumption or DG08 input. Next combine this with heat smoothing and the sharp L² spectral estimate at positive times.
* Both Lake targets passed (21,465 jobs). The whole-library check passed for 14,019 constants including 9,689 theorems.

### Sharp gradient decay after arbitrary positive waiting time

* VectorPositiveTime applies uniform boundedness to heat difference quotients, obtaining an L²-to-Lipschitz bound at every fixed positive time. VectorCenterDecay and VectorCompactBounds give the centered spectral estimate, L¹-to-L² smoothing, a positive uniform lower kernel bound and subtraction of constants. VectorDelayedLip combines these with the L¹ Poincaré estimate. VectorDelayedForm passes to form-domain functions by core density.
* `SmoothDensity.compact_delayed` in VectorBracketDelayed proves the estimate of thm:compact-LY(b) with its sharp exponent and the two stated exceptional-set conventions on every range t ≥ s > 0. The constant may depend on s. Even on this restricted range no faster rate works. The all-time estimate still needs a bound uniform as s decreases to zero. Next derive the positive-time Li–Yau bound for solutions.
* Both Lake targets passed (21,477 jobs). The whole-library check passed for 14,082 constants including 9,720 theorems.

### Positive-time Li–Yau without DG08

* VectorOrbitSmooth proves that the continuous version of a positive weak solution is caloric on the whole open strip. VectorDelayedTime and VectorDelayedLog control both the time derivative and the horizontal gradient of a heat evolution relative to its value, with exponential decay at the first positive eigenvalue. VectorOrbitLog starts the evolution at s/4 and passes to logarithms for t ≥ s.
* `SmoothDensity.compact_positive_time` in VectorBracketTail includes the sharp delayed gradient theorem and `TailLY` in VectorTailLY. For every s > 0 a single M(s) works for the kernel, positive classical solutions and positive smooth representatives of positive weak solutions, for t ≥ s in their domains. The coefficient of the logarithmic time derivative is 1. This does not give a uniform constant at zero. Next strengthen the kernel regularity from smooth rows to joint smoothness.
* Both Lake targets passed (21,489 jobs). The whole-library check passed for 14,157 constants including 9,750 theorems.

### Joint smoothness

* OperatorBound, OperatorJet and OperatorSmooth use uniform boundedness on normalized differences and the mean value theorem to prove smooth dependence in operator norm from smooth evaluation on every input. OperatorManifold transfers the result to Hilbert-valued maps on boundaryless manifolds.
* VectorStrongRow derives smooth evaluation from weak strip regularity and pointwise slice agreement. `WeakRegular.smooth_kernel` in VectorStrongKernel pairs two smooth L²-valued rows at half time. VectorBracketJoint proves `SmoothDensity.compact_smooth_kernel` and `weighted_smooth_kernel` without DG08, including joint smoothness at positive times in both spatial variables.
* Both Lake targets passed (21,503 jobs). The whole-library check passed for 14,210 constants including 9,765 theorems. Next investigate the all-time compact estimate when length-two brackets suffice and the system has transverse symmetries.

### Step two with transverse symmetries

* VectorStepTwo defines the two rank conditions and the auxiliary symmetry assumption. VectorStepControl, VectorMixedControl and VectorMixedBound estimate the Bochner error using the horizontal and mixed second derivatives. VectorMixedAbsorb splits that error at a parameter depending on the vertical coefficient. VectorStepProduct and VectorStepVertical turn operator commutation into commutation of energies and the vertical sum of squares. `Bochner.step_cd` in VectorStepCD derives generalized curvature-dimension with dimension parameter 8(card ι + 1).
* VectorStepKernel and `SmoothDensity.compact_step_two` in VectorStepCompact prove both parts of thm:compact-LY at all times, joint kernel smoothness, equality of positive form and smooth spectra, and the sharp exponent in both rate sets. The original fields with first brackets must span everywhere. A finite family Z of smooth fields must complete the original fields to a spanning system, and each Z must commute with the density-corrected Laplacian. No DG08 or curvature bound is assumed.
* Both Lake targets passed (21,523 jobs). The whole-library check passed for 14,273 constants including 9,791 theorems. Next derive symmetry from preservation of the measure and infinitesimal rotations of the horizontal fields.

### A geometric symmetry criterion

* VectorStepSkew and VectorStepParts derive commutation with the density-corrected Laplacian from zero divergence and the pointwise condition that brackets with the horizontal fields act by a skew matrix. The matrix need not be chosen smoothly. `SmoothDensity.compact_rotations` in VectorStepRotation uses this criterion for the transverse family.
* `SmoothDensity.compact_bracket_rotations` in VectorBracketRotation takes the first brackets themselves as transverse fields, assuming step two, zero divergence of the original fields and the skew condition for their first brackets. VectorStepBracket proves the first brackets preserve the measure.
* Both Lake targets passed (21,533 jobs). The whole-library check passed for 14,291 constants including 9,799 theorems. Next investigate interior estimates at fixed scales using local distributional regularity.

### Interior bounds from local mass

* SubellipticFunctional and SubellipticSolutionSpace realize the homogeneous solutions on an open set as a closed subspace of L¹, with the equation imposed only on compact subsets. SubellipticMassControl and SubellipticMassPoint use uniform boundedness on averages to control point evaluation. SubellipticMassEvaluation upgrades this to smooth operator-valued dependence. `Subelliptic.Localizer.interior_jet` in SubellipticMassJet bounds derivatives of every order on each interior compact set by local L¹ mass.
* ParabolicParts, ParabolicIdentity and ParabolicLocalTest establish the formal adjoint identity by localization. `Parabolic.interior_mass` and `Parabolic.interior_gradient` give Euclidean caloric estimates on fixed open domains under bracket generation, without assuming positivity. Constants are uniform over solutions but can depend on both sets. The missing DG08 steps are comparison of local mass with a later point value and uniformity under shrinking scales.
* Both Lake targets passed (21,555 jobs). The whole-library check passed for 14,436 constants including 9,833 theorems. Next investigate the fundamental solution across time zero off the diagonal.

### The fundamental solution and off-diagonal flatness

* VectorRowTest, VectorHeatInitial and VectorMovingInitial prove differentiation of moving heat averages, uniform O(t) initial error for fixed smooth compact data and the Dirac trace on moving tests. VectorCausal bounds the L¹ mass on each finite time slab by its length. `VectorForm.fundamental` in VectorFundamental proves the distributional identity for the row extended by zero before time zero, including the negative sign with the project's adjoint convention.
* VectorBoundedProper proves that bounded fields and accessibility give a proper travel metric. VectorBoundedKernel and `Parabolic.bounded_pole` in ParabolicPole construct the smooth fundamental solution for bounded Euclidean systems with bracket rank. ParabolicOffPole proves smoothness of the zero extension away from the pole, including at the initial face. ParabolicPoleBound and `Parabolic.pole_flat` in ParabolicPoleFlat give O(tᵏ) for every derivative order and every k, uniformly for poles in a closed set and evaluation points in a disjoint compact set.
* Both Lake targets passed (21,577 jobs). The whole-library check passed for 14,625 constants including 9,858 theorems. Next use off-diagonal decay in a local maximum principle comparison.

### Harnack and horizontal derivatives on compact positive scale ranges

* VectorHeatCaloric and ParabolicMaximum through ParabolicEdgeSlab use bump data below a positive local solution, the classical comparison principle and off-diagonal flatness to control the mass on earlier slices by a later point value. Chaining gives any fixed positive delay. ParabolicFixedInterior combines this with interior regularity to control the horizontal derivatives. ParabolicFixedBracket removes global boundedness of the fields by extension.
* `VectorForm.Parabolic.positive_scales` in ParabolicPositiveScales gives one constant for every center and radius in any compact subset of X × (0,∞) for bracket-generating Euclidean systems. The compactness argument excludes radius zero. The open part of DG08 is uniformity as the radii shrink.
* Both Lake targets passed (21,607 jobs). The whole-library check passed for 14,935 constants including 9,890 theorems in 1,578 modules.

### Transferring a unit estimate between systems

* VectorScaledMap and VectorScaledPath prove that a smooth map sending each model field to a positive multiple of its target field pulls back the heat equation under quadratic time change and sends travel cylinders into the corresponding target cylinders. The dimensions may differ. VectorScaledInterior proves `model_interior` using one center and one radius of the source.
* VectorWeightedModel gives `weighted_model` and `weighted_transitive`. A weighted system with bracket rank at zero and field-preserving maps moving zero to every point has the full all-scale and heat kernel conclusions, with no DG08 hypothesis. The model theorem also allows higher-dimensional lifts.
* Both Lake targets passed (21,615 jobs), with the whole-library check covering 14,981 constants and 9,905 theorems in 1,582 modules. The separate serial trust-zero build and check passed through ParabolicPositiveScales.

### Weighted systems of step at most two

* VectorFreeTwo and VectorFreeRank construct a free model with one coordinate per generator and one signed area per unordered pair. The fields and brackets give the coordinate basis at zero. VectorFreeMoment through VectorFreeProjection construct the scaled projection at every target center for affine fields whose linear parts have pairwise zero products.
* VectorTwoWeights and VectorTwoAffine derive exactly this affine structure from degree one and weights in {1,2}. `VectorForm.weighted_two` (VectorWeightedTwo) proves the all-scale result for nonempty finite systems under these weights and bracket rank at zero. No DG08 or extra symmetry input is used.
* Both Lake targets passed (21,631 jobs), including the named audit. The check covered 15,095 constants and 9,951 theorems in 1,590 modules. The first successful serial leanchecker-paranoid replay covered the earlier 1,521-module snapshot. Next extend the lift beyond two weights.

### Finite bracket algebra for arbitrary weights

* VectorGradedWord, VectorGradedZero and VectorGradedTriangular prove that every bracket has order equal to its word length, is triangular and vanishes in coordinates below this order. In particular `Graded.vanishing` kills all words longer than the largest weight.
* VectorGradedBasis extracts an independent finite basis of bracket fields. VectorGradedEvaluation proves joint smoothness, scaling and triangularity for their linear combinations.
* Lake passed (21,641 jobs). The whole-library check covered 15,159 constants and 9,976 theorems in 1,595 modules. The independent serial trust-zero build and check also passed. Next integrate the finite bracket algebra to construct the lift.

### Proposition prop:homogeneous-LY at arbitrary bracket step

* [VectorWeightedAll](../../LiYau/VectorWeightedAll.lean) proves `VectorForm.weighted_all`. On a nonempty finite coordinate set the inputs are positive integer weights, degree one and bracket rank at zero. It gives the subunit metric, zero formal correction, `AllScales` and `Estimates`. These include the local estimate at every center and radius, zero-defect kernel Li–Yau, pointwise bounds on positive classical solutions and the smooth representative of every positive weak solution. This discharges both parts of the proposition without DG08.
* VectorGradedDegree through VectorGradedModel solve the triangular coefficient equation in the bracket basis and invert its endpoint by finite iteration. VectorGradedMixed through VectorGradedFormula identify this map with the differential in the field parameter of the time-one flow. VectorGradedNatural through VectorGradedMaps prove bracket naturality for maps without inverses, rank at the identity of the lifted fields and a scaled projection for every center and radius. The lifted operator is fixed, so the one-scale bound proved earlier suffices.
* Lake passed (21,673 jobs), the library audit checked 15,395 constants including 10,070 theorems in 1,611 modules and the independent serial trust-zero build and check also passed. The general smooth local theorem and compact short-time estimates still need uniformity for nonhomogeneous fields.

### Polynomial degeneracies in the manuscript

* VectorPowerShear, VectorShearRank and VectorShearScale prove exact repeated-bracket and scaling formulas for polynomial shears. [VectorGrushin](../../LiYau/VectorGrushin.lean) gives `grushin_all` for every k ≥ 0. [VectorMartinet](../../LiYau/VectorMartinet.lean) gives `martinet_all` for every k ≥ 1, including the flat Martinet system at k = 2.
* The full build passed (21,683 jobs). The whole-library check covered 15,498 constants including 10,117 theorems in 1,616 modules.

### Uniform regularity for smooth families

* VaryingFamily through VaryingIterate prove uniform gain with parameter choices that may depend arbitrarily on frequency. VaryingJet through VaryingResolve control the differentiated localization kernels, source and flux. VaryingFrequency through VaryingUniform prove uniform rapid Fourier decay for solutions with normalized local mass.
* VaryingInversion through VaryingHaar pass to every derivative order and remove the mass normalization. Pointwise bracket rank gives a quantitative bound uniform on products of compact parameter sets and compact interior sets. [VaryingParabolic](../../LiYau/VaryingParabolic.lean) proves `Varying.parabolic`, bounding every space-time derivative by local L¹ mass for smooth families of heat operators with Euclidean correction.
* Both Lake targets passed (21,735 jobs). The whole-library check covered 15,820 constants including 10,240 theorems in 1,642 modules. Next make the comparison argument uniform in the same parameters.

### Uniform comparison for smooth families

* [VaryingHarnack](../../LiYau/VaryingHarnack.lean) proves `Varying.harnack` for smooth families over compact parameter sets with bracket rank only at the given center. On a fixed neighborhood and a closed interval of strictly positive delays the same smaller neighborhood and constant work for every parameter, controlling both the earlier value and its horizontal derivatives by the later value.
* The proof combines a uniform diagonal lower bound, off-diagonal flatness, the maximum principle, iteration over short delays and the uniform derivative theorem. A simultaneous smooth cutoff and exterior frame remove global rank and boundedness assumptions. Both Lake targets passed (21,761 jobs), with 15,959 constants including 10,274 theorems checked in 1,655 modules.
* The radius is still fixed in Euclidean coordinates. Next prove uniform short-time accessibility and transport this comparison through scaled maps.

### Uniform short paths

* [VaryingChow](../../LiYau/VaryingChow.lean) proves `Varying.chow`. For a smooth family over compact parameters in a finite dimensional normed space, bracket rank at the center gives a common neighborhood reachable from the center in any prescribed positive time. The parameter stays fixed along each path. The proof uses the smooth ODE theorem, maximal reachable slices with starting point and parameter variables, and openness of their endpoint map.
* Both Lake targets passed (21,775 jobs), with 16,031 constants including 10,286 theorems checked in 1,662 modules. Next transport the estimates through local maps that intertwine scaled generators.

### Shrinking cylinders

* [VaryingCriterion](../../LiYau/VaryingCriterion.lean) proves `Varying.criterion` and `Varying.comparison`. A fixed-domain comparison transfers to `InteriorAt` through local scaled maps over a compact parameter set. Paths of the cutoff system project with controlled speed, so no additional ball inclusion assumption is required. The maps need no inverse.
* Both Lake targets passed (21,785 jobs), with 16,093 constants including 10,310 theorems in 1,667 modules. Next allow arbitrary smooth drift in the family comparison, and construct such maps for step two.

### Smooth drift

* [VaryingSmoothDrift](../../LiYau/VaryingSmoothDrift.lean) proves `Varying.smooth_comparison` and `Varying.interior_at` for smooth families with arbitrary smooth horizontal drift. Adding a real coordinate and a vertical field gives the required divergence without changing the operator on functions pulled back by projection. Bracket rank is preserved on the zero section.
* Both Lake targets passed (21,795 jobs). The check covered 16,143 constants including 10,335 theorems in 1,672 modules. Next specialize to a single limiting operator and construct the step-two family.

### Step-two interior theorem

* [VaryingLimit](../../LiYau/VaryingLimit.lean) reduces the scale-uniform estimate to bracket rank of one limiting operator. [VaryingStepTwo](../../LiYau/VaryingStepTwo.lean) proves `Varying.step_two` at each Euclidean point where the fields and first brackets span, allowing arbitrary smooth horizontal drift. No rank constancy, global bounds or symmetry assumption is needed.
* The projection sends (z,w) to y + a Σ zᵢVᵢ(y) + a²w. The lifted fields use smooth directional difference quotients. Extra fields project to zero and recover the original directions in the second factor at a = 0. First brackets give the remaining directions there.
* Both Lake targets passed (21,809 jobs), with 16,250 constants including 10,375 theorems checked in 1,679 modules. Next transfer through volume charts.

### Step-two manifolds

* [VectorStepChart](../../LiYau/VectorStepChart.lean) and [VectorStepInterior](../../LiYau/VectorStepInterior.lean) prove `SmoothDensity.step_interior` at each step-two point of a bracket-generating manifold, via volume charts and bounded extensions.
* [VectorStepAll](../../LiYau/VectorStepAll.lean) proves `SmoothDensity.local_step_two` and `SmoothDensity.compact_step_two_all`. On a connected boundaryless manifold with smooth positive density where the fields and first brackets span at every point, the local proposition holds. On a compact such manifold the kernel is jointly smooth, the all-time zero-defect estimates hold for the kernel, positive classical solutions and representatives of positive weak solutions, and the optimal gradient decay exponent equals the first positive eigenvalue. No transverse symmetries or supplied DG estimates are needed.
* Both Lake targets passed (21,815 jobs), with 16,261 constants including 10,382 theorems checked in 1,682 modules. Higher bracket lengths still require an additional argument.

### Individual orders

* [VectorDGConverse](../../LiYau/VectorDGConverse.lean) gives `dg_orders_iff` for proper accessible systems with the stated topological hypotheses by uniformizing over the compact closure of the centers. [VectorStepOrders](../../LiYau/VectorStepOrders.lean) proves `euclidean_step_orders`, the DG08 conclusion for every step-two system, and `step_orders` for any smooth horizontal drift.
* Both Lake targets passed (21,819 jobs), with 16,280 constants including 10,391 theorems in 1,684 modules. The general smooth higher-step case remains.

### Reduction for arbitrary bracket lengths

* [VaryingApproximate](../../LiYau/VaryingApproximate.lean) proves `Varying.approximate`. Choose words of lengths at most n spanning at the target point. A bracket-generating model at zero suffices if its smooth projection intertwines the fields up to a smooth error times the radius to the nth power. Adding a vertical coordinate in the target vector space corrects the error exactly. The scaled bracket identity supplies auxiliary fields projecting to zero. Together with the original lifted words they span all vertical directions.
* [VaryingOrders](../../LiYau/VaryingOrders.lean) proves `Varying.dg_of_approximation`. This is a sufficient geometric condition for DG08. Constructing the approximations in general is still open. Both Lake targets passed (21,837 jobs), with 16,376 constants including 10,426 theorems in 1,693 modules.

### Finite derivative criterion

* [VaryingDivision](../../LiYau/VaryingDivision.lean) proves smooth parameter-dependent division by a power of the radius via integration. [VaryingTaylor](../../LiYau/VaryingTaylor.lean) constructs the required remainder from vanishing derivatives of orders below n.
* [VaryingJetCriterion](../../LiYau/VaryingJetCriterion.lean) proves `Varying.finite_jets` for one spanning family and `Varying.dg_of_jets` for the general Euclidean input. Both Lake targets passed (21,843 jobs). The whole-library check covered 16,398 constants including 10,435 theorems in 1,696 modules.

### Euclidean step three

* [VaryingQuadratic](../../LiYau/VaryingQuadratic.lean) specializes the quadratic projection of [VectorFreeProjection](../../LiYau/VectorFreeProjection.lean) using the differential of each field at the center. [VaryingCubic](../../LiYau/VaryingCubic.lean) verifies that the first three Taylor coefficients of the intertwining error vanish.
* `Varying.step_three` proves `InteriorAt V A x` for smooth Euclidean fields indexed by a finite linearly ordered type, arbitrary smooth horizontal drift and a finite spanning family of words of length at most three at x. This is a pointwise geometric hypothesis. No constancy of rank is needed.
* Both Lake targets passed (21,847 jobs), with 16,421 constants including 10,441 theorems in 1,698 modules.

## Handoff for the four-hour run of 13 December 2026

The run started from `cbc1db4` on `codex/compact-spectral-gap`. The top of this file and the manuscript table in README summarize the current results. Earlier entries record intermediate reductions.

**Verification.** `LEAN_NUM_THREADS=1 lake build LiYau LiYau.Axioms` passed all 21,847 jobs. The named audit reported three declarations using no axioms and 4,317 using only `propext`, `Classical.choice` and `Quot.sound`. `lake env lean tools/CheckAxioms.lean` passed for all 16,421 constants, including 10,441 theorems, in the 1,698 modules imported through the library root. The two existing linter warnings are in FormExteriorHeat and ContinuousPositive. A separate serial compilation with `--trust=0` and asynchronous elaboration disabled also passed the whole-library check. A full single-worker `leanchecker-paranoid` replay followed by incremental replays covered every module under LiYau. The earlier parallel replay attempts exceeded the worker memory budget. No build products or logs are included in Git.

**Next steps.**

1. Generalize the chart transfer in [VectorStepChart](../../LiYau/VectorStepChart.lean) and [VectorStepInterior](../../LiYau/VectorStepInterior.lean) from first brackets to an arbitrary spanning list with length bound three. Use `DensityChart.word` and `Word.locality` to transport each word. This would connect `Varying.step_three` to the local and compact results in [VectorStepAll](../../LiYau/VectorStepAll.lean).
2. For unrestricted step, prove the hypothesis of `Varying.dg_of_jets` in [VaryingJetCriterion](../../LiYau/VaryingJetCriterion.lean). Construct a finite-dimensional model and a family of projections for each n, with `iteratedDeriv k (errorTerm U V ψ i q) 0 = 0` for every k < n. The quadratic projection supplies a worked example at n = 3. A candidate for the general construction is a truncated free nilpotent model with iterated-integral coordinates. Its construction and the required derivative identities remain unproved.
3. Independently, Theorem E still needs the passage from polynomial upper volume growth to global doubling on connected Lie groups.

## 13 December 2026 run starting 18:29 UTC

* [VectorFiniteStep](../../LiYau/VectorFiniteStep.lean) defines `StepAtMost` and transports the length bound under volume coordinates and local extensions. [VectorThreeInterior](../../LiYau/VectorThreeInterior.lean) transfers the cubic estimate. [VectorThreeAll](../../LiYau/VectorThreeAll.lean) proves `SmoothDensity.local_step_three` and `SmoothDensity.compact_step_three_all` with no auxiliary symmetries or supplied DG input.
* Both Lake targets passed (21,853 jobs). The whole-library check covered 16,436 constants including 10,451 theorems in 1,701 modules. Next construct the general approximation using a graded model of iterated integrals.

### General bracket length

* [SignatureAxis](../../LiYau/SignatureAxis.lean) encodes words through length N by triangular fields. [SignatureModel](../../LiYau/SignatureModel.lean) applies the homogeneous graded construction to obtain a model of full bracket rank projecting to these fields. No full rank assumption is needed on the entire tensor space.
* [SignaturePolynomial](../../LiYau/SignaturePolynomial.lean) differentiates the word expansion. [SignatureRaise](../../LiYau/SignatureRaise.lean) gains one order in the radius when horizontal derivatives vanish to the next order. The proof divides smoothly, proves the leading term constant by full bracket rank, and uses the identity at the center.
* [SignatureInduction](../../LiYau/SignatureInduction.lean) proves by simultaneous induction over smooth functions that substitution in the projected coordinates agrees to the truncation order with the word expansion. [SignatureInterior](../../LiYau/SignatureInterior.lean) proves `Signature.interior` at each bracket-generating point for arbitrary smooth horizontal drift, `Signature.orders` for global bracket generation and the exact `Signature.dg08` theorem. This discharges the Euclidean input at arbitrary bracket length.
* Both Lake targets passed (21,879 jobs). The whole-library check covered 16,582 constants including 10,527 theorems in 1,714 modules.

### Unrestricted manifold theorem

* [VectorHormanderAll](../../LiYau/VectorHormanderAll.lean) applies `Signature.dg08` in volume charts. `VectorForm.SmoothDensity.local_hormander` gives the local estimate and uniform backward comparisons on compact subsets. `compact_hormander` proves both parts of `thm:compact-LY`, including optimality in both spectra of admissible gradient decay rates. It takes a smooth positive density and bracket generation on a nontrivial compact connected smooth manifold without boundary.
* Both Lake targets built and the axiom audit checked 16,584 constants including 10,529 theorems in 1,715 modules. The outstanding group implication is global doubling from `FormData.IsDirichlet.PolynomialGrowth` alone.

### Polynomial growth and the modular character

* [GroupPolynomialHaar](../../LiYau/GroupPolynomialHaar.lean) proves `PolynomialGrowth.unimodular` for proper left-invariant group metrics. The preimage of a unit ball under right translation grows by a power of the modular character, while its enclosing ball has radius linear in the exponent.
* [LiePolynomialHaar](../../LiYau/LiePolynomialHaar.lean) proves `Hormander.polynomial_haar` in the control metric. This supplies the unimodularity step cited in the proof of Theorem E(b), including vanishing of every Haar divergence correction. Global doubling remains open. Both targets built and 16,588 constants passed the axiom audit.

### Conjugation and packing

* [OperatorExpIntertwine](../../LiYau/OperatorExpIntertwine.lean) gives a uniform bound on a conjugated generator when the original generator is small and the conjugated exponential lies near the identity. Its proof differentiates a curve with equal endpoint values and uses the mean value bound.
* [GroupConjugateGrowth](../../LiYau/GroupConjugateGrowth.lean) packs separated points on a conjugated short arc to bound the norm of the conjugate by a polynomial in distance. [LieAdPolynomial](../../LiYau/LieAdPolynomial.lean) specializes this to `Horizontal.polynomial_bracket`. Both targets built and 16,610 constants passed the axiom audit. The next step is bounding Ad itself, including central components.

### Polynomial growth controls Ad

* [LieAdNaturality](../../LiYau/LieAdNaturality.lean) proves equivariance of the infinitesimal adjoint map. [LieAdQuotient](../../LiYau/LieAdQuotient.lean) gives polynomial bounds modulo its kernel. [LieAdCentral](../../LiYau/LieAdCentral.lean) controls every bracket by the product of the quotient norms using a linear section.
* [LieAdTravel](../../LiYau/LieAdTravel.lean) bounds the speed of Ad on subunit arcs and integrates along finite travels. [LieAdBound](../../LiYau/LieAdBound.lean) proves `Horizontal.Hormander.polynomial_ad` with no assumption on the centre. Both targets built and 16,654 constants including 10,579 theorems passed the axiom audit. Global doubling is still to be deduced.

### Invariant filtration from polynomial growth

* [GrowthRatio](../../LiYau/GrowthRatio.lean) chooses a translate whose orbit norm on a prescribed ball is bounded by a fixed multiple of its central value. [GrowthOrbit](../../LiYau/GrowthOrbit.lean) normalizes these translates and takes a converging subsequence on the quotient unit sphere. Every proper invariant subspace therefore has a strictly larger invariant subspace with bounded orbits modulo the first one.
* [GrowthFlag](../../LiYau/GrowthFlag.lean) and [LieAdFlag](../../LiYau/LieAdFlag.lean) give `Hormander.polynomial_flag`. The construction exhausts the Lie algebra in at most its dimension. Both Lake targets built and 16,688 constants passed the axiom audit. The next step is to identify the ideal acting trivially on these quotients and control the remaining action.

### A nilpotent ideal and compact quotient action

* [LieAdIdeal](../../LiYau/LieAdIdeal.lean) defines `lowering I X` as the directions whose infinitesimal action lowers every level. This subspace is Ad-invariant and an ideal. [LieAdCompactQuotient](../../LiYau/LieAdCompactQuotient.lean) bounds the remaining quotient orbits by testing each block and applying compactness of the quotient unit sphere.
* [LieAdStructure](../../LiYau/LieAdStructure.lean) proves `Hormander.polynomial_structure`. The quotient action has compact closure in the operator space, and all products of dim E infinitesimal actions from the ideal vanish. This does not assert compactness of a quotient Lie group. Both targets built and the audit checked 16,739 constants including 10,641 theorems. The remaining geometric goal is an all-scale covering bound for the control balls.

### Groups with uniformly bounded adjoint action

* [BalancedMixed](../../LiYau/BalancedMixed.lean) and [BalancedReflection](../../LiYau/BalancedReflection.lean) bound the mixed remainder for the local product x z⁻¹ y. The squared Euclidean chart norm then gives a strict midpoint improvement. [LieBalancedChart](../../LiYau/LieBalancedChart.lean) also proves local openness of squaring.
* [BalancedNeighborhood](../../LiYau/BalancedNeighborhood.lean) makes the cost conjugation invariant under equicontinuity. [BalancedWord](../../LiYau/BalancedWord.lean) minimizes total cost at fixed product and number of factors. Replacing adjacent unequal factors by their common square root forces minimizers to be constant words. [BalancedCover](../../LiYau/BalancedCover.lean) uses a finite net of roots to cover the doubled ball at large scales.
* [LieBoundedAd](../../LiYau/LieBoundedAd.lean) proves `Hormander.uniform_doubling`, `bounded_ad_doubling`, `bounded_ad_estimates` and `bounded_ad_gradient`. These give global doubling and the zero-defect estimates if Ad is uniformly bounded. For general polynomial growth the bounded action on the quotient by `lowering` still has to be combined with the nilpotent directions.
* Both Lake targets built and 16,832 constants including 10,707 theorems passed the axiom audit. The independent single-threaded kernel replay through `f068801` exited successfully.

### Rotations and the common filtration

* [RotationJordan](../../LiYau/RotationJordan.lean) transfers the Jordan–Chevalley decomposition to continuous endomorphisms. [RotationBounded](../../LiYau/RotationBounded.lean) and [RotationUniform](../../LiYau/RotationUniform.lean) lift boundedness from the quotient actions by semisimple invariant complements. [RotationLower](../../LiYau/RotationLower.lean) shows that the nilpotent part acts trivially on each successive quotient.
* [LieRotation](../../LiYau/LieRotation.lean) gives `Hormander.polynomial_rotation` under the one-sided polynomial growth bound. Both targets built and 16,894 constants including 10,746 theorems passed. The next step is compatibility with brackets.
* At `2daab77` the separate rebuild of all sources with `--trust=0 -DElab.async=false` and the separate replay of the added modules both finished successfully. The source rebuild used its own output directory and checked 16,741 constants, including 10,618 theorems with asynchronous elaboration disabled.

### Compatibility of the rotations

* [JordanHom](../../LiYau/JordanHom.lean) and [JordanDerivation](../../LiYau/JordanDerivation.lean) prove that semisimple components respect intertwiners and derivations. [LieRotationDerivation](../../LiYau/LieRotationDerivation.lean) gives `rotation_centralizes` on every generalized zero direction of the generator. The next algebraic step is splitting a solvable group into a Cartan subalgebra and the lowering ideal.
* Both Lake targets built and 16,925 constants including 10,769 theorems passed the axiom audit.

### Solvable groups

* [LieSolvableQuotient](../../LiYau/LieSolvableQuotient.lean) uses bounded quotient orbits to descend the derived series and prove that every bracket belongs to the lowering ideal. [LieCartan](../../LiYau/LieCartan.lean) proves `solvable_supplement` via an Engel subalgebra and the kernel/range decomposition of one adjoint operator. Both targets built and 16,949 constants passed the axiom audit.
* Next combine commuting rotations along this supplement and prove nilpotence for the modified bracket. The non-solvable compact quotient case is separate.

### Construction of the solvable nilshadow

* [RotationAssemble](../../LiYau/RotationAssemble.lean) projects along the lowering ideal and combines the commuting rotations of a Cartan basis. Their exponentials are jointly bounded. [RotationJacobi](../../LiYau/RotationJacobi.lean) verifies Jacobi and a common nilpotence bound for the modified bracket.
* [LieNilshadow](../../LiYau/LieNilshadow.lean) proves `Hormander.polynomial_nilshadow` on solvable groups. The modified bracket is skew, satisfies Jacobi and all products of dim E + 1 adjoint operators vanish. Both targets built and 17,009 constants including 10,818 theorems passed the axiom audit.
* The next geometric step is a control-ball covering using the descending series of this new bracket. The old nilpotent theorem cannot be applied directly because the original multiplication still carries the rotations.

### Rescaling the auxiliary bracket

* [BlowTower](../../LiYau/BlowTower.lean), [BlowScale](../../LiYau/BlowScale.lean) and [BlowLimit](../../LiYau/BlowLimit.lean) construct the limiting bracket on the model space from a nilpotent auxiliary bracket. [BlowBound](../../LiYau/BlowBound.lean) controls every bounded operator preserving its descending series in the rescaled coordinates.
* [BlowCriterion](../../LiYau/BlowCriterion.lean) proves `Horizontal.Blow.criterion` allowing arbitrary oscillation in a bounded rotation group preserving this series. [BlowCover](../../LiYau/BlowCover.lean) gives `Atlas.volume` from the charts, lifting paths with uniformly bounded frame distortion. Both targets built and the audit checked 17,205 constants including 10,896 theorems. Next construct the charts by combining families of words from the ideal and from the Cartan supplement.

### Unrestricted directions at linear travel cost

* `Horizontal.Blow.line_cost` bounds travel time by a uniform multiple of |t|+1 for any line in a bounded set of Lie algebra directions, using a translated smooth test and chaining. The arc itself need not be horizontal.
* `Rotation.Derivation.automorphism` integrates infinitesimal derivations. `Modification.ideal_exp` and `cartan_exp` compare the original adjoint flow with the modified flow on the ideal and along the Cartan directions respectively.
* Both Lake targets and the axiom checker passed. The independent trust-zero rebuild and incremental kernel replay also passed through the previous chart criterion. Next, combine the two transport laws at reciprocal radius.

### Two compatible transport laws

* `Blow.drift_scale` intertwines the exponential of the modified bracket with the scaled operator. `Blow.ideal_arc` works in a chosen frame on the ideal. `Blow.cartan_arc` shifts every frame by a known amount, including the inverse identity needed for conjugation.
* Both Lake targets and the axiom checker passed. Next, close words under products and conjugation.

### Rotating products and conjugation

* `Word.mul` and `Word.conjugate` propagate travel bounds and derivatives in a frame depending on the scale. `word_line` realizes a rank-one derivative starting from any bounded family of directions. `cheap_line` provides long conjugating arcs at linear cost.
* Both Lake targets and the axiom checker passed. The next step is to realize the full limiting frame by combining ideal and Cartan words.

### Generating derivatives in two parts

* `ideal_first`, `cartan_first`, `ideal_drift`, `cartan_drift` and `cross_drift` give two additive classes of derivatives. The cross action starts the ideal word in a shifted frame so conjugating by a Cartan arc returns to the desired frame.
* Both Lake targets and the axiom checker passed. It remains to span every limiting layer and assemble a single full-rank chart.

### A full rank chart from the modified bracket

* `mixed_action` uses Jacobi to control mixed brackets by moving the ideal input to the innermost position. `mixed_generates` proves that the two attainable subspaces span the whole model. `reach_full` decomposes the identity and `atlas` realizes it as a product of two words with bounded oscillatory frame.
* Both Lake targets and the axiom checker passed. Apply the chart to the polynomial-growth flag in the solvable case.

### Theorem E(b) for connected Lie groups with solvable Lie algebra

* `Horizontal.Hormander.solvable_doubling` derives all-scale volume doubling from the polynomial upper bound alone, via the adjoint flag, nilshadow and rotating charts. `solvable_iff` proves both equivalences, `solvable_estimates` supplies common constants for the kernel, positive weak and classical solutions, and `solvable_gradient` gives a time-independent gradient constant.
* Both Lake targets and the axiom checker passed (17,476 declarations including 11,014 theorems across 1,792 audited modules). The outstanding general case is polynomial growth with non-solvable Lie algebra and unbounded adjoint image. The compact quotient above the lowering ideal may then have a noncommuting semisimple part.

### Compact actions for the non-solvable quotient

* `Levi.fixed` minimizes the maximum of a Euclidean norm over a compact operator family. `Bounded.reduce` obtains an infinitesimally fixed representative of an invariant coset. `Bounded.hom` passes the bound to spaces of linear maps, hence also bilinear maps.
* Both Lake targets and the axiom checker passed. Independent trust-zero rebuilding and incremental kernel replay passed through `c9ceb0b`. Next, prove the first and second Whitehead lemmas in this setting to split abelian extensions.

### Vanishing of first and second cohomology

* `Levi.first` proves that every linear cocycle for a bounded representation of a perfect algebra with bounded adjoint action is an orbit map. `Levi.second` obtains an invariant representative of a two-cocycle and applies the first lemma to a trivial-coefficient dual action.
* Both Lake targets and the axiom checker passed. Apply `Levi.second` successively to the abelian layers in the lowering ideal.

### Invariant subquotients

* `Levi.slice` produces a concrete linear model of a subquotient. `Block.slice` transports boundedness of the quotient orbits to a uniform bound on the model. `Block.restrict` handles intersection with an invariant ideal and `Block.comp` permits reindexing along a lift.
* Both Lake targets and the axiom checker passed. Use these models for successive corrections of a linear lift.

### Correcting lifts

* `Levi.lift_rep` gives the representation on one abelian layer. `fault_two` proves that the bracket defect is an alternating two-cocycle. `improve` corrects one layer using `second`. `split` iterates the correction to obtain an exact bracket-preserving lift.
* Both Lake targets and the axiom checker passed. Next, isolate the perfect quotient modulo the center and bound the action of its lift.

### A Levi section without a solvability assumption

* `Levi.perfect_quotient` isolates the perfect part of a bounded adjoint quotient by an invariant projection. `Levi.Flag.section_exists` splits it through the filtration of the lowering ideal. `Horizontal.levi_section` applies this result to the flag supplied by `Hormander.polynomial_flag`. The kernel of the quotient map brackets into the lowering ideal.
* Both Lake targets and the axiom checker passed. The next step is to bound the action of the section on the whole algebra, using the first Whitehead lemma.

### Uniformly bounded Levi action

* `Levi.correct` uses the first Whitehead lemma to split one extension of bounded modules. `bounded_of_flag` inducts up a finite flag. `Levi.Section.bounded` bounds all products of exponentials of lifted compact directions on the whole model.
* Both Lake targets and the axiom checker passed. Next, separate the centralizing Cartan directions in the kernel of the quotient map, and handle products of compact directions in the metric covering argument.

### An ambient subgroup for the lifted compact directions

* `Levi.invariant_form` obtains a uniformly positive bilinear form preserved by every word. `pull_bound` bounds all transformations preserving the form. `pull_square` and `stabilizer_square` show that sufficiently small square roots stay in the stabilizer.
* Both Lake targets and the axiom checker passed. The independent trust-zero build and incremental kernel replay passed through `7069cef`. Next, apply the balanced word argument inside this closed subgroup.

### Covering the rotational part

* `Balanced.subgroup_net` proves a covering bound at each fixed fraction of word length in a subgroup with uniform conjugation control and local square roots. `ControlDistance.rotation_net` gives such a subgroup containing every line whose adjoint action is an exponential of the bounded family. No assertion that the subgroup itself is compact is needed.
* Both Lake targets and the axiom checker passed. Next, combine this net with a covering bound for the normal directions.

### Combining two covering estimates

* `Balanced.separate_product` separates short steps into normal factors and balanced factors. `transfer` controls distortion under right multiplication by a bounded-adjoint subgroup. `product_volume` combines the two nets into large-radius Haar volume doubling.
* Both Lake targets and the axiom checker passed. To apply this reduction, construct a nilpotent model for the kernel of the perfect quotient and charts that cover its words.

### Nilpotent model beyond solvable groups

* `Levi.central_cartan` finds a Cartan supplement inside the centralizer of the lifted perfect part. `Levi.model` uses the radical bracket and sets the compact directions central. `Levi.normal_shadow` produces commuting bounded rotations and a nilpotent model, with the rotations zero on lifted compact directions.
* Both Lake targets and the axiom checker passed after strengthening the result to kill the full complement. Next, adapt the word construction to brackets agreeing only on the radical and centralizing directions.

### Restricting bracket agreement

* `Rotation.Compatible` allows an auxiliary bracket agreeing with the actual adjoint derivative on the Cartan directions and on pairs of ideal vectors. Both exponential transport proofs now use only those agreements. The full solvable chart specializes via `Compatible.plain`.
* Both Lake targets and the axiom checker passed, including the previous solvable results. Next, realize a frame modulo the lifted compact directions.

### Rank in the normal directions

* `projected` and `projected_scale` identify the scaling on the quotient. `central_frame` proves generation modulo the central complement. `normal_family` realizes the corresponding derivatives by real words of linear cost, with values in the radical after left translation.
* Both Lake targets and the axiom checker passed. The next step is a quantitative local inversion for paths with velocity in the radical.

### Uniformly controlled transverse completion

* `rotated_operator` separates the linear estimate from the map realizing it. `leaves` supplies chart bounds after adding a transverse linear operator. The original word derivative maps into the radical, and the added term takes values in the lifted complement.
* Both Lake targets and the axiom checker passed. Use this completion for local inversion along the radical.

### Local inversion and path continuation on the normal slice

* `Blow.short` constructs short coordinate words with prescribed differential. `Leaf.extend` completes each local radical map with transverse coordinates. `Horizontal.continue_slice` and `Blow.Leaf.path` show that the transverse coordinate stays fixed along a path tangent to the radical, and give a quantitative endpoint bound.
* Both Lake targets and the axiom checker passed. Next, compare two scales on this fixed slice and bound coverings of normal words.

### A uniform net for normal words

* `Leaves.compare` compares lifted parameters at two scales on a fixed transverse slice. `Leaves.word` lifts an arbitrary product of unit-speed radical paths. `Leaves.net` yields the covering bound at each fixed fraction of word length by compactness in the model space.
* Both Lake targets and the axiom checker passed. Next, combine local factorization with the two covering bounds, then apply the result to the polynomial-growth flag.

### General connected Lie groups — combining the two covers

* `Levi.CompactType.center` and `Levi.Section.ker` characterize the radical by bracketing into the lowering ideal. `Horizontal.Blow.radical_stable` gives invariance under the full adjoint action. `Blow.radical_net` applies the normal charts to this ideal.
* `Blow.steps_of_chart` and `Blow.small` factor short steps using the local inverse theorem. `Blow.section_volume` combines the covers to bound the ratio of Haar volumes at radii 2R and R for all sufficiently large R, assuming just the adjoint flag, Levi section, control metric and ball intersection.
* Both Lake targets and CheckAxioms passed (11,463 theorems). Next discharge the flag and section and combine with local doubling in `Horizontal.Hormander.polynomial_doubling`.

### Theorem E(b) and polynomial gradient estimate

* [LiePolynomial](../../LiYau/LiePolynomial.lean) proves `Horizontal.Hormander.polynomial_doubling` from the one-sided polynomial upper bound in the generated subunit metric. This uses the adjoint flag, Levi section and `Blow.section_volume` with local doubling. No solvability, preassigned volume exponent at infinity, or lower power bound is assumed.
* `polynomial_estimates` gives zero-defect kernel, weak and pointwise smooth inequalities, `polynomial_iff` the kernel and weak equivalences, and `polynomial_gradient` the time-uniform first-power gradient estimate. Both targets and CheckAxioms passed (11,469 theorems). Next check the converse assuming only the pointwise inequality for positive smooth solutions.

### Smooth Haar density for arbitrary real Lie groups

* [HaarJacobian](../../LiYau/HaarJacobian.lean) constructs the density from the determinant of left translation back to an anchor in the chart. The chain rule proves invariance. [HaarTranslation](../../LiYau/HaarTranslation.lean) proves local change of variables, and [HaarAverage](../../LiYau/HaarAverage.lean) uses two orders of integration, including the right translation factor for nonunimodular groups.
* [HaarSmooth](../../LiYau/HaarSmooth.lean) proves `HaarChart.smooth` for left Haar measure, supplying `VectorForm.SmoothDensity`. Both Lake targets and CheckAxioms passed. Through `8e96ae9` incremental trust-zero compilation and kernel replay also passed. Next connect the Lie group fields to `VectorForm.WeakRegular`.

### Invariant kernel regularity

* [LieInvariantRank](../../LiYau/LieInvariantRank.lean) transfers Lie algebra generation to bracket rank of the invariant fields at every point. [LieInvariantKernel](../../LiYau/LieInvariantKernel.lean) identifies their formal adjoints from the Haar divergence.
* `Horizontal.Hormander.weak_regular` supplies joint smooth representatives on nontrivial connected groups. `smooth_kernel` and `kernel_solution` apply on every connected group, using the semigroup identity separately on a singleton. Both Lake targets and CheckAxioms passed. Next prove the same-constant equivalence `Hormander.smooth_iff`.

### Lie group characterization and smooth solutions

* [LieSmoothEstimate](../../LiYau/LieSmoothEstimate.lean) proves `Horizontal.Hormander.kernel_of_smooth` by testing on each positive kernel section. [LieSmoothIff](../../LiYau/LieSmoothIff.lean) identifies smooth and kernel estimates with the same constants for arbitrary nonnegative defect.
* [LieCharacterization](../../LiYau/LieCharacterization.lean) proves `Hormander.characterization` and `smooth_polynomial_iff`. Each of the three zero-defect estimates is equivalent to polynomial upper growth, even allowing any positive time coefficient for necessity. A common coefficient at least one suffices. `smooth_entropy` includes the squared entropy obstruction. This completes the Lie group theorem and, with `polynomial_gradient`, the general H.-Q. Li estimate.
* Both Lake targets and CheckAxioms passed (11,517 theorems). Next audit the local weak formulation for arbitrary open rectangles, including the smooth representative used by the local Hörmander result.

### Local weak solutions in volume coordinates

* `VectorForm.weak_distributional_on` and `DensityChart.equation_on` now work on any open spatial patch. The previous statements on the full strip follow by specialization. `VectorForm.open_glue` pastes local smooth representatives using a countable subcover and equality of continuous versions.
* Lake rebuilt the downstream modules and both targets, and CheckAxioms passed (11,523 theorems). Independent trust-zero and incremental kernel replay passed through `dd60056`. Next apply these results on arbitrary time intervals in `SmoothDensity.caloric_on`.

### Local weak solutions and complete Hörmander kernels

* `VectorForm.SmoothDensity.caloric_on` gives a smooth representative on an open rectangle with bracket rank on its spatial patch. The representative agrees almost everywhere for the product measure and is unique among continuous versions. `Caloric.regular` verifies form regularity under Lipschitz cutoffs.
* [VectorOpenHormander](../../LiYau/VectorOpenHormander.lean) proves `local_weak_hormander` under global bracket generation. It includes strict pointwise positivity, comparison along horizontal curves and uniform interior estimates for the representative of an integrated weak solution. `complete_smooth_kernel` gives joint smoothness on complete spaces.
* Both Lake targets and CheckAxioms passed (11,560 theorems). Next identify the book form domain using matching boundary traces.

### Trace characterization of the Euclidean book

* [BookWeakCut](../../LiYau/BookWeakCut.lean) proves approximation of Euclidean weak gradients by compact smooth pairs. [BookTraceJoin](../../LiYau/BookTraceJoin.lean) unfolds matching pages and cancels their boundary terms. [BookMatchingDomain](../../LiYau/BookMatchingDomain.lean) reconstructs the closed graph element by lifting the unfolded functions through page views.
* [BookTraceCore](../../LiYau/BookTraceCore.lean) proves the half-space Green identity and a trace bound on Lipschitz functions by slicing. [BookTraceDomain](../../LiYau/BookTraceDomain.lean) proves `Book.matching_iff` and `form_domain_iff` for every nonzero page count, including one-dimensional pages. [BookTraceUnique](../../LiYau/BookTraceUnique.lean) constructs the bounded linear operator `traceL` of norm at most one with common, unique L² trace in the integration-by-parts sense.
* Both Lake targets and CheckAxioms passed (11,729 theorems). Independent trust-zero compilation and incremental replay passed through `3f6f2ec`. Next derive the Kirchhoff operator description in the paragraph preceding `prop:euclidean-books`.

### Euclidean L² regularity for the book operator

* [BookShiftDerivative](../../LiYau/BookShiftDerivative.lean) proves strong differentiability of translations in L² for the closed Sobolev graph. [BookShiftGraph](../../LiYau/BookShiftGraph.lean) estimates translated gradient differences by testing the energy equation against a second difference.
* [BookWeakPairing](../../LiYau/BookWeakPairing.lean) proves `Book.Sobolev.EnergyEquation.second` by weak compactness. Every directional derivative has a weak L² gradient bounded by the norm of the right-hand side times the direction length.
* Both Lake targets and CheckAxioms passed (11,762 theorems). Independent trust-zero and incremental replay passed through `c7f3132`. Next unfold the operator equation on a book and apply the estimate.

### Kirchhoff operator on Euclidean books

* [BookBoundaryDense](../../LiYau/BookBoundaryDense.lean) extends Green's identity to two Sobolev functions. [BookBoundaryUnfold](../../LiYau/BookBoundaryUnfold.lean) obtains Euclidean energy equations by reflecting the other pages with the matrix R. In particular `page_regular` supplies L² weak gradients and traces for each directional derivative.
* [BookBoundaryAxes](../../LiYau/BookBoundaryAxes.lean) identifies `outgoing` with the trace of the derivative in the direction of increasing page height. [BookBoundaryBalance](../../LiYau/BookBoundaryBalance.lean) tests first in the page interior and then against common boundary values. [BookKirchhoff](../../LiYau/BookKirchhoff.lean) proves `Book.Boundary.kirchhoff_iff` and `domain_iff`. The form operator is minus the page Laplacian, with the sum of outgoing traces zero in L². No second-derivative hypothesis is used in the necessity proof.
* Both Lake targets and CheckAxioms passed (11,846 theorems). Next prove that the open-page weak derivative definition `PageSobolev` alone yields an L² trace.

### Traces without prior boundary data

* [BookEdgeLimit](../../LiYau/BookEdgeLimit.lean) pairs a test with its reflection to control the derivative of a cutoff in a shrinking boundary layer. [BookPageExtension](../../LiYau/BookPageExtension.lean) proves even extension, uniqueness of the weak gradient and existence, uniqueness and the norm bound of the L² trace from `PageSobolev` alone. `Book.pagewise_iff` now states the graph criterion directly with the derived traces.
* Both Lake targets and CheckAxioms passed (11,874 theorems). Independent trust-zero and incremental replay passed through `d843078`. Next identify the trace as the L² limit of the slices.

### Height sections of a Sobolev page

* [BookBoundaryContinuity](../../LiYau/BookBoundaryContinuity.lean) gives continuous dependence on the pair of value and gradient. [BookBoundarySlices](../../LiYau/BookBoundarySlices.lean) proves `Book.PageSobolev.slices`. The sections have a continuous L² version in the height variable, agreeing almost everywhere at almost every positive height. At height zero it equals the unique weak trace.
* Both Lake targets and CheckAxioms passed (11,883 theorems). Next audit the cumulative changes, in particular the precise quantifiers in the manifold and Lie group applications.

### Testing only on infinite strips and identifying the Lie group representative

* [FormInfiniteTest](../../LiYau/FormInfiniteTest.lean) proves `FormData.IsDirichlet.Kernel.forever_iff`. On complete intrinsic spaces the same constants work for the kernel if and only if they work for positive weak solutions defined for all positive times, using a single representative on all finite substrips.
* [LiePotentialEstimate](../../LiYau/LiePotentialEstimate.lean) proves the heat potential of the unique initial measure is smooth and satisfies the pointwise estimate, including on the one-point group. [LiePositiveStrips](../../LiYau/LiePositiveStrips.lean) proves `Horizontal.Hormander.positive_strips` and `polynomial_strips`. The measurable representative is tested on its entire finite or infinite strip. [LieForever](../../LiYau/LieForever.lean) proves the same-constant equivalence, growth characterization and entropy obstruction when only solutions on the infinite strip are tested.
* Both Lake targets passed (22,237 jobs). CheckAxioms checked 18,957 constants including 11,917 theorems. Clean trust-zero compilation and replay passed through `4b6c23c`. Next recheck all new results and verify the import and axiom audit counts.

### Reproducible project checks

* [tools/audit.py](../../tools/audit.py) checks imports, both Lake targets, named axiom dependencies and the library-wide audit. The optional flags `--trust-zero` and `--replay` check the project against the pinned compiled dependencies. Removed two unused section assumptions from `LocalComparison.positive` in [VectorPathPositive](../../LiYau/VectorPathPositive.lean).
* `python3 tools/audit.py` passed with 4,655 named checks, four axiom-free. The library-wide audit covered 18,957 constants in 1,893 modules. Next finish the extended checks on the final Lean sources.

### Verification of the December 14 results

The Lean sources at `187d297` include 195 new modules and 335 additional named axiom checks relative to `64d8d05`.

* `python3 tools/audit.py --trust-zero` compiled all 1,895 project files into an isolated directory. Both this build and the standard Lake build passed all 4,655 named checks. Four results use no axioms. The rest use only a subset of `propext`, `Classical.choice` and `Quot.sound`.
* The library-wide check covered 1,893 imported modules. Lake produced 18,957 constants including 11,917 theorems. With asynchronous elaboration disabled, the fresh build produced 18,858 constants including 11,820 theorems. Comparing names showed differences only in generated helpers for simplification, pattern matching, proofs and auxiliary definitions.
* `python3 tools/audit.py --replay` passed kernel replay for 1,895 project modules against their imports. The pinned DirichletForms dependency also passed replay for 34 modules and the axiom check for 550 constants. All ten dependency checkouts matched the manifest. The other dependencies were reused as compiled imports.
* A separate build from a Git archive recompiled the 439 changed or transitively affected sources and reproduced the standard counts. All 204 changed Lean files passed with warnings treated as errors. The full Lake build still reports pre-existing unused section variables in FormExteriorHeat and ContinuousPositive. `lake env lean tools/BakryPoincare.lean` passed.
* Compared the printed signatures including implicit arguments of `Book.lip_mul`, `DensityChart.equation`, `DensityChart.chart_square`, `weak_square`, `distributional`, `Distributional` and `weak_distributional` with the corresponding sources at `64d8d05`. All seven matched. Negative tests confirmed rejection of a missing direct import, missing and repeated named output, and an unexpected axiom.

The checks above establish the Lean results under their stated hypotheses. In particular the general two-symbol curvature-dimension results in [SymbolCorollaries](../../LiYau/SymbolCorollaries.lean) still use the analytic assumptions listed in the README. A concrete next task is the Ornstein–Uhlenbeck example in the remark after `thm:elliptic-LY`. Start with the one-dimensional Mehler kernel relative to Gaussian measure and exhibit the failure of the kernel inequality at fixed positive time. Then prove the gradient estimates for the same semigroup to show why doubling matters.

### Generalized curvature-dimension and the analytic hypotheses

* The manuscript's `cor:BG-LY` and `cor:BG-Poincare` explicitly invoke the standing Baudoin–Garofalo hypotheses. The following results investigate how far these inputs can be derived. They retain the smooth positive density, complete polar metric and smooth positive form kernel.
* [SymbolFourthWindow](../../LiYau/SymbolFourthWindow.lean) applies square-integrable comparison directly to the positive part of the weighted logarithmic quantity. A positive offset in [SymbolFourthShift](../../LiYau/SymbolFourthShift.lean) avoids dividing by arbitrarily small values. Taking it to zero gives the sharp two-gradient estimate for positive data. Taking it larger than the supremum of the absolute value gives uniform bounds for signed data. [SymbolFourthMass](../../LiYau/SymbolFourthMass.lean) recovers conservation via the kernel Li–Yau inequality.
* [SymbolVerticalPositive](../../LiYau/SymbolVerticalPositive.lean) controls the integrated auxiliary energy by the L² bounds on the heat solution and its time derivative. [SymbolVerticalSigned](../../LiYau/SymbolVerticalSigned.lean) decomposes signed data using a smooth compact cutoff. [SymbolAnalyticIff](../../LiYau/SymbolAnalyticIff.lean) proves `mass_iff_vertical` given both pointwise gradient bounds, and `analytic_iff_fourth` without those bounds. The latter is an equivalence with the conjunction of mass conservation and gradient bounds.
* [SymbolSquareGraph](../../LiYau/SymbolSquareGraph.lean) and [SymbolGraphAnalytic](../../LiYau/SymbolGraphAnalytic.lean) give `graph_analytic`. The two static `SquareGraph` estimates for u and u² are additional sufficient hypotheses. No estimate on the heat flow itself is assumed.
* [SymbolUncoupled](../../LiYau/SymbolUncoupled.lean) takes the generalized CD parameter to zero when κ = 0. This gives ordinary CD even with a nonzero auxiliary symbol, hence conservation, the horizontal gradient bound and the sharp kernel estimate for nonnegative curvature.
* [SymbolExteriorGradient](../../LiYau/SymbolExteriorGradient.lean) localizes the square-root Bernstein argument. The comparison proof needs the differential inequality only on the positive set of the excess. This allows an arbitrary compact region to be treated by continuity. [SymbolExteriorAnalytic](../../LiYau/SymbolExteriorAnalytic.lean) proves `exterior_analytic` under ordinary CD and auxiliary energy domination outside that region. [SymbolProportional](../../LiYau/SymbolProportional.lean) derives those conditions for proportional symbols at infinity, allowing any κ ≥ 0. Constants in `proportional_li_yau` agree with `cd_li_yau`.
* The open question for general noncompact spaces is to prove both `A.FourthData μ p` and `Z.FourthData μ p` from the remaining hypotheses of `DiffusionSymbol.analytic_iff_fourth` alone. In particular `finite_horizontal` only controls the first power of the energy density. The vertical estimate in `vertical_of_bounds` uses mass and the two gradient bounds, so it cannot supply the missing estimate independently. The next step is a spatial localization estimate for the auxiliary energy that is uniform as the compact exhaustion expands.
* Verification on December 14. `lake build LiYau LiYau.Axioms` passed (22,267 jobs). `python3 tools/audit.py` verified 4,694 named checks, four axiom-free, and 19,069 constants including 11,980 theorems in 1,908 imported modules. No unexpected axiom dependencies were found. All 22 changed symbol modules passed direct Lean checks with `--trust=0 -DwarningAsError=true`, as did `lake env lean --trust=0 -DwarningAsError=true tools/CDAnalytic.lean`. The nine refactored theorem signatures matched their printed signatures at `a5fff5a`. Two existing unused-variable warnings remain in FormExteriorHeat and ContinuousPositive.

### Ornstein–Uhlenbeck counterexample | 14 December 2026

* [OUForm](../../LiYau/OUForm.lean) uses the constant unit vector field on the standard Gaussian line. [OUOperator](../../LiYau/OUOperator.lean) identifies the generator on smooth compactly supported functions. [OUHeat](../../LiYau/OUHeat.lean) proves agreement with the Mehler evolution by strong uniqueness and convergence at zero. [OUKernel](../../LiYau/OUKernel.lean) extends the representation to every L² input and proves pointwise Chapman–Kolmogorov. [OUMetric](../../LiYau/OUMetric.lean) identifies the intrinsic metric with the real distance.
* [OUWeak](../../LiYau/OUWeak.lean) gives the bound B/√(2t) for essentially bounded data. [OUSobolev](../../LiYau/OUSobolev.lean) proves derivative commutation by closure from smooth compact data and gives the quasi and quadratic estimates with factors exp(−t) and exp(−2t). [OUSlope](../../LiYau/OUSlope.lean) identifies the form slope after heating every L² input. `LiYau.OU.counterexample` uses the project's `HasWBE`, `HasQBE`, `HasQBE2`, `VolumeBound` and `HasLY` on this same form and kernel.
* [OUFailure](../../LiYau/OUFailure.lean) fixes any t > 0. At y = exp(−t)x the squared spatial derivative of the logarithm is y² while the logarithmic time derivative is negative and independent of x. Continuity and full support extend any proposed almost-everywhere bound to this point. Letting the center vary defeats any finite cost for δ ≥ 0. [OUDoubling](../../LiYau/OUDoubling.lean) separately proves unbounded volume ratios at each fixed radius.
* This completes the example without additional analytic inputs. The separate generalized curvature-dimension question above remains open. The next step there is the uniform spatial localization estimate for the auxiliary energy.
* Verification on December 14. `lake build LiYau LiYau.Axioms` passed (22,303 jobs). `python3 tools/audit.py` verified 4,733 named checks, four axiom-free, and 19,223 constants including 12,111 theorems across 1,926 modules. No unexpected axioms were found. All 18 new modules passed Lean with `--trust=0 -DwarningAsError=true`. The two existing unused-variable warnings in FormExteriorHeat and ContinuousPositive remain.

### Generalized CD and localization | 14 December 2026

* [SymbolWeightedCD](../../LiYau/SymbolWeightedCD.lean) and [SymbolWeightedTime](../../LiYau/SymbolWeightedTime.lean) integrate the differential inequality for (t−a)g Γ(u) + c(t−a)²g² Γᶻ(u) with CD parameter c(t−a)g wherever g > 0. The coefficient c satisfies c(2+T) ≤ 2ρ₂. The initial weights vanish at a > 0. The resulting bound is uniform over cutoffs with Lg ≤ 1 and L(g²) ≤ g. `vertical_cutoffs` passes to the whole space with no heat-gradient or conservation assumption.
* [SymbolLinearWindow](../../LiYau/SymbolLinearWindow.lean) uses a convex smooth approximation of the positive part with linear growth. [SymbolDoubleBern](../../LiYau/SymbolDoubleBern.lean) and [SymbolCutoffAnalytic](../../LiYau/SymbolCutoffAnalytic.lean) derive both gradients without commutation, then conservation with commutation. [SymbolNestedCut](../../LiYau/SymbolNestedCut.lean) averages nested cutoffs before squaring, so uniform upper bounds on Γ(g) and Lg suffice.
* Conversely `ly_bumps` in [SymbolLYCut](../../LiYau/SymbolLYCut.lean) starts with kernel Li–Yau, uses the first moment to control the plateau and support after heating, and applies the chain rule to a smooth threshold. [SymbolCutoffIff](../../LiYau/SymbolCutoffIff.lean) and [SymbolExhaustion](../../LiYau/SymbolExhaustion.lean) give `analytic_iff_ly`, `analytic_iff_cutoffs`, `fourth_iff_cutoffs` and `analytic_iff_bumps`. For κ = 0 the independent ordinary CD argument supplies kernel Li–Yau, closing both fourth moments without commutation.
* Remaining goal for κ > 0 under the hypotheses of `analytic_iff_bumps` alone is `∃ B, A.Bumps s B`. The current intrinsic cutoff approximation controls first derivatives and gives no uniform upper bound for Lg. Invoking `cd_li_yau` to construct the cutoffs would require the missing heat assumptions. A sufficient next target is a smooth nonnegative proper exhaustion f with Lf ≥ −Cf and Γ(f) ≤ Cf², as used in `exhaustion_analytic`. The original manuscript corollaries retain the standing BG hypotheses.
* Verification on December 14. `lake build LiYau LiYau.Axioms` passed (22,331 jobs). `python3 tools/audit.py` verified 4,766 named checks, four axiom-free, and checked 19,279 constants including 12,161 theorems across 1,940 modules. No unexpected dependencies were found. All 14 new modules and `tools/CDAnalytic.lean` passed Lean with `--trust=0 -DwarningAsError=true` and implicit variables disabled. The two existing unused-variable warnings in FormExteriorHeat and ContinuousPositive remain.

### Spatial criteria for positive coupling | 14 December 2026

* [SymbolShells](../../LiYau/SymbolShells.lean) and [SymbolStairs](../../LiYau/SymbolStairs.lean) construct a smooth proper function from nested compact cutoffs. Around each point the sum agrees with a constant minus a single weighted cutoff. The divergent sum of the heights gives compact sublevel sets. `analytic_iff_height` in [SymbolShellGrowth](../../LiYau/SymbolShellGrowth.lean) makes this an equivalence under generalized CD and commutation. The reciprocal cost criterion permits Lχₙ ≤ C(n+1) and Γ(χₙ) ≤ C(n+1)² by divergence of the harmonic series.
* [SymbolProjection](../../LiYau/SymbolProjection.lean) derives the horizontal energy identity by applying the generator identity to g and g². A compact exceptional set is absorbed by continuity. [SymbolRadial](../../LiYau/SymbolRadial.lean) bounds the energy of 1 + ∑ uᵢ² by 4(∑ uᵢ²)(∑ Γ(uᵢ)). [SymbolRadialAnalytic](../../LiYau/SymbolRadialAnalytic.lean) combines this with a lower bound on the radial drift outside a compact set. [CDAnalytic](../../tools/CDAnalytic.lean) checks a compact modification and a single proper coordinate.
* Open for κ > 0 under the hypotheses of `analytic_iff_height` alone is `A.HasHeight s`. The construction from uniform cutoffs uses `A.Bumps s B` as input. The next target is to construct nested cutoffs whose derivative costs have divergent reciprocal sum without using kernel Li–Yau. Metric completeness supplies no such Laplacian estimate in the current proof.
* Verification on December 14. `lake build LiYau LiYau.Axioms` passed (22,343 jobs). `python3 tools/audit.py` verified 4,791 named checks, four axiom-free, and checked 19,334 constants including 12,206 theorems across 1,946 modules. All six new modules and `tools/CDAnalytic.lean` passed with `--trust=0 -DwarningAsError=true` and implicit variables disabled. The two existing unused-variable warnings in FormExteriorHeat and ContinuousPositive remain.

### Generalized CD with bounded overlap | 14 December 2026

* [SymbolCommonRange](../../LiYau/SymbolCommonRange.lean) proves `overlap_iff_common`. Given C ≥ 0, the condition is η(v) ≤ C ξ(v) whenever v = Aη = Zξ, on a dense set. This condition is automatic for disjoint ranges. [SymbolSplitProbe](../../LiYau/SymbolSplitProbe.lean) also proves it suffices to have Γᶻ ≤ C Γ. Singular symbols are allowed.
* [SymbolMixedVariation](../../LiYau/SymbolMixedVariation.lean) polarizes commutation and expands the auxiliary iterated energy. [SymbolSplitMix](../../LiYau/SymbolSplitMix.lean) tests CD at 4ν and ν/2 with weights 1/7 and 6/7. The corrected test differentials cancel the unwanted auxiliary derivatives. Only the resulting scalar inequality is extended from the dense set by continuity.
* [SymbolFirstCut](../../LiYau/SymbolFirstCut.lean) controls the weighted excess of Γ(g) over ε by one integrable error of integral at most ε throughout a compact time interval. No global bound on the continuous weight is assumed. [SymbolSplitTime](../../LiYau/SymbolSplitTime.lean) tests the two energies with g² and g⁴. [SymbolSplitVertical](../../LiYau/SymbolSplitVertical.lean) obtains the integrated auxiliary energy before applying the comparison theorem in [SymbolFirstWindow](../../LiYau/SymbolFirstWindow.lean).
* [SymbolSplitAnalytic](../../LiYau/SymbolSplitAnalytic.lean) proves `split_gradients`, `split_analytic` and `split_fourth`. [SymbolSplitCorollaries](../../LiYau/SymbolSplitCorollaries.lean) proves `split_height`, `split_transfer`, `split_li_yau` (cor:BG-LY), `split_poincare` (cor:BG-Poincare), `split_uniform`, `split_weak` and `split_weak_nonnegative`. The two weak results retain uniqueness of the positive trace and both gradient estimates. The overlap constant does not enter the final Li–Yau constants.
* Open for κ > 0 is the conclusion of `split_analytic` without `BoundedOverlap` or another extra hypothesis. The obstruction in this proof is the uniform choice of c > 0 with cTC ≤ 1 in `split_vertical` and `split_gradients`. A concrete next step is to replace the pointwise corrections in `split_mix` by estimates integrated against cutoffs, so the length comparison is needed only for cutoff differentials. The original paper assumes the standing heat properties.
* Verification on December 14. `lake build LiYau LiYau.Axioms` passed (22,375 jobs). `python3 -u tools/audit.py` verified 4,837 named checks, four axiom-free, and checked 19,433 constants including 12,280 theorems in 1,962 modules. All 17 changed library modules also passed individual `lean -j1 --trust=0 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false` checks against the built imports. `lake env lean tools/CDAnalytic.lean` and the individual trust-zero check of that example file passed, including dense disjointness, uniform domination and a bounded horizontal component plus a transverse remainder.

### Generalized CD beyond uniform overlap | 14 December 2026

All the analytic conclusions here keep the complete subunit metric, smooth positive density, smooth positive form kernel, commutation, generalized CD with finite N > 0, ρ₂ > 0 and κ ≥ 0. In Lean the curvature argument is `(-ρ₁)` and the variable for ρ₂ is `ρ`. The standing conclusions are unit mass at every positive time and uniform bounds on both energies of the evolution of each smooth compactly supported datum on every closed positive-time interval. Deriving these conclusions goes beyond the standing assumptions in manuscript corollaries `cor:BG-LY` and `cor:BG-Poincare`.

#### What was proved

* [SymbolWindowTests](../../LiYau/SymbolWindowTests.lean) proves `window_analytic` using an integrated error criterion on just one short interval. [SymbolEnergyLower](../../LiYau/SymbolEnergyLower.lean) and [SymbolEnergyPass](../../LiYau/SymbolEnergyPass.lean) pass pointwise and total energies to a smooth limit by integration by parts. [SymbolRestart](../../LiYau/SymbolRestart.lean) truncates the evolved data. [SymbolRestartBounds](../../LiYau/SymbolRestartBounds.lean) applies the semigroup law to recover every positive time.
* [SymbolGaussianOverlap](../../LiYau/SymbolGaussianOverlap.lean) allows squared-length comparison exp(BR²) on a dense subset of arbitrarily distant annuli with inner radius 2R + 1 and width exp(−BR²). The same B ≥ 0 works throughout. [SymbolCollarSeq](../../LiYau/SymbolCollarSeq.lean) preserves exact plateaux. [SymbolBandVertical](../../LiYau/SymbolBandVertical.lean) uses c/C and plateau 1/C to control auxiliary energy with loss C⁶. [SymbolBandCost](../../LiYau/SymbolBandCost.lean) pays C⁵ for the second test. [SymbolHeatTail](../../LiYau/SymbolHeatTail.lean) supplies exp(−R²/(4T)), so taking C = exp((B + 1)R²) and T = 1/(4(11(B + 1) + 1)) leaves exp(−R²). The growth rate enters neither final manuscript constant. The kernel, ball and weak-solution results are `gaussian_li_yau`, `gaussian_poincare`, `gaussian_uniform`, `gaussian_weak` and `gaussian_weak_nonnegative`.
* [SymbolLiftAnalytic](../../LiYau/SymbolLiftAnalytic.lean) proves `lift_analytic` from first-order cutoffs. The pointwise lift bounds need only hold on a dense set depending on the cutoff. [SymbolLiftCubic](../../LiYau/SymbolLiftCubic.lean) reduces these to bounds on ξ(Aξ) and y(Zy) where Aw = Aξ and Ay = Zw. [SymbolDirectional](../../LiYau/SymbolDirectional.lean) proves `directional_analytic`, `eigen_analytic` and `layers_analytic`. The latter permits arbitrarily large losses Dᵢ² on disjoint level bands of widths Wᵢ if the partial sums of Wᵢ/Dᵢ are unbounded. No bound on the Laplacian of the exhaustion is used.
* [SymbolScalarRigidity](../../LiYau/SymbolScalarRigidity.lean) proves `ScalarOverlap.constant` by testing commutation at lower contacts of a continuous scalar and propagating along subunit paths. [SymbolExteriorScalar](../../LiYau/SymbolExteriorScalar.lean) bounds the factor at infinity. [SymbolNoEscape](../../LiYau/SymbolNoEscape.lean) uses a regularized logarithm to keep a subunit path inside a zero set. [SymbolPolarPoint](../../LiYau/SymbolPolarPoint.lean) deduces `SubunitDistance.active`, ruling out zeros of the entire horizontal symbol on nontrivial spaces. [SymbolScalarRatio](../../LiYau/SymbolScalarRatio.lean) recovers the scalar even when only pointwise existence is given on a dense set. In `dense_sum_analytic`, B₀ is a smooth symbol transverse to A everywhere outside a compact set, and Γᶻ = Γᴮ⁰ + r Γ for some r at each point of a dense subset of that exterior. The same r works for all smooth tests at the given point.
* [SymbolRankOne](../../LiYau/SymbolRankOne.lean) proves `proportional_constant` in arbitrary dimension and `line_constant` in dimension one. On nontrivial spaces in dimension one, Z = C A with C ≥ 0. [SymbolLineAnalytic](../../LiYau/SymbolLineAnalytic.lean) derives ordinary CD with curvature (ρ₁ − κ/v + ρ₂C)/(1 + vC) and dimension N(1 + vC) for every v > 0. For κC > 0 choose v = κ/(ρ₂ C). [SymbolEffectiveCD](../../LiYau/SymbolEffectiveCD.lean) handles zero coefficients separately and proves `line_lower` with curvature min(ρ₁,0) and dimension N(1 + κ/ρ₂). [SymbolLinePoincare](../../LiYau/SymbolLinePoincare.lean) gives the signed and uniform ball inequalities. In `line_weak_nonnegative` uniqueness identifies the positive trace for the two inequalities. `line_analytic` and `line_weak` also cover subsingleton and nonempty subsingleton spaces respectively.

#### Verification and next step

* `lake build LiYau LiYau.Axioms` passed (22,459 jobs). `python3 -u tools/audit.py` verified 4,955 named checks, four axiom-free, and checked 19,651 constants including 12,478 theorems across 2,004 modules. Only `propext`, `Classical.choice` and `Quot.sound` appeared. `lake env lean tools/CDAnalytic.lean` passed. All 47 changed library modules, both entry points and the example passed individual `lean -j1 --trust=0 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false` checks.
* Open for κ > 0 in higher dimension is the conclusion of `line_analytic` without the dimension restriction or another sufficient condition. A precise sufficient goal in [SymbolWindowTests](../../LiYau/SymbolWindowTests.lean) is `∃ T > 0, A.WindowTests Z μ p ρ T` under the other hypotheses. The current proof of `band_test` in [SymbolBandCost](../../LiYau/SymbolBandCost.lean) still pays a power of the worst common-range comparison on a whole annulus. Next try localizing the vertical estimate on separate compact parts of the transition region, weighting each loss by the heat energy on that part. This would test whether high ratios concentrated on small sets can be allowed. The unrestricted implication has not been proved.
