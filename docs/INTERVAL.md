# The reflecting interval

The unit interval is a test case for the [general results](MANUSCRIPT.md).
It also illustrates the limits of the [historical interfaces](INTERFACES.md).

* [Sharp inequality](#sharp-interval-liyau-inequality)
* [Weak solutions](#positive-weak-solutions-on-the-interval)
* [Theorem B](#daviesgaffney-and-theorem-b-on-the-interval)
* [Theorem C](#zero-trace-evolution-and-theorem-c)
* [Local equations](#local-equations-on-the-reflecting-interval)
* [Time regularity](#time-regularity-on-open-sets)

## Neumann form on the unit interval

The namespace `LiYau.Interval` uses Lebesgue measure on [0,1].
[Interval.Form](../LiYau/Interval/Form.lean) defines F as the closed graph of
the weak derivative in L² × L². The C¹ test functions vanish at both ends.
The endpoint values of elements of F are free. The energy is
ℰ(u,v) = ∫ u′v′ and `coordinate_energy` proves ℰ(x,x) = 1.

[Interval.AC](../LiYau/Interval/AC.lean) proves that the elements of F are
exactly the absolutely continuous functions with square-integrable
derivative, up to a.e. equality. [Interval.Dirichlet](../LiYau/Interval/Dirichlet.lean)
proves `Interval.dirichlet`, including strong locality, regularity and
Markov truncation. [Interval.Neumann](../LiYau/Interval/Neumann.lean) proves
`poisson_iff`. For b ∈ L², ℰ(u,v) = −∫ bv for all v ∈ F exactly when
u′ has an absolutely continuous representative p with p′ = b a.e. and
p(0) = p(1) = 0. This verifies the global generator domain.

[Interval.Cosine](../LiYau/Interval/Cosine.lean) and
[Interval.Basis](../LiYau/Interval/Basis.lean) prove that cos(nπx), n ≥ 0,
form a complete orthogonal system in L², with eigenvalues (nπ)² for −L.
[Interval.Evolution](../LiYau/Interval/Evolution.lean) verifies the integrated
weak equation for finite sums with coefficients aₙ exp(−(nπ)²t).
[Interval.Kernel](../LiYau/Interval/Kernel.lean) defines the Neumann series

$$p_t(x,y)=1+2\sum_{n=1}^{\infty} e^{-n^2\pi^2t}\cos(n\pi x)\cos(n\pi y).$$

For t > 0 the series converges absolutely and defines a jointly continuous,
symmetric function. [Interval.Semigroup](../LiYau/Interval/Semigroup.lean)
proves that it has mass one, evolves every finite cosine sum and satisfies
the semigroup law.

[Interval.Time](../LiYau/Interval/Time.lean) proves that each time derivative
of order k is jointly continuous for t > 0. Its series multiplies mode n
by (−n²π²)ᵏ, with a summable bound uniform on t ≥ a > 0.
[Interval.TimeIntegral](../LiYau/Interval/TimeIntegral.lean) justifies
differentiation against L¹ data and proves the differentiated mass and
semigroup identities. [Interval.HeatEquation](../LiYau/Interval/HeatEquation.lean)
proves ∂ₜp = ∂²ᵧp and zero endpoint flux using the cosine extension in y.
The theorem `kernel_poisson` identifies the same derivative with the weak
Laplacian in the Neumann generator domain.
[Interval.Gaussian](../LiYau/Interval/Gaussian.lean) applies Mathlib's
`Complex.tsum_exp_neg_quadratic` to the period-two Gaussian.
[Interval.Positive](../LiYau/Interval/Positive.lean) pairs the positive and
negative frequencies to prove `kernel_images`. With
$G_t(z)=e^{-z^2/(4t)}/(2\sqrt{\pi t})$, for every $t>0$ and $x,y\in[0,1]$,

$$p_t(x,y)=\sum_{n\in\mathbb Z}G_t(x-y+2n)+\sum_{n\in\mathbb Z}G_t(x+y+2n).$$

The direct term gives $p_t(x,y)\ge G_t(x-y)\ge G_t(1)>0$, including at
the endpoints.

[Interval.Contraction](../LiYau/Interval/Contraction.lean) proves conservation
of the integral for L¹ data and the L² contraction inequality.
[Interval.Operator](../LiYau/Interval/Operator.lean) defines `P t` on L² classes,
using the kernel for t > 0 and the identity at zero. It satisfies
`P_add` for all nonnegative times. [Interval.Strong](../LiYau/Interval/Strong.lean)
proves that the operator norm is exactly one and that t ↦ Pₜf is continuous
on [0,∞) for every f in L². The theorem `heat_strong` gives the squared
integral limit for any L² representative, and `l2_strong` specializes it
to the Lipschitz tests required by `GradientKernel`.

[Interval.Density](../LiYau/Interval/Density.lean) defines the Borel densities
Γ(f) = (f′)² and Γ(f,g) = f′g′ using continuous representatives on open
sets where a form lift exists. The derivative is set to zero outside
that region. [Interval.Energy](../LiYau/Interval/Energy.lean) identifies it
a.e. with the weak derivative and proves the bilinear energy identity
and Lemma `lem:Lipschitz-calculus` (a) on the interval.
[Interval.Glue](../LiYau/Interval/Glue.lean) proves the product rule and
`localForm_iff` by patching a finite cover with Lipschitz cutoffs.

[Interval.Gradient](../LiYau/Interval/Gradient.lean) proves that each positive-time
kernel row and its logarithm belong to the form domain. For each fixed
t > 0 and x, `chain_log` gives Γ(pₜ) = pₜ² Γ(log pₜ) a.e. in the second
variable. By `ibp_form`, the derivative of Pₜh(x) equals −∫ Γ(pₜ(x,·),h)
for every form-domain representative h.

[Interval.Slope](../LiYau/Interval/Slope.lean) proves the neighborhood estimate
in Lemma `lem:Lipschitz-calculus` (c), including at 0 and 1.
[Interval.Calculus](../LiYau/Interval/Calculus.lean) proves local additivity of
the derivative, the contraction inequality and the C¹ chain rule.
[Interval.Structure](../LiYau/Interval/Structure.lean) assembles
`Interval.energyStructure`, `Interval.heatKernelSpace` and
`Interval.gradientKernel` with Lebesgue measure and the Neumann cosine
kernel. The proof of `Interval.compatible` identifies this energy structure
with the closed form. Applying the abstract multiplier theorem gives
`Interval.multiplier`, the energy estimate in part (b) for every form
element.

[IntervalBridge](../LiYau/IntervalBridge.lean) constructs `Interval.bridgeKernel`.
For each 0 < s < t and all x,y, `bridge_cross` identifies ∂ₜpₜ(x,y) with
−∫ Γ(pₛ(x,·),pₜ₋ₛ(y,·)). The theorem `bridge_pair_deriv` differentiates
the weighted product integral for continuous form tests. For Lipschitz
tests, `bridge_deriv` gives the cancellation formula of Lemma `lem:bridge`
(b). These identities hold without a Li–Yau hypothesis. The theorem
`Interval.bridge_limits` below supplies both endpoint limits.

[IntervalEntropy](../LiYau/IntervalEntropy.lean) constructs `Interval.entropyKernel`.
For u = pₛ(x,·), b = pₜ₋ₛ(y,·) and 0 < s < t, `phi_deriv` proves
d/ds ∫ b Φ(u) = −∫ b Φ″(u) Γ(u) for every Φ of class C² on (0,∞).
Strict positivity allows Φ(u) = u log u directly. The resulting
`entropy_antitone` proves that the weighted entropy is nonincreasing
on (0,t) without assuming a Li–Yau inequality. This is the kernel-row
derivative used in Lemma `lem:phi-interpolation`. The integrated formula
for general bounded Borel data has a broader scope.

### Sharp interval Li–Yau inequality

[IntervalLiYau](../LiYau/IntervalLiYau.lean) proves `Interval.li_yau` with
A = 1/2, Λ = 0 and δ = 1. Completing the square gives a two-time
comparison for each Gaussian image. Both image families have the same
Harnack factor, so summing gives `kernel_harnack`. The abstract converse
then gives Definition `def:LY` for every time and pole. For each such
pair the energy inequality holds almost everywhere in the second variable.
The classical derivative version `li_yau_pointwise` holds everywhere,
including both reflecting endpoints. The theorem `bridge_limits` proves
the limits in Lemma `lem:bridge` (b) for every continuous test.

[IntervalSharp](../LiYau/IntervalSharp.lean) proves `li_yau_iff`. At fixed
Λ ≥ 0 and δ ≥ 1 the smallest A is δ/2. Comparing the diagonal Gaussian
lower bound at small times with Harnack at time one proves necessity.

[IntervalFlow](../LiYau/IntervalFlow.lean) extends the sharp estimate to
every nonzero finite positive initial measure. On a finite strip, a
continuous positive solution of the semigroup evolution identity has a
finite initial trace and satisfies the same estimate.

### Positive weak solutions on the interval

[IntervalWeakModes](../LiYau/IntervalWeakModes.lean) smooths a form lift in
time and tests it against the Neumann cosine modes. The scalar equations
and completeness give the semigroup law in L² at times of convergence.
[IntervalSlices](../LiYau/IntervalSlices.lean) uses rational time windows to
obtain one full-measure set of times for all pairs. By
[IntervalSmoothing](../LiYau/IntervalSmoothing.lean) and
[IntervalWeakFlow](../LiYau/IntervalWeakFlow.lean), every integrated weak
solution on (0,T) × [0,1] has a jointly continuous representative satisfying
the semigroup law at every pair of interior times. This step permits
signed solutions.

[IntervalWeakPositive](../LiYau/IntervalWeakPositive.lean) proves
`Interval.weak_representation` and `Interval.weak_li_yau` directly from
`form.PositiveWeak T u` and T > 0. [IntervalForever](../LiYau/IntervalForever.lean)
proves the corresponding results on (0,∞) using a single finite nonzero
regular measure. These are the Neumann interval cases of Proposition
`prop:positive` with A = 1/2, Λ = 0 and δ = 1. The positive representative
agrees with u almost everywhere in space-time and has a continuous time
derivative. At every positive time in the strip, the Li–Yau inequality
holds almost everywhere in space. The exceptional set can depend on time.

[IntervalPointwise](../LiYau/IntervalPointwise.lean) strengthens both results.
For a positive weak solution, `weak_pointwise` and `weak_pointwise_forever`
give one regular representative satisfying
$$(v_x/v)^2-v_t/v\le 1/(2t)$$
at **every** spatial point and every interior time. Here the spatial
derivative is relative to [0,1] and vanishes at the two endpoints. The
original weak solution agrees with this representative almost everywhere
in space-time.

### Davies–Gaffney and Theorem B on the interval

[IntervalDaviesEnergy](../LiYau/IntervalDaviesEnergy.lean) and
[IntervalDavies](../LiYau/IntervalDavies.lean) prove the weighted energy
estimate and pass to square-integrable initial data by strong continuity.
For data supported almost everywhere on E and a measurable set S at
distance at least $D\ge 0$ from E, `davies_l2` gives

$$
\int_S (P_t f)^2 \le e^{-D^2/(2t)}\int f^2,\qquad t>0.
$$

[IntervalRevKernel](../LiYau/IntervalRevKernel.lean) proves the extended
integral version `dg_L2` and the double-integral bound `davies_gaffney`
of `eq:ana-Davies-Gaffney` with exponent $-D^2/(4t)$. The averaged
consequence and the initial heat-content limit give `shortTimeKernel`.
Combining this with `vKernel` gives `revKernel`, and conservation of
mass gives `cKernel`.

[IntervalPIKernel](../LiYau/IntervalPIKernel.lean) constructs `piKernel`
for the killed-kernel estimates used in Proposition `prop:semigroup-PI`.
For a relative open set $U$, [IntervalSurvival](../LiYau/IntervalSurvival.lean)
starts with the Neumann kernel restricted to pairs in the same component
of $U$. Each refinement composes two half-time kernels.
[IntervalKilled](../LiYau/IntervalKilled.lean) proves that the decreasing
limit is measurable, symmetric, nonnegative, dominated by the Neumann
kernel and satisfies the half-time composition identity.
[IntervalDuhamel](../LiYau/IntervalDuhamel.lean) uses the weak Neumann
Poisson equation to prove the mass lower bound $\chi(x)-tK$ at every
point for continuous cutoffs supported in $U$ with $|L\chi|\le K$.
[IntervalJump](../LiYau/IntervalJump.lean) proves the global jump estimate.
Truncating the gradient to $U$ preserves increments within each component
almost everywhere and gives `killed_energy` with factor $2t$ for local
form data on a neighbourhood of the closure. The grid kernel can miss an
excluded endpoint, as proved in `survival_trace_obstruction` below.

[IntervalCutKernel](../LiYau/IntervalCutKernel.lean) constructs `cutKernel`
for Lemma `lem:rev-cut`. [IntervalAverage](../LiYau/IntervalAverage.lean)
integrates the weak Poisson equation in the form norm and identifies the
generator of the time average as $(P_{2s}f-P_sf)/s$ for integrable data.
[IntervalAverageGradient](../LiYau/IntervalAverageGradient.lean) converts each
gradient bound to a Lipschitz bound before averaging, allowing the null
sets to vary with time. [IntervalGeneratorChain](../LiYau/IntervalGeneratorChain.lean)
proves both composition bounds for arbitrary representatives by testing
against the derivative of the outer function times a form test. The cutoff
uses a rescaled smooth transition with bounded first and second derivatives.

[IntervalPEKernel](../LiYau/IntervalPEKernel.lean) constructs `peKernel`.
[IntervalGenerator](../LiYau/IntervalGenerator.lean) proves locality by
applying gradient locality twice and proves the product rule even for a
local spatial Poisson solution on a neighbourhood of the cutoff support.
[IntervalGeneratorHeat](../LiYau/IntervalGeneratorHeat.lean) proves generator
commutation with heat flow and the fundamental theorem down to time zero.
The integral is finite almost everywhere by positivity, mass conservation
and Fubini. Under an integrable gradient envelope, `integrated_lip`
gives the spatial Lipschitz bound and `semigroup_int` follows.

[IntervalApprox](../LiYau/IntervalApprox.lean) proves subsequential
almost-everywhere convergence of the heat energy density for generator
data. [IntervalJetGenerator](../LiYau/IntervalJetGenerator.lean) gives the
Neumann equation for all time derivatives of kernel and heat sections.
[IntervalSection](../LiYau/IntervalSection.lean) constructs their smooth
form lifts and proves regularity on arbitrary positive-time sets.
[IntervalLink](../LiYau/IntervalLink.lean) constructs `linkKernel` for
`borelClass` and `cyKernel` using stationary harmonic solutions.
[IntervalGeometry](../LiYau/IntervalGeometry.lean) proves doubling with
constant 2, `poincare_all` and `cheng_yau_all` with scale-independent
constants. It also proves `no_iiKernel` for `.unrestricted`. On the empty open set,
`IIKernel.Poisson_const` and `Poisson_ae` would accept an arbitrary
non-Borel function, contradicting `LinkKernel.Poisson_meas`.

[IntervalConvolution](../LiYau/IntervalConvolution.lean) and
[IntervalGrid](../LiYau/IntervalGrid.lean) prove the convolution rules for
finite survival grids. [IntervalRefinement](../LiYau/IntervalRefinement.lean)
rounds each cut of a fixed subdivision to the mesh of a uniform grid.
[IntervalKilledSemigroup](../LiYau/IntervalKilledSemigroup.lean) proves
`killed_semigroup` for arbitrary positive times by comparing subdivisions
and inserting a midpoint. The extended integral version `killed_ck` agrees
with the formula in `IIKernel.pU_ck` and holds for all endpoints.

[IntervalGreen](../LiYau/IntervalGreen.lean) proves joint measurability in
time and space of the killed kernel. The time integral `greenKernel`
is symmetric, measurable and nonnegative. On balls with uniform survival
mass at most $\theta<1$ at time $T>0$, `green_integrable` and `green_mass`
give integrability and the Tonelli identity. The geometric bound
$T/(1-\theta)$ uses `IIKernel.green_mass_of_ck`, which isolates the
part of the existing proof that needs only a `PIKernel` and composition.

[IntervalGeneratorCore](../LiYau/IntervalGeneratorCore.lean) builds compactly
supported Neumann tests by uniform cosine approximation and smooth
composition. [IntervalKilledDerivative](../LiYau/IntervalKilledDerivative.lean)
proves that the killed action has the original generator on these tests.
[IntervalGreenTest](../LiYau/IntervalGreenTest.lean) proves $G^U Lf=-f$ on
a ball with uniform decay for Neumann tests supported there with continuous
generator. Symmetry gives `potential_tested`. Localized cosine tests in
[IntervalGreenPatch](../LiYau/IntervalGreenPatch.lean) recover the form
representative and Neumann flux. [IntervalGreenOperator](../LiYau/IntervalGreenOperator.lean)
proves `green_op`, the full Borel Poisson assertion in Step 1 of
Proposition `local-poisson`.

[IntervalBorelRules](../LiYau/IntervalBorelRules.lean) proves local Poisson
linearity, invariance under changes almost everywhere, continuous
representatives and the global generator equation. [IntervalNearDiagonal](../LiYau/IntervalNearDiagonal.lean)
gives the all-scale lower bound with constant $e^{-4}/(2\sqrt\pi)$.
[IntervalII](../LiYau/IntervalII.lean) constructs `iiKernel` and `iicKernel`
with `PoissonScope.borel`. This option requires local form membership on
open sets and a measurable replacement in the extension law. This is now the default. Theorem C and the time change proofs handle both
conventions. `ly_of_geometry` applies the compact reverse implication
of `thm:elliptic-LY` to the interval. The geometric inputs here use the
independently proved kernel estimate via weak Bakry–Émery.

[IntervalSine](../LiYau/IntervalSine.lean) and [IntervalIntertwine](../LiYau/IntervalIntertwine.lean)
identify the derivative of the Neumann flow with the sine kernel acting
on the initial weak derivative. [IntervalDecay](../LiYau/IntervalDecay.lean)
and [IntervalBakry](../LiYau/IntervalBakry.lean) prove the square-root and
quadratic Bakry–Émery estimates with constant 1 at every positive time
for every form element, including arbitrary versions. [IntervalSpectrum](../LiYau/IntervalSpectrum.lean)
proves that the positive generator eigenvalues are exactly $(n\pi)^2$ for
positive integers $n$. [IntervalOptimal](../LiYau/IntervalOptimal.lean)
proves that 1 is the smallest uniform contraction constant and $\pi^2$
is the greatest exponential rate with a time-independent prefactor.
`compact_decay` gives the extended integral formulation of
`eq:compact-decay`. These are direct proofs on the interval. The
abstract `CDKernel` interface requires measurable versions of all
domain elements.

[IntervalEndpoint](../LiYau/IntervalEndpoint.lean) proves
`survival_trace_obstruction`. On $B(1,1)=(0,1]$ the grid construction
`killed` preserves 1 almost everywhere and has no continuous version
of that action with zero trace at 0. [IntervalExhaustion](../LiYau/IntervalExhaustion.lean)
defines `partKernel` by exhaustion from inside and proves independence
of the cover. [IntervalPart](../LiYau/IntervalPart.lean) proves joint
measurability, comparison, symmetry and Chapman–Kolmogorov.
[IntervalFourier](../LiYau/IntervalFourier.lean) and [IntervalDifference](../LiYau/IntervalDifference.lean)
give a short-time criterion for the Neumann form domain.
[IntervalSubHeat](../LiYau/IntervalSubHeat.lean) bounds the row energy by
$p_t(x,x)/t$ for any symmetric nonnegative semigroup dominated by the
Neumann kernel. [IntervalPartTrace](../LiYau/IntervalPartTrace.lean)
proves zero trace of the continuous representative of each exhausted
row at every excluded point, including null boundary sets.

[IntervalSubOperator](../LiYau/IntervalSubOperator.lean) constructs the
symmetric L² contractions. [IntervalTraceDomain](../LiYau/IntervalTraceDomain.lean)
proves zero trace from bounded short-time energy differences.
[IntervalInteriorMass](../LiYau/IntervalInteriorMass.lean) gives uniform
$o(t)$ mass loss on compact subsets, and [IntervalTraceApprox](../LiYau/IntervalTraceApprox.lean)
uses normal contractions to pass from compact support to zero trace.
For every open $U$, [IntervalPartForm](../LiYau/IntervalPartForm.lean)
proves `part_form_iff`. The finite limit of
$\langle u-Q_tu,u\rangle/t$ exists exactly on the Neumann form elements
whose continuous versions vanish everywhere off $U$, and equals their
Dirichlet energy. `part_bilinear` recovers the polarized form.
[IntervalPartStrong](../LiYau/IntervalPartStrong.lean) proves strong
continuity at zero on L²(U) by zero extension. [IntervalPartRegularization](../LiYau/IntervalPartRegularization.lean)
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

[IntervalPartDecay](../LiYau/IntervalPartDecay.lean) gives L² decay with
factor `exp (-t)` on **every proper relative open set**. This uniform
estimate uses one exterior point and does not claim optimality.
[IntervalPartResolvent](../LiYau/IntervalPartResolvent.lean) integrates
the orbit in L² and proves the strong generator identity, symmetry and
the variational inverse on all supported L² data. For evaluation at a
fixed point, `part_row_estimate` bounds the action by
`t^(-1/2) exp(-t/2) ‖a‖₂`. The bound is integrable on positive times.

[IntervalPartGreenValue](../LiYau/IntervalPartGreenValue.lean) proves that
the kernel integral itself gives the continuous zero-trace version of
this inverse, bounded everywhere by the L² norm of the datum.
[IntervalGreenContinuous](../LiYau/IntervalGreenContinuous.lean) proves
pointwise time integrability even on the diagonal, `0 ≤ partGreen ≤ 1`,
joint continuity and a square-root modulus in each spatial variable.
For integrable data `partGreen_L1` gives a continuous potential with
zero exterior values, supremum bound and Hölder constant at most the
L¹ norm. The variational identity above is proved for L² data.

[IntervalScore](../LiYau/IntervalScore.lean) constructs `scoreKernel`.
Theorem `theoremB_common` proves both parts of
`thm:main-semigroup-gradient` with one time-independent constant.
The Gaussian bound holds for the continuous column derivative at every
point, including both endpoints. The form-domain estimate holds spatially
almost everywhere for each positive time.

[IntervalPoincare](../LiYau/IntervalPoincare.lean) proves the truncated
gradient test and constructs `weightedKernel`. The proof of
[`local_closed`](../LiYau/IntervalClosed.lean) uses cutoff estimates in the
graph norm and Fatou's lemma on an exhaustion of each relative open set.
[IntervalTKernel](../LiYau/IntervalTKernel.lean) uses the differentiated
cosine series to give a jointly measurable kernel gradient and uniform
energy continuity of the kernel columns. This completes `Interval.tKernel`.

[`Interval.theoremB`](../LiYau/IntervalTheoremB.lean) proves the quasi
Bakry–Émery estimate of `thm:main-semigroup-gradient` (b) for every
form-domain function and every positive time, spatially almost everywhere.
It uses the bounded continuous representative of each interval form
element, with the time-independent constant `TKernel.CB (1/2) 1 (thetaA (1/2))`.

[IntervalVariance](../LiYau/IntervalVariance.lean) proves finite heat energy,
the square and product rules for the energy density, and L² continuity at
zero and at positive times. [IntervalPairTime](../LiYau/IntervalPairTime.lean)
differentiates the variance pairing for integrable data on both heat flows.
The Neumann integration-by-parts identity `poisson_pair` applies to pairs
in the generator domain. [IntervalHeatPoisson](../LiYau/IntervalHeatPoisson.lean)
proves `heat_poisson` for all integrable data by integrating kernel rows in
the form norm. At every positive time, the generator of the heat flow is
its time derivative. [IntervalVKernel](../LiYau/IntervalVKernel.lean) combines
these identities in `heat_pair_deriv` and constructs `Interval.vKernel`.

Theorem `Interval.weak_bakry_emery` gives the gradient estimate
`eq:iii-gradient` for all positive times and all bounded Borel functions.
For $|f|\le M$, the bound is $CM/\sqrt{2t}$ spatially almost everywhere,
with the same $C$ as in `Interval.theoremB`.

### Local equations on the reflecting interval

[Interval.LocalPoisson](../LiYau/Interval/LocalPoisson.lean) proves
`local_poisson_iff` for relative open sets and `ball_poisson_iff` for balls.
On every smaller concentric ball the weak gradient has an absolutely
continuous representative with derivative equal to the Poisson right-hand
side almost everywhere. The flux vanishes at each included endpoint of
[0,1]. No boundary condition is imposed at an interior edge of the ball.

[Interval.Class](../LiYau/Interval/Class.lean) constructs `Interval.localClass`.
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
| Poisson, `eq:local-poisson` | [`weak_poisson_estimate`](../LiYau/Interval/PE.lean) | 8, with essential bounds on both the unknown and the measurable datum |
| Harnack, `eq:local-PHI` | [`regular_phi`](../LiYau/IntervalHarnack.lean), [`integrated_phi`](../LiYau/IntervalLocalEstimate.lean) | $e^{2162}$, pointwise for regular solutions and with essential comparisons for integrated solutions |
| Same-point and gradient bounds, part (b) | [`regular_HG`](../LiYau/IntervalLocalEstimate.lean) | $b=3$, $\eta=1/8$, $C_H=e^{2162}$, $C_\Gamma=64 C_H(1+\theta_0(3,C_H))$ |
| Local Li–Yau, part (c) | [`regular_local_li_yau`](../LiYau/IntervalLocalEstimate.lean) | $C=5760$, $\delta=2$, spatially a.e. at each time in the final $R^2/16$ window |
| Integrated weak solutions | [`local_weak_li_yau`](../LiYau/IntervalLocalEstimate.lean) | Same $C,\delta$ on the open cylinder of radius $R/4$, a.e. in space-time |
| Pointwise weak estimate | [`local_weak_every_time`](../LiYau/IntervalEveryTime.lean) | Same constants at every point of the smaller open cylinder for the classical derivative, spatially a.e. at each time for the form density |

The proof of `regular_phi` uses the continuous spatial flux and its time
derivative from [Interval.Mixed](../LiYau/Interval/Mixed.lean).
[IntervalBernstein](../LiYau/IntervalBernstein.lean) applies a maximum principle
to the weighted quantity $(u_x/u)^2-2u_t/u$. Moving the cutoff centre slightly
into the interval excludes a positive maximum at a physical endpoint.
[IntervalLine](../LiYau/IntervalLine.lean) differentiates along a space-time
line. Integrating the bound and letting an added positive constant tend to
zero gives the comparison for nonnegative solutions. These constants are
explicit and have not been optimized.

For `form.Cylinder s o R u`, the weak estimate supplies a strictly positive
continuous version on the open cylinder, its jointly continuous time
derivative and a jointly measurable, locally integrable version of the log
energy. [`EnergyStructure.transfer_local`](../LiYau/Form/LocalFoundations.lean)
makes this transfer available independently of a `LinkKernel` construction.

### Regular representatives and domain conventions

[`weak_regular`](../LiYau/IntervalWeakRegular.lean) proves `form.RegularOn`
for continuous weak solutions of either sign. Every admissible spatial
cutoff gives a smooth path in the form norm. The proof first obtains
continuity of the form lifts and then identifies their derivatives by
integration and injectivity of the inclusion into L².
[`regular_version`](../LiYau/IntervalRepresentative.lean) starts from
nonnegative integrated weak data alone. It produces one regular version
whose time derivatives of all orders solve the classical Neumann equation
on the open product, with zero flux at any included reflecting endpoint.

[`no_link_accepts_regular`](../LiYau/IntervalCompatibility.lean) proves
that no `LinkKernel` on this interval can satisfy `form.AcceptsRegular G.S`.
Regularity on a product leaves values outside it arbitrary. In particular
on the empty product it accepts any function, while `Poisson_meas` would
force every such slice to be Borel on the full interval.
[IntervalBorel](../LiYau/IntervalBorel.lean) instead proves `accepts_extension`
for canonical zero extensions. This class satisfies PHI, PE, local Li–Yau,
Poisson measurability, restriction and local energy finiteness.
The interval `linkKernel` uses this Borel class.

### Time regularity on open sets

[`Interval.gevrey_version`](../LiYau/IntervalGevrey.lean) starts with
`form.Weak I U u` and almost-everywhere nonnegativity on the open product.
It gives a nonnegative weak representative $v$ with jointly continuous time
derivatives of all orders. On the half-cylinder inside each closed cylinder
of radius $r$ in the product, the same $M$ works for every $k\ge 0$ in

$$
 |\partial_t^k v| \le M
 \left(32 e^2\theta_0(3,e^{2162})/r^2\right)^k (k!)^2.
$$

[`Interval.time_regular`](../LiYau/IntervalTimeRegularity.lean) and
`Interval.time_gevrey` also apply to signed weak solutions given a continuous
version. [FormTimeSmooth](../LiYau/FormTimeSmooth.lean) passes successive time
derivatives through locally uniform approximation. [FormTimeBounds](../LiYau/FormTimeBounds.lean)
applies the first-derivative estimate on nested cylinders.
