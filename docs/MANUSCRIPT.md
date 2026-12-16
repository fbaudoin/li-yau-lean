# Comparing the paper with Lean

The [source](../paper/li-yau.tex) and
[PDF](../paper/li-yau.pdf) of *Li–Yau inequalities on
Dirichlet spaces* determine the labels and numbering below. The
[index](#statement-index) links the 28 main theorem, theorem, proposition
and corollary environments to Lean. The comparisons for [A and B](#a-and-b),
[C and D](#c-and-d) and [E](#e) give more detail about quantifiers and hypotheses.

This is an AI-assisted comparison of sources. Lean checks the formal statements.
Whether those statements capture the intended mathematics calls for mathematical
review. The index does not claim independent proofs of every intermediate
lemma, citation or remark. See [specific qualifications](#intermediate-results)
and the [referee checklist](#checks-for-an-external-referee).

## What is assumed

Read [MainTheorems](../LiYau/MainTheorems.lean) with the following dictionary.

* **Setting and normalization.** [FormData](../LiYau/Form/Weak.lean) uses a real normed
  space F with a continuous map into real L² and a continuous bilinear energy.
  [IsDirichlet](../LiYau/Form/Dirichlet.lean) imposes injectivity, dense range, symmetry,
  nonnegativity, the graph norm identity, Markov truncation, density of the continuous
  compact core in both norms and strong locality. Completeness of F supplies closedness.
  The energy of a function equals the integral of its energy density, with no factor of two.
* **Assumption 1.1(a).** [EnergyDominant](../LiYau/Form/GammaCore.lean) requires
  absolute continuity on the continuous compact core. This follows by restriction from
  the paper's all-domain assumption. The library then extends the densities to the domain
  and localizes them. This direction suffices to apply the formal results to the paper.
* **Assumption 1.1(b).** The ambient metric induces the given topology.
  [Intrinsic](../LiYau/Form/IntrinsicMetric.lean) identifies each distance with the
  least upper bound of differences of admissible functions. Finiteness is built into
  MetricSpace. Completeness of X is separate. The metric space is locally compact,
  second countable and Borel, with regular σ-finite measure positive on open sets.
  Second countability follows from separable metrizability and σ-finiteness follows
  from local compactness, second countability and Radon finiteness on compact sets.
  Properness and geodesics follow from the intrinsic hypotheses. Some implications
  extend to a singleton. The paper excludes it, and nontriviality is essential for
  the sharp positive eigenvalue assertion.
* **Assumption 1.1(c).** The five fields of `FormData.IsDirichlet.Kernel` are
  strict positivity, symmetry, joint spatial continuity at each positive time,
  pointwise Chapman–Kolmogorov and almost-everywhere representation of the form
  heat flow on L². Values are real. No conservation, Gaussian estimate, time
  derivative bound or Poincaré inequality is supplied here.
* **Definition of LY.** [HasLY](../LiYau/Form/IntrinsicLY.lean) fixes t > 0 and x
  before the exceptional set in y. It uses ∂ₜp/p, which is ∂ₜ log p by positivity
  and positive-time differentiability. The implications in A and B require δ > 0.
  [Lemma 2.11](../LiYau/MainTheorems.lean#L36) forces δ ≥ 1 on every space with
  two distinct points, even when the estimate holds only for 0 < t < T.
  [Main.one_le_delta](../LiYau/MainTheorems.lean#L57) applies this to `HasLY`.
  [Main.subsingleton_of_delta_lt_one](../LiYau/MainTheorems.lean#L65) handles
  spaces of arbitrary cardinality. C and D quantify over δ ≥ 1.
* **Local data.** [LocalDomain](../LiYau/Form/LocalDomain.lean) asks for a form lift
  almost everywhere on an open neighborhood of each point. The union gives an
  open neighborhood of a compact set. Compactly supported cutoffs allow patching
  over relatively compact open subsets. A real function outside that neighborhood
  can be extended arbitrarily. [localGamma](../LiYau/Form/LocalGamma.lean#L17)
  extends the density by zero outside the union of open patches with a form
  representative up to an additive constant. A gradient upper bound alone
  therefore cannot certify membership. See the [domain tests](../tools/CheckDomains.lean).
* **Weak solutions.** In [Weak](../LiYau/Form/Weak.lean), measurability is imposed
  on the zero extension of the cylinder restriction. L² form lifts are needed only
  locally. Extending a lift by zero off its compact time interval gives the global
  integrability required of that lift. The equation pairs ζ′ with mass and ζ with
  energy, with the sign corresponding to the nonpositive generator. Compact test
  supports fit into the smaller time and space patches. Positivity is a product
  almost-everywhere condition. A [closed cylinder](../LiYau/Form/Strip.lean)
  requires a weak solution on a surrounding open product.

## A and B

| Clause | Check against the paper |
|---|---|
| A(a) | `A_conservative` integrates the row to one for every x and every positive t. |
| A(b) | `A_volume` uses 0 < r ≤ R, exponent 2A/δ and exponential exp(√Λ R). `A_entropy` gives the eventual bound for every ε > 0. `A_limsup` gives the literal limsup via [entropy_sq](../LiYau/Form/EntropyRate.lean). |
| A(c) | `A_gaussian` gives both pointwise estimates using the geometric mean of the √t ball volumes. The lower exponent has a negative defect term. The upper exponent has εΛt and denominator (4+ε)t. Only the upper prefactor uses ε. |
| A(d) | `A_poincare` has the same open ball and normalization on each side, for real 1 ≤ q < ∞. The function is local on the closure. The constant `ballConstant` is independent of q. Extended integrals also allow infinite right sides. The paper imposes finiteness. |
| B(a) | [B_kernel_with_domain](../LiYau/MainTheorems.lean#L120) gives membership of each column in the local domain on X and fixes t and y before almost every x. The volume is centered at y. The prefactor includes 1/√t. |
| B(b) | [B_semigroup_with_domain](../LiYau/MainTheorems.lean#L129) gives local membership on X for every representative of the L² image of a form element and for its heat average. The integral of the square root is on the right, with C exp(CΛt). The exceptional set can depend on t and the datum. The [domain extension](../LiYau/Form/IntrinsicBF.lean) uses graph-norm approximation. |

Both clauses of B use the same `CBmain A δ (thetaA A)`, bounded below by
one in [MainForms](../LiYau/MainForms.lean). For A the various upper constants
can be enlarged to a common maximum. Their formulas contain no space parameters.

## C and D

For a finite positive scale use S = {R₀}. For the infinite scale use S = univ.
[UniformLY](../LiYau/Form/UniformLY.lean) quantifies the constants before every
positive R in S. At fixed R the cost is A/t + A/R² for **all** t > 0.
`LY_infinite_iff` removes the defect. For the other conditions every finite
radius or time fits into a sufficiently large R. Choosing R separately for
each test leaves the constants unchanged.

* **C(ii).** [UniformElliptic](../LiYau/Form/UniformII.lean) includes doubling,
  the same-ball squared Poincaré inequality and [HasCY](../LiYau/Form/ChengYau.lean#L26).
  For u weakly harmonic and positive almost everywhere on 2B, the conclusion
  gives both log u ∈ 𝓕_loc(2B) and the gradient bound on B. The proof obtains
  [weak Harnack](../LiYau/Form/WBEElliptic.lean#L48) from condition (iii).
  [hasCY_iff_bound](../LiYau/Form/EllipticWBE.lean#L89) shows that the previous
  bound-only formulation is equivalent at the same constant under the other
  hypotheses of C(ii). This argument does not require the separate theorem
  deriving weak Harnack from doubling and Poincaré alone.
* **C(iii).** The compact Borel tests in `HasWBE` use a pointwise bound M.
  `C_essential` proves equivalence with the essential-bound version for bounded
  L² inputs. Bounded compactly supported data are in L². The converse in that
  theorem returns to the compact tests. Doubling stays in both formulations.
* **C(iv–vi).** [Gradient predicates](../LiYau/Form/IntrinsicC.lean) use 0 < t ≤ R².
  The Gaussian bound includes local membership of each column on X and uses the pole volume. The first-power and squared estimates
  use the whole form domain. The squared coefficient is C². For a common constant
  C ≥ 1 this is interchangeable with the paper's C by enlarging the constant,
  including the doubling constant. No implication drops doubling.
* **C, final sentence.** `C_strip` and `C_forever` use the same A, Λ and δ as
  the kernel. Substitute Λ = A/R₀² or 0 respectively for finite or infinite
  **spatial** scale. The **time** horizon is independent. A single representative
  works on the infinite strip. [SolutionLY](../LiYau/Form/IntrinsicLY.lean#L20)
  requires strict positivity and joint continuity of all time derivatives,
  including orders zero and one. Agreement with the input holds almost
  everywhere. For this version the inequality holds at **each** positive
  time before the horizon, almost everywhere in space. The exceptional
  spatial set may depend on the time.
* **D(a).** `D_essential` retains one 0 < α ≤ 1 and two constants across scales.
  [WeakPHI](../LiYau/Form/Harnack.lean) compares almost every early point with
  almost every late point, the essential sup/inf formulation. The Poisson estimate
  uses essential bounds on both f and g on 2B, with costs M/r and rN on B.
  The reverse implication specializes to pointwise bounded representatives.
* **D(b).** `D_regular` identifies [smooth patch lifts](../LiYau/Form/ClassicalOn.lean)
  with the paper's [Lipschitz cutoff definition](../LiYau/Form/Caloric.lean) in
  both directions. [CondHG](../LiYau/Characterization.lean) uses nonnegative
  continuous versions, b√h ≤ R, the two times s−h and s, and the later value
  at y in the gradient bound on the ball of radius η√h.
* **D(c).** [LocLY](../LiYau/TheoremD.lean) includes the top time and excludes
  the lower endpoint t−r²/16. The spatial radius is r/4. The condition applies
  to every positive regular solution on a neighborhood.
* **D, final sentence.** `D_weak` chooses A and δ before the radius and uses
  them for both regular and weak solutions. The weak version is positive and
  continuous with jointly continuous time derivative on the open interior.
  A [measurable density](../LiYau/Form/LogLimit.lean) agrees with the slice
  density for almost every time and then almost every point. The estimate
  is product almost everywhere. Omitting the top slice has zero product measure.

**Dependence across spaces.** [Main.CD_family](../LiYau/AcrossSpaces.lean#L357)
puts each existential choice before every member of an arbitrary family of
spaces, forms, kernels and radii. To fix input parameters, take the set of
all tests satisfying the input inequalities with those parameters. The same
output witnesses then work for the entire set. This argument also covers an
empty family. [Book.Family](../LiYau/Book/Family.lean) supplies a nonempty family
and proves its optimal common time coefficient. The older C and D statements
remain useful for a fixed space. [Main.hub_costs](../LiYau/AcrossSpaces.lean#L373)
chooses C and δ from the Harnack and essential Poisson bounds before the
space, kernel and radius. It gives the same pair for both cylinder conclusions
and the kernel bound C(4/t + 1/R²). The [proof guide](BLUEPRINT.md) traces the costs.

## E

The bracket condition is explicit in [Hormander](../LiYau/Lie/Hormander.lean).
Theorem E explicitly requires left-invariant fields generating the Lie
algebra. Lean uses the Lie span of a finite family. The group is preconnected and has an
identity, hence connected. Growth is tested for R ≥ 1 at the identity with
the generated metric and left Haar volume. `E` gives a time-independent C ≥ 1.
[GradientEstimate](../LiYau/Lie/GroupGradient.lean) gives every point for smooth
compactly supported data and almost every point for arbitrary form-domain data.
`E_carnot` uses simple connectivity and an internal stratification, indexed
from zero, whose first layer is spanned by the chosen family. The cost uses
only the weighted dimension. An orthonormal basis of the first layer is a
special case. The finite-defect connected-group theorem is a separate result.

## Intermediate results

* **Lemma 2.5(a), kernel gradients.** [Kernel.kernel_gradient_version](../LiYau/KernelGradientVersion.lean)
  supplies one nonnegative Borel function at each positive time. Its section
  agrees with the gradient norm for **every** pole, almost everywhere in the
  other variable. The exceptional set can depend on the pole. The proof uses
  [slope_version](../LiYau/Form/KernelSlope.lean#L45) and
  [parametric_L2_version](../LiYau/L2Version.lean#L36), then proves uniqueness
  up to a product-null set by Fubini. The [adapter](../LiYau/Form/TKernel.lean)
  passes only the weaker almost-every-pole property to `TKernel.Gk_version`.
  For parts (b) and (c), [grad_rep_cpt](../LiYau/TheoremB.lean#L740)
  bounds the gradient by an extended integral for compactly supported data.
  [grad_rep](../LiYau/TheoremB.lean#L770) uses integrable domination on
  a bounded open set to give a real integral for bounded data.
* **Lemma 4.1, interpolation.** The paper treats a general twice continuously
  differentiable Φ whose second derivative has one sign. The Lean proofs use
  [quadratic variance](../LiYau/Variance.lean) and
  [regularized entropy](../LiYau/LogTimeUpper.lean). These supply the cases
  used in the arguments. There is no claim here of a single theorem for
  general Φ. The measurable choice for continuous L² paths is available
  independently in [L2Version](../LiYau/L2Version.lean).
* **Lemma 6.2(c), harmonic functions.** The pointwise comparison concerns
  the continuous representative. [stationary_positive](../LiYau/Form/Stationary.lean)
  supplies that version from weak Harnack. [wbe_cheng_yau](../LiYau/Form/ChengYau.lean)
  uses it locally and transfers the almost-everywhere bound to the given function.
  [harmonic_log_local](../LiYau/Form/ChengYau.lean#L46) transfers logarithmic
  domain membership on the entire open set using the local chain rule.
* **Corollaries 7.2–7.3.** In [Symbol.Corollaries](../LiYau/Symbol/Corollaries.lean),
  N is a positive real number. The hypotheses include conservation, commutation,
  gradient bounds and a smooth form kernel. The curvature argument of `CD`
  is −ρ₁, giving the defect A max(0, −ρ₁). The introduction now states the
  standing hypotheses and finite dimension explicitly.
* **Theorem 8.2, finite diameter.** [all_radii](../LiYau/Tree/Ahlfors.lean)
  extends the linear upper bound beyond the diameter using the finite measure
  of a compact ball containing the space and the positive distance between
  two distinct points. This is the step needed to apply `scale_iff` to a
  bounded real tree.

## Statement index

Each row names one primary audited declaration and relevant supporting results
under `LiYau`. A row can use a combination of lemmas. The index distinguishes
mathematical consequences from the manuscript's choice of proof. The first column uses the PDF numbering.
The links open the corresponding declarations in the source files.

| Paper | TeX label | Primary declaration | Scope and supporting results |
|---|---|---|---|
| A | `thm:geometry` | [`Main.A_volume`](../LiYau/MainTheorems.lean#L74) | A(a–d) above, including the limsup. |
| B | `thm:main-semigroup-gradient` | [`Main.B_semigroup_with_domain`](../LiYau/MainTheorems.lean#L129) | Pair with B_kernel_with_domain for the common constant. Both include domain membership. |
| C | `thm:elliptic-LY` | [`Main.C`](../LiYau/MainTheorems.lean#L140) | Six conditions. See C_essential, C_strip and C_forever for representatives and CD_family for uniformity across spaces. |
| D | `thm:local-characterizations` | [`Main.D`](../LiYau/MainTheorems.lean#L148) | See D_regular, D_essential and D_weak above. |
| E | `thm:intro-Li` | [`Main.E`](../LiYau/MainTheorems.lean#L296) | See E_carnot for dimension dependence. |
| 2.8 | `cor:kernel-Harnack` | [`HeatKernelSpace.LY_iff_kernel_harnack`](../LiYau/HeatKernel.lean#L93) | Use intrinsicHeat and intrinsicHeat_LY_iff. Positivity identifies the logarithmic inequality with the displayed bound. Symmetry interchanges variables. |
| 3.2 | `cor:SD-LY` | [`TKernel.smoothing`](../LiYau/ThmC.lean#L116) | The stated square root of Λ+A/t multiplies any pointwise bound. For a bounded Borel function clip on a null set at its essential supremum. The heat integrals are unchanged. |
| 3.4 | `prop:ana-moment` | [`GradientKernel.moment`](../LiYau/Moment.lean#L213) | First distance moment. Conservation is also exposed in A_conservative. |
| 4.6 | `cor:score` | [`FormData.IsDirichlet.Kernel.score_bound`](../LiYau/Form/Score.lean#L25) | Square-root bound for every t > 0 and x, then almost every y. The constant depends only on A and δ. The proof uses [EntropyKernel.score](../LiYau/LogTimeUpper.lean#L695) with θ = thetaA A. Symmetry gives the other variable. |
| 4.9 | `prop:positive` | [`Main.C_strip`](../LiYau/MainTheorems.lean#L155) | Also C_forever and the unique initial measure in Kernel.positive_trace. |
| 4.10 | `prop:compact-abstract` | [`FormData.IsDirichlet.Kernel.compact_abstract`](../LiYau/Form/SharpDecay.lean#L59) | Compact nontrivial space, short times including t₀. Same δ at zero defect and a least positive spectral value equal to the greatest decay rate. |
| 5.3 | `prop:local-mechanism` | [`FormData.IsDirichlet.compact_mechanism`](../LiYau/Compact/Cylinder.lean#L109) | H and G on subcylinders of one compact cylinder. The proof derives the integral estimate and chain rule. No completeness assumption on X. |
| 5.5 | `prop:hub-LY` | [`Main.hub_costs`](../LiYau/AcrossSpaces.lean#L373) | One pair works for regular and weak solutions and the kernel with factor 4/t + 1/R². The constants precede the space and radius. |
| 6.5 | `prop:semigroup-PI` | [`FormData.IsDirichlet.Kernel.wbe_poincare`](../LiYau/Form/WBEReps.lean#L27) | Doubling and weak smoothing at the original scale, with no Gaussian input. |
| 6.7 | `prop:smoothing-poisson` | [`FormData.IsDirichlet.Kernel.wbe_poisson_ae`](../LiYau/Form/WBEPE.lean#L28) | Set r = ρ/2. Absorb the numerical factor 2 into the estimate. Both input bounds are essential. |
| 6.8 | `prop:local-poisson` | [`FormData.IsDirichlet.Kernel.elliptic_to_wbe`](../LiYau/Form/EllipticWBE.lean#L74) | Compose with wbe_poisson_ae. This avoids the historical unrestricted replacement axiom. |
| 6.9 | `cor:bounded-time-change` | [`Weight.bounded_time_change`](../LiYau/Weight/Corollary.lean#L28) | The constructed kernel works at aR₀. The costs use b/a. See bounded_time_change_global and scale_invariant_iff. |
| 7.1 | `prop:intrinsic-id` | [`DiffusionSymbol.intrinsic`](../LiYau/Symbol/Metric.lean#L45) | Smooth density, finite polar distance inducing the topology. The vector-field version is separate. |
| 7.2 | `cor:BG-LY` | [`DiffusionSymbol.cd_li_yau`](../LiYau/Symbol/Corollaries.lean#L35) | Assumes conservation, commutation and gradient bounds. The defect is A max(0, −ρ₁). |
| 7.3 | `cor:BG-Poincare` | [`DiffusionSymbol.cd_poincare`](../LiYau/Symbol/Corollaries.lean#L42) | Smooth near the closed ball. See cd_uniform for nonnegative curvature. |
| 7.5 | `prop:Hormander-local-LY` | [`VectorForm.SmoothDensity.local_hormander`](../LiYau/Vector/HormanderAll.lean#L29) | LocalEstimate uses classical solutions. [local_weak_hormander](../LiYau/Vector/OpenHormander.lean) treats weak solutions on open products, with a continuous representative. |
| 7.6 | `thm:compact-LY` | [`VectorForm.SmoothDensity.compact_hormander`](../LiYau/Vector/HormanderAll.lean#L50) | Compact case, smooth kernel and sharp decay via the form theorem. |
| 7.7 | `prop:homogeneous-LY` | [`VectorForm.weighted_all`](../LiYau/Vector/WeightedAll.lean#L15) | Positive integer weights, degree one and full bracket rank at zero. AllScales and Estimates encode the two conclusions. |
| 7.10 | `thm:Lie-groups` | [`Horizontal.Hormander.characterization`](../LiYau/Lie/Characterization.lean#L36) | Pair with estimates for finite defect and entropy for the lower bound on defect. Polynomial growth is a polynomial upper bound. |
| 7.12 | `prop:Carnot-LY` | [`Horizontal.Stratification.local_cylinder`](../LiYau/CarnotTheorem.lean#L30) | Classical positive solutions. See estimates for the kernel with coefficient 4 times the local cost. |
| 7.13 | `cor:poly-gradient` | [`Horizontal.Hormander.gradient`](../LiYau/Lie/GroupGradient.lean#L50) | General time-dependent bound. See Main.E and E_carnot for the two constant bounds. |
| 8.2 | `thm:tree-linear` | [`Tree.Atlas.li_yau`](../LiYau/Tree/Linear.lean#L36) | A local tree admits a countable segment atlas. LinearGrowth tests up to 2R₀. The converse and scale_iff require the real-tree four-point condition. |
| 8.5 | `prop:euclidean-books` | [`Book.euclidean_books`](../LiYau/Book/Theorem.lean#L36) | The formal result includes N = 2 as well as N ≥ 3. Page dimension is d+1. The least time coefficient is (N−1)² for both kernel and weak estimates. |

## Checks for an external referee

Use [the paper audit](RELEASE.md#choose-a-verification-scope) for every row of
the index. The smaller main audit covers A–E and their dependencies.

1. Check the generated-metric and Haar-volume conventions at E against the
   intended polynomial growth condition, including the Carnot normalization.
2. Check the quantitative witnesses in C and D against the paper's use of
   “depending only on”, including the radius loss α in D(a).
3. Review the compact-support and representative conventions for weak solutions
   and the regularity used to pass from weak to classical solutions in the smooth
   applications. Read the classical cylinder statement alongside the regularity
   theorems that justify this passage.
4. Distinguish the BG standing assumptions from a possible future theorem
   deriving them in full generality. The latter is outside this release.
