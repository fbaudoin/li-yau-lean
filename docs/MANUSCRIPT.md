# Mathematical audit of the December manuscript

The reference is [Li_Yau_formalized.tex](../tex%20version/Li_Yau_formalized.tex).
This is a source comparison by the coding assistant. An external referee has yet to review it.
The detailed comparison covers the five main theorems. The [index](#statement-index)
also identifies the proof routes and qualifications for the other 23 theorem,
proposition and corollary environments. Individual lemmas, historical arguments,
literature attributions and explanatory remarks have not all been independently checked.

## What is assumed

Read [MainTheorems](../LiYau/MainTheorems.lean) with the following dictionary.

* **Setting and normalization.** [FormData](../LiYau/FormWeak.lean) uses a real normed
  space F with a continuous map into real L² and a continuous bilinear energy.
  [IsDirichlet](../LiYau/FormDirichlet.lean) imposes injectivity, dense range, symmetry,
  nonnegativity, the graph norm identity, Markov truncation, density of the continuous
  compact core in both norms and strong locality. Completeness of F supplies closedness.
  The energy of a function equals the integral of its energy density, with no factor of two.
* **Assumption 1.1(a).** [EnergyDominant](../LiYau/FormGammaCore.lean) requires
  absolute continuity on the continuous compact core. This follows by restriction from
  the paper's all-domain assumption. The library then extends the densities to the domain
  and localizes them. This direction suffices to apply the formal results to the paper.
* **Assumption 1.1(b).** The ambient metric induces the given topology.
  [Intrinsic](../LiYau/FormIntrinsicMetric.lean) identifies each distance with the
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
* **Definition of LY.** [HasLY](../LiYau/FormIntrinsicLY.lean) fixes t > 0 and x
  before the exceptional set in y. It uses ∂ₜp/p, which is ∂ₜ log p by positivity
  and positive-time differentiability. The inequalities in A and B accept δ > 0,
  covering the required δ ≥ 1. C and D retain δ ≥ 1 in the existential statements.
* **Local data.** [LocalDomain](../LiYau/FormLocalDomain.lean) asks for a form lift
  almost everywhere on an open neighborhood of each point. The union gives an
  open neighborhood of a compact set. Compactly supported cutoffs allow patching
  over relatively compact open subsets. A real function outside that neighborhood
  can be extended arbitrarily. All density comparisons are local and almost everywhere.
* **Weak solutions.** In [Weak](../LiYau/FormWeak.lean), measurability is imposed
  on the zero extension of the cylinder restriction. L² form lifts are needed only
  locally. Extending a lift by zero off its compact time interval gives the global
  integrability required of that lift. The equation pairs ζ′ with mass and ζ with
  energy, with the sign corresponding to the nonpositive generator. Compact test
  supports fit into the smaller time and space patches. Positivity is a product
  almost-everywhere condition. A [closed cylinder](../LiYau/FormStrip.lean)
  requires a weak solution on a surrounding open product.

## A and B

| Clause | Check against the paper |
|---|---|
| A(a) | `A_conservative` integrates the row to one for every x and every positive t. |
| A(b) | `A_volume` uses 0 < r ≤ R, exponent 2A/δ and exponential exp(√Λ R). `A_entropy` gives the eventual bound for every ε > 0. `A_limsup` gives the literal limsup via [entropy_sq](../LiYau/FormEntropyRate.lean). |
| A(c) | `A_gaussian` gives both pointwise estimates using the geometric mean of the √t ball volumes. The lower exponent has a negative defect term. The upper exponent has εΛt and denominator (4+ε)t. Only the upper prefactor uses ε. |
| A(d) | `A_poincare` has the same open ball and normalization on each side, for real 1 ≤ q < ∞. The function is local on the closure. The constant `ballConstant` is independent of q. Extended integrals also allow infinite right sides. The paper imposes finiteness. |
| B(a) | `B_kernel` fixes t and y before almost every x. The volume is centered at y. The prefactor includes 1/√t. |
| B(b) | `B_domain` accepts every representative of the L² image of a form element. The integral of the square root is on the right, with C exp(CΛt). The exceptional set can depend on t and the datum. The [domain extension](../LiYau/FormIntrinsicBF.lean) uses graph-norm approximation. |

Both clauses of B use the same `CBmain A δ (thetaA A)`, bounded below by
one in [MainForms](../LiYau/MainForms.lean). For A the various upper constants
can be enlarged to a common maximum. Their formulas contain no space parameters.

## C and D

For a finite positive scale use S = {R₀}. For the infinite scale use S = univ.
[UniformLY](../LiYau/FormUniformLY.lean) quantifies the constants before every
positive R in S. At fixed R the cost is A/t + A/R² for **all** t > 0.
`LY_infinite_iff` removes the defect. For the other conditions every finite
radius or time fits into a sufficiently large R. Choosing R separately for
each test leaves the constants unchanged.

* **C(ii).** [UniformElliptic](../LiYau/FormUniformII.lean) includes doubling,
  the same-ball squared Poincaré inequality and the [log-gradient bound](../LiYau/FormChengYau.lean)
  on B for a positive weakly harmonic function on 2B.
* **C(iii).** The compact Borel tests in `HasWBE` use a pointwise bound M.
  `C_essential` proves equivalence with the essential-bound version for bounded
  L² inputs. Bounded compactly supported data are in L². The converse in that
  theorem returns to the compact tests. Doubling stays in both formulations.
* **C(iv–vi).** [Gradient predicates](../LiYau/FormIntrinsicC.lean) use 0 < t ≤ R².
  The Gaussian bound uses the pole volume. The first-power and squared estimates
  use the whole form domain. The squared coefficient is C². For a common constant
  C ≥ 1 this is interchangeable with the paper's C by enlarging the constant,
  including the doubling constant. No implication drops doubling.
* **C, final sentence.** `C_strip` and `C_forever` use the same A, Λ and δ as
  the kernel. Substitute Λ = A/R₀² or 0 respectively for finite or infinite
  **spatial** scale. The **time** horizon is independent. A single representative
  works on the infinite strip. Agreement is almost everywhere, while the
  inequality for that representative holds at each positive time before the
  horizon, almost everywhere in space.
* **D(a).** `D_essential` retains one 0 < α ≤ 1 and two constants across scales.
  [WeakPHI](../LiYau/FormHarnack.lean) compares almost every early point with
  almost every late point, the essential sup/inf formulation. The Poisson estimate
  uses essential bounds on both f and g on 2B, with costs M/r and rN on B.
  The reverse implication specializes to pointwise bounded representatives.
* **D(b).** `D_regular` identifies [smooth patch lifts](../LiYau/FormClassicalOn.lean)
  with the paper's [Lipschitz cutoff definition](../LiYau/FormCaloric.lean) in
  both directions. [CondHG](../LiYau/Characterization.lean) uses nonnegative
  continuous versions, b√h ≤ R, the two times s−h and s, and the later value
  at y in the gradient bound on the ball of radius η√h.
* **D(c).** [LocLY](../LiYau/TheoremD.lean) includes the top time and excludes
  the lower endpoint t−r²/16. The spatial radius is r/4. The condition applies
  to every positive regular solution on a neighborhood.
* **D, final sentence.** `D_weak` chooses A and δ before the radius and uses
  them for both regular and weak solutions. The weak version is positive and
  continuous with jointly continuous time derivative on the open interior.
  A [measurable density](../LiYau/FormLogLimit.lean) agrees with the slice
  density for almost every time and then almost every point. The estimate
  is product almost everywhere. Omitting the top slice has zero product measure.

**Dependence across spaces.** [Main.CD_family](../LiYau/AcrossSpaces.lean)
puts each existential choice before every member of an arbitrary family of
spaces, forms, kernels and radii. To fix input parameters, take the set of
all tests satisfying the input inequalities with those parameters. The same
output witnesses then work for the entire set. This argument also covers an
empty family. [BookFamily](../LiYau/BookFamily.lean) supplies a nonempty family
and proves its optimal common time coefficient. The older C and D statements
remain useful for a fixed space. The [blueprint](BLUEPRINT.md) traces the costs.

## E

The bracket condition is explicit in [Hormander](../LiYau/LieHormander.lean).
The paragraph immediately preceding Theorem E defines the horizontal gradient
using left-invariant fields generating the Lie algebra. The Lean statement
makes this context explicit via the Lie span of a finite family. The group is preconnected and has an
identity, hence connected. Growth is tested for R ≥ 1 at the identity with
the generated metric and left Haar volume. `E` gives a time-independent C ≥ 1.
[GradientEstimate](../LiYau/LieGroupGradient.lean) gives every point for smooth
compactly supported data and almost every point for arbitrary form-domain data.
`E_carnot` uses simple connectivity and an internal stratification, indexed
from zero, whose first layer is spanned by the chosen family. The cost uses
only the weighted dimension. An orthonormal basis of the first layer is a
special case. The finite-defect connected-group theorem is a separate result.

## Statement index

Each row names one primary audited declaration and relevant supporting results
under `LiYau`. A row can use a combination of lemmas. The index distinguishes
mathematical consequences from the manuscript's choice of proof.

| Paper label | Primary declaration | Scope and supporting route |
|---|---|---|
| `thm:geometry` | `Main.A_volume` | A(a–d) above, including the limsup. |
| `thm:main-semigroup-gradient` | `Main.B_domain` | Pair with B_kernel for the common constant. |
| `thm:elliptic-LY` | `Main.C` | Six conditions. See C_essential, C_strip and C_forever for the representative issues. |
| `thm:local-characterizations` | `Main.D` | See D_regular, D_essential and D_weak above. |
| `thm:intro-Li` | `Main.E` | See E_carnot for dimension dependence. |
| `cor:kernel-Harnack` | `HeatKernelSpace.LY_iff_kernel_harnack` | Use intrinsicHeat and intrinsicHeat_LY_iff. Symmetry interchanges variables. |
| `cor:SD-LY` | `TKernel.smoothing` | The stated square root of Λ+A/t multiplies any pointwise bound. For a bounded Borel function clip on a null set at its essential supremum. The heat integrals are unchanged. |
| `prop:ana-moment` | `GradientKernel.moment` | First distance moment. Conservation is also exposed in A_conservative. |
| `cor:score` | `EntropyKernel.score` | Explicit squared estimate with logarithms. To recover the displayed order, use log(1+u) ≤ u ≤ (1+u²)/2 for u = √(Λt), then take square roots. |
| `prop:positive` | `Main.C_strip` | Also C_forever and the unique initial measure in Kernel.positive_trace. |
| `prop:compact-abstract` | `FormData.IsDirichlet.Kernel.compact_abstract` | Compact nontrivial space, short times including t₀. Same δ at zero defect and a least positive spectral value equal to the greatest decay rate. |
| `prop:local-mechanism` | `FormData.IsDirichlet.compact_mechanism` | H and G on subcylinders of one compact cylinder. The proof derives the integral estimate and chain rule. No completeness assumption on X. |
| `prop:hub-LY` | `Main.hub_costs` | One pair works for regular and weak solutions and the kernel with factor 4/t + 1/R². The constants precede the space and radius. |
| `prop:semigroup-PI` | `FormData.IsDirichlet.Kernel.wbe_poincare` | Doubling and weak smoothing at the original scale, with no Gaussian input. |
| `prop:smoothing-poisson` | `FormData.IsDirichlet.Kernel.wbe_poisson_ae` | Set r = ρ/2. Absorb the numerical factor 2 into the estimate. Both input bounds are essential. |
| `prop:local-poisson` | `FormData.IsDirichlet.Kernel.elliptic_to_wbe` | Compose with wbe_poisson_ae. This avoids the historical unrestricted replacement axiom. |
| `cor:bounded-time-change` | `Weight.bounded_time_change` | The constructed kernel works at aR₀. The costs use b/a. See bounded_time_change_global and scale_invariant_iff. |
| `prop:intrinsic-id` | `DiffusionSymbol.intrinsic` | Smooth density, finite polar distance inducing the topology. The vector-field version is separate. |
| `cor:BG-LY` | `DiffusionSymbol.cd_li_yau` | Includes conservation, commutation and gradient bounds. The cost is A max(0,−ρ₁). Check the curvature sign convention in SymbolCorollaries. |
| `cor:BG-Poincare` | `DiffusionSymbol.cd_poincare` | Smooth near the closed ball. See cd_uniform for nonnegative curvature. |
| `prop:Hormander-local-LY` | `VectorForm.SmoothDensity.local_hormander` | Compact sets with full bracket rank. LocalInterior and LocalEstimate use the classical solution convention. |
| `thm:compact-LY` | `VectorForm.SmoothDensity.compact_hormander` | Compact case, smooth kernel and sharp decay via the form theorem. |
| `prop:homogeneous-LY` | `VectorForm.weighted_all` | Positive integer weights, degree one and full bracket rank at zero. AllScales and Estimates encode the two conclusions. |
| `thm:Lie-groups` | `Horizontal.Hormander.characterization` | Pair with estimates for finite defect and entropy for the lower bound on defect. Polynomial growth is a polynomial upper bound. |
| `prop:Carnot-LY` | `Horizontal.Stratification.local_cylinder` | Classical positive solutions. See estimates for the kernel with coefficient 4 times the local cost. |
| `cor:poly-gradient` | `Horizontal.Hormander.gradient` | General time-dependent bound. See Main.E and E_carnot for the two constant bounds. |
| `thm:tree-linear` | `Tree.Atlas.li_yau` | A local tree admits a countable segment atlas. LinearGrowth tests up to 2R₀. The converse and scale_iff require the real-tree four-point condition. |
| `prop:euclidean-books` | `Book.euclidean_books` | The formal result includes N = 2 as well as N ≥ 3. Page dimension is d+1. The least time coefficient is (N−1)² for both kernel and weak estimates. |

## Checks for an external referee

1. Check the generated-metric and Haar-volume conventions at E against the
   intended polynomial growth condition, including the Carnot normalization.
2. Check the quantitative witnesses in C and D against the paper's use of
   “depending only on”, including the radius loss α in D(a).
3. Review the compact-support and representative conventions for weak solutions
   and the regularity used to pass from weak to classical solutions in the smooth
   applications. The latter passage should be read with the regularity theorems,
   rather than inferred from the classical cylinder statement alone.
4. Distinguish the BG standing assumptions from a possible future theorem
   deriving them in full generality. The latter is outside this release.
