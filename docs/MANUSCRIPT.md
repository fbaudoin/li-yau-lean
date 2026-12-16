# Comparing the paper with Lean

The [source](../paper/li-yau.tex) and
[PDF](../paper/li-yau.pdf) of *Li–Yau inequalities on
Dirichlet spaces* determine the labels and numbering below. This version of
the paper is archived at [doi:10.5281/zenodo.25274134](https://doi.org/10.5281/zenodo.25274134). The
[index](#statement-index) links the 28 main theorem, theorem, proposition
and corollary environments to Lean. The comparisons for [A and B](#a-and-b),
[C and D](#c-and-d) and [E](#e) give more detail about quantifiers and hypotheses.
The [definitions](#definitions-used-in-the-main-statements) behind the
statements of Theorems A–E are listed with their source lines.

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

## Definitions used in the main statements

To check that Theorems A–E say what the paper says, read
[MainTheorems](../LiYau/MainTheorems.lean) and [AcrossSpaces](../LiYau/AcrossSpaces.lean)
together with the definitions below. Each link opens the defining line.
The tables list the project definitions named in the 23 statements of
`MainTheorems`, and the main definitions that these unfold to. `AcrossSpaces`
restates the same conditions for a bundled space at the top of the file.
[CheckRoutes](../tools/CheckRoutes.lean) follows the complete chain through the
types of the statements. The remaining notions, such as measures, L² spaces,
manifolds and Lie groups, are Mathlib's.

**Setting: Assumption 1.1.**

| Definition | Meaning | Used in |
|---|---|---|
| [`FormData`](../LiYau/Form/Weak.lean#L20) | A real normed space F with a continuous linear map j : F → L²(μ) and a continuous bilinear energy ℰ on F. | all |
| [`IsDirichlet`](../LiYau/Form/Dirichlet.lean#L21) | j is injective with dense range. ℰ is symmetric and nonnegative, with ‖a‖² = ‖ja‖² + ℰ(a,a). The unit contraction maps F to F without increasing energy. Elements with a continuous compactly supported representative are dense in F, and their representatives are uniformly dense in C_c(X). ℰ is strongly local. | all |
| [`LocalDomain`](../LiYau/Form/LocalDomain.lean#L12) | f ∈ 𝓕_loc(U): every point of U has an open neighborhood on which f = ja μ-a.e. for some a ∈ F. | all |
| [`EnergyDominant`](../LiYau/Form/GammaCore.lean#L56) | The energy measure of each continuous compactly supported element of F is absolutely continuous with respect to μ. | all |
| [`formGamma`](../LiYau/Form/GammaGlobal.lean#L15) | A nonnegative version of the density Γ(u) for u ∈ F. | C_essential |
| [`localGamma`](../LiYau/Form/LocalGamma.lean#L76) | Γ(f) for f : X → ℝ. On an open set where f + c = ju a.e. for some u ∈ F and constant c it equals Γ(u) a.e. It is 0 off the union of these open sets. | all |
| [`Admissible`](../LiYau/Form/UnitCutoff.lean#L15) | f is continuous, f ∈ 𝓕_loc(X) and Γ(f) ≤ 1 a.e. | all |
| [`Intrinsic`](../LiYau/Form/IntrinsicMetric.lean#L17) | d(x,y) is the least upper bound of f(x) − f(y) over admissible f. | all |
| [`heat`](../LiYau/Form/Flow.lean#L77) | The L² heat semigroup P_t constructed from the form, as the limit of the flows of the approximating generators `approxGen r`. | all |
| [`Kernel`](../LiYau/Form/KernelRows.lean#L15) | p is positive, symmetric and continuous in (x,y) for each t > 0, satisfies Chapman–Kolmogorov, and P_t f = ∫ p_t(·,y) f(y) dμ(y) a.e. for every f ∈ L²(μ). | all |
| [`HasLY`](../LiYau/Form/IntrinsicLY.lean#L16) | LY(A, Λ, δ): for all t > 0 and x, for a.e. y, Γ(log p_t(x,·))(y) ≤ δ ∂_t p_t(x,y)/p_t(x,y) + Λ + A/t. | A, B, C |

**Theorems A and B.**

| Definition | Meaning | Used in |
|---|---|---|
| [`entropyRate`](../LiYau/Form/EntropyRate.lean#L13) | limsup of log μ(B(x,R))/R as R → ∞. | A_limsup |
| [`thetaA`](../LiYau/TheoremC.lean#L33) | min(1/4, 1/(64(A+1))), the auxiliary θ of Theorem A(b). | A, B |
| [`vg`](../LiYau/PoincareA.lean#L23) | The volume growth factor, an explicit function of A, δ and θ. | A_volume |
| [`GaussianKernel.CUeps`](../LiYau/GaussianUpper.lean#L148) | The prefactor of the Gaussian upper bound, an explicit function of A, δ and ε. | A_gaussian |
| [`ballConstant`](../LiYau/PoincareScale.lean#L34) | The Poincaré constant, an explicit function of A, δ and θ. | A_poincare |
| [`CBmain`](../LiYau/MainForms.lean#L156) | The constant of Theorem B, an explicit function of A, δ and θ, at least 1. | B |

**Theorem C.**

| Definition | Meaning | Used in |
|---|---|---|
| [`UniformLY`](../LiYau/Form/UniformLY.lean#L18) | (i): there are A > 0 and δ ≥ 1 with LY(A, A/R², δ) for every R ∈ S, R > 0. | C, D |
| [`VolumeBound`](../LiYau/Form/UniformLY.lean#L21) | μ(B(x,2r)) ≤ c μ(B(x,r)) for all x and 0 < r ≤ R. | C |
| [`UniformGradient`](../LiYau/Form/UniformLY.lean#L25) | There is C ≥ 1 such that, for every R ∈ S with R > 0, the volume bound and the condition P hold at scale R with constant C. | C |
| [`WeakPoisson`](../LiYau/Form/ClassicalOn.lean#L22) | Lf = g weakly on U: on each relatively compact open V ⊂ U, f = ja and g = b a.e. with a ∈ F, b ∈ L², and ℰ(a,φ) + ⟨b,φ⟩ = 0 for test elements φ supported in V. | C(ii), D_essential |
| [`HasPoincare`](../LiYau/Form/UniformII.lean#L18) | ∫_B (f − f_B)² dμ ≤ C r² ∫_B Γ(f) dμ for B = B(o,r), r ≤ R and f ∈ 𝓕_loc of the closed ball. | C(ii) |
| [`HasCY`](../LiYau/Form/ChengYau.lean#L26) | For r ≤ R and u weakly harmonic and a.e. positive on B(z,2r): log u ∈ 𝓕_loc(B(z,2r)) and √Γ(log u) ≤ C/r a.e. on B(z,r). | C(ii) |
| [`UniformElliptic`](../LiYau/Form/UniformII.lean#L25) | (ii): `UniformGradient` with `HasPoincare` and `HasCY`. | C(ii) |
| [`HasWBE`](../LiYau/Form/WBE.lean#L18) | (iii): √Γ(P_t g) ≤ C M/√t a.e. for 0 < t ≤ R² and Borel g with compact support and sup norm at most M. | C(iii) |
| [`HasGGB`](../LiYau/Form/IntrinsicC.lean#L20) | (iv): p_t(·,y) ∈ 𝓕_loc(X) and the Gaussian bound for √Γ(p_t(·,y)), for 0 < t ≤ R². | C(iv) |
| [`HasQBE`](../LiYau/Form/IntrinsicC.lean#L25) | (v): √Γ(P_t f) ≤ C P_t(√Γ(f)) a.e. for 0 < t ≤ R² and f ∈ F. | C(v) |
| [`HasQBE2`](../LiYau/Form/IntrinsicC.lean#L31) | (vi): Γ(P_t f) ≤ C² P_t(Γ(f)) a.e. for 0 < t ≤ R² and f ∈ F. | C(vi) |
| [`heatLift`](../LiYau/Form/HeatSmooth.lean#L55) | The element of F representing P_t f for f ∈ L²(μ) and t > 0. | C_essential |
| [`Weak`](../LiYau/Form/Weak.lean#L60) | Weak solution of the heat equation on I × U, tested on compact time windows and relatively compact open patches. | C, D |
| [`Positive`](../LiYau/Form/Weak.lean#L153) | v > 0 almost everywhere on K for dt ⊗ μ. | C, D |
| [`PositiveWeak`](../LiYau/Form/Strip.lean#L23) | A weak solution on (0,T) × X that is positive a.e. | C_strip |
| [`SolutionLY`](../LiYau/Form/IntrinsicLY.lean#L20) | w is a version of u on (0,T) × X, positive, with jointly continuous time derivatives of every order, log w_t ∈ 𝓕_loc(X) and Γ(log w_t) ≤ δ ∂_t w/w + Λ + A/t a.e. for every t ∈ (0,T). | C_strip, C_forever |

**Theorem D.**

| Definition | Meaning | Used in |
|---|---|---|
| [`cyl`](../LiYau/Temporal.lean#L27) | The closed cylinder [t − R², t] × closed ball of radius R. | D |
| [`ocyl`](../LiYau/TheoremDWeak.lean#L59) | The open cylinder (t − r², t) × B(x,r). | D_weak |
| [`ClassicalOn`](../LiYau/Form/ClassicalOn.lean#L13) | v has continuous time derivatives of every order on I × U, the first being vt. On each relatively compact open V ⊂ U there is a smooth g : I → F with g(t) = v(t,·) a.e. on V and ⟨∂_t g(t), φ⟩ + ℰ(g(t), φ) = 0 for test elements φ supported in V. | D_regular |
| [`RegularOn`](../LiYau/Form/Caloric.lean#L17) | The paper's regular solutions: a weak solution with continuous time derivatives of every order and a smooth F-valued representative of χv for each compactly supported Lipschitz χ. | D_regular |
| [`solutionClass`](../LiYau/Form/SolClass.lean#L18) | Solutions in the sense of `ClassicalOn` on an open product neighborhood of a given set, with density `localGamma`. | D |
| [`WeakPHI`](../LiYau/Form/Harnack.lean#L18) | Parabolic Harnack inequality for nonnegative weak solutions near a closed cylinder of radius 2r, r ≤ r₀: a.e. early value is at most C times a.e. late value. | D(a) |
| [`SolClass.PE`](../LiYau/Hub.lean#L337) | If Lf = g on B(z,2r) with r ≤ r₀, f bounded by M and g bounded by M′ there, then √Γ(f) ≤ C(M/r + rM′) a.e. on B(z,r). | D(a) |
| [`SolClass.CondHG`](../LiYau/Characterization.lean#L26) | (H) and (G): for a nonnegative solution on the closed cylinder of radius b√h ≤ R₀ at (s,z), v(s−h,z) ≤ C_H v(s,z) and √Γ(v(s−h,·)) ≤ (C_G/√h) v(s,·) a.e. on B(z,η√h). | D(b) |
| [`SolClass.LocLY`](../LiYau/TheoremD.lean#L25) | For a positive solution on the closed cylinder of radius R ≤ R₀ at (t₀,x₀): Γ(log u_s) − δ ∂_s u/u ≤ C/R² a.e. on B(x₀,R/4), for t₀ − R²/16 < s ≤ t₀. | D(c) |
| [`UniformHub`](../LiYau/Form/UniformHub.lean#L18) | D(a) with constants α, H, E independent of R ∈ S. | D(a) |
| [`UniformHG`](../LiYau/Form/UniformD.lean#L21) | D(b) with constants independent of R ∈ S. | D(b) |
| [`UniformLocalLY`](../LiYau/Form/UniformD.lean#L18) | D(c) with constants independent of R ∈ S. | D(c) |
| [`Cylinder`](../LiYau/Form/Strip.lean#L19) | A weak solution on an open product neighborhood of the closed cylinder, positive a.e. on it. | D_weak |
| [`LogVersion`](../LiYau/Form/LogLimit.lean#L62) | g(t,·) = Γ(log v(t,·)) a.e. on V, for a.e. t ∈ J. | D_weak |
| [`intrinsicEnergy`](../LiYau/Form/IntrinsicEnergy.lean#L44) | The energy data (μ, Γ, 𝓕_loc) of the intrinsic form in the format of the abstract layer. | D_weak |

**Theorem E.**

| Definition | Meaning | Used in |
|---|---|---|
| [`Horizontal.Hormander`](../LiYau/Lie/Hormander.lean#L24) | The Lie subalgebra generated by the family V of left-invariant fields is the whole Lie algebra. | E |
| [`Horizontal.Generates`](../LiYau/Lie/Generation.lean#L19) | No proper subspace of the Lie algebra contains V and is stable under ad V_i for every i. | E |
| [`Horizontal.Generates.metric`](../LiYau/Lie/Generation.lean#L46) | The control distance of V as a metric structure inducing the manifold topology. | E, E_carnot |
| [`PolynomialGrowth`](../LiYau/Form/EntropyRate.lean#L16) | μ(B(x,R)) ≤ C R^d for all R ≥ 1, for some C > 0 and d ≥ 0. | E |
| [`Horizontal.Hormander.GradientEstimate`](../LiYau/Lie/GroupGradient.lean#L24) | The form of V has a kernel p with ‖∇_H P_t f‖(x) ≤ b(t) P_t(‖∇_H f‖)(x) for every x and smooth compactly supported f, and √Γ(P_t f) ≤ b(t) P_t(√Γ(f)) a.e. for f ∈ F. | E, E_carnot |
| [`Horizontal.Stratification`](../LiYau/CarnotLayers.lean#L11) | A decomposition of the Lie algebra into s layers. The first layer is the span of V and each next layer is spanned by brackets of the first layer with the previous one. | E_carnot |
| [`Horizontal.Stratification.dimension`](../LiYau/CarnotLayers.lean#L52) | The homogeneous dimension Σ (i+1) dim(layer i). | E_carnot |
| [`Kernel.homogeneousCost`](../LiYau/Group/Endpoint.lean#L55) | An explicit constant depending only on its argument, here the homogeneous dimension. | E_carnot |

**Uniformity across spaces.**

| Definition | Meaning | Used in |
|---|---|---|
| [`ScaleTest`](../LiYau/AcrossSpaces.lean#L17) | A space, form and kernel satisfying Assumption 1.1 together with a radius R > 0. | CD_family, hub_costs |

### Total functions and default values

Lean functions are total. Where the mathematical object does not exist they
return a default value. The following cases occur in the statements of
Theorems A–D. Each item gives the reason why the default value is not used.
For Theorem E, see [E](#e) and the first point of the
[referee checklist](#checks-for-an-external-referee).

* **Energy density.** [`localGamma`](../LiYau/Form/LocalGamma.lean#L76) vanishes
  outside the open set on which f is locally in the domain up to constants,
  by [`IsLocalGamma`](../LiYau/Form/LocalGamma.lean#L24). An upper bound for
  Γ(f) therefore does not give f ∈ 𝓕_loc. Membership is available wherever
  the paper asserts it. [`Kernel.log_local`](../LiYau/Form/IntrinsicHeat.lean#L62)
  proves log p_t(x,·) ∈ 𝓕_loc(X) for every kernel, so `HasLY` needs no
  membership clause. `Main.B_kernel_with_domain` and `Main.B_semigroup_with_domain`
  state membership in their first components. `HasCY`, `HasGGB` and `SolutionLY`
  contain it as a clause. For f ∈ L²(μ) and t > 0,
  [`Kernel.lift_version`](../LiYau/Form/AverageSlope.lean#L20) and
  [`j_heatLift`](../LiYau/Form/HeatSmooth.lean#L63) give P_t f ∈ F.
* **Time derivative.** `HasLY` uses `deriv (fun s => p s x y) t`, which is 0
  where s ↦ p_s(x,y) is not differentiable. Under `Kernel`,
  [`Kernel.point_deriv`](../LiYau/Form/KernelTime.lean#L37) gives derivatives
  of every order at each t > 0.
  [`Kernel.intrinsicHeat_LY_iff`](../LiYau/Form/IntrinsicHeat.lean#L72)
  identifies `HasLY` with Definition `def:LY` in the form
  [`HeatKernelSpace.LY`](../LiYau/HeatKernel.lean#L56), which contains the
  membership of log p_t(x,·) and the derivative ∂_t p as data. In `SolutionLY`
  the differentiability of the version w is a clause of the definition.
* **Logarithm, quotient and square root.** `Real.log` is applied to p_t(x,y) > 0,
  or to u > 0 a.e. in `HasCY`. The denominators p_t(x,y), t, r, R, δ and √t are
  positive. `√` is applied to Γ ≥ 0, by
  [`localGamma_nonneg`](../LiYau/Form/LocalGamma.lean#L81).
* **Volumes.** `(μ (ball x r)).toReal` and `μ.real` are 0 for a set of infinite
  measure. Balls have finite measure by
  [`intrinsic_ball_finite`](../LiYau/Form/IntrinsicHeat.lean#L29) and positive
  measure by the full support of μ. The same applies to the averages over balls
  in `A_poincare` and `HasPoincare`, where f is locally in the domain on the
  closed ball, a compact set, and is therefore square integrable on the ball.
* **Integrals.** The Bochner integral is 0 for a non-integrable function.
  The rows p_t(x,·) are in L²(μ) by [`Kernel.mem`](../LiYau/Form/KernelRows.lean#L37),
  so ∫ p_t(x,y) f(y) dμ(y) is a genuine integral for f ∈ L²(μ). The integrals
  that may be infinite are written as extended integrals `∫⁻`.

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

## Further statements of the paper

The following statements are not among the 28 indexed results, which are
the main theorem, theorem, proposition and corollary environments. Their
proofs belong to the library root [LiYau](../LiYau.lean) and lie outside
[LiYau.Paper](../LiYau/Paper.lean). The axiom checks cover them. The
dependency audit in [CheckRoutes](../tools/CheckRoutes.lean) does not start
from them.

| Paper | TeX label | Declaration | Content |
|---|---|---|---|
| 2.4 | `lem:kernel-from-VD-PI` | [`FormData.IsDirichlet.kernel_from_VD_PI`](../LiYau/Form/KernelExistence.lean#L28) | Assumption 1.1(a) on the core, 1.1(b), completeness, full support, volume doubling and the (2,2)-Poincaré inequality at radii up to one R > 0 give a kernel satisfying `Kernel`, jointly continuous in (t,x,y). The paper quotes the existence and regularity of the kernel from the literature. The Lean proof uses [Regular.Heat](../LiYau/Regular/Heat.lean) and the modules it imports. |
| Remark after C | | [`OU.counterexample`](../LiYau/OU/Counterexample.lean#L52) | On the Gaussian line the Mehler kernel satisfies `Kernel`, the metric is intrinsic and the semigroup is conservative. Conditions (iii), (v) and (vi) hold with constant 1 at every scale. The volume bound fails for every R > 0 and every C, and `HasLY` fails for all A, Λ and δ ≥ 0. See also [`OU.no_bound`](../LiYau/OU/Failure.lean#L39) and [`OU.volume_ratio`](../LiYau/OU/Doubling.lean#L15). |
| 7.9 | `ex:Grushin` | [`VectorForm.grushin_all`](../LiYau/Vector/Grushin.lean#L49) | The conclusions of Proposition 7.7 for ∂_x and x^k ∂_y on ℝ², for every k. [`VectorForm.martinet_all`](../LiYau/Vector/Martinet.lean#L53) treats ∂_x + ½ y^k ∂_z and ∂_y on ℝ³ for k ≥ 1. The flat Martinet structure is k = 2. |
| 8.4 | `ex:finite-graphs` | [`MetricGraph.Network.estimates`](../LiYau/Graph/Estimate.lean#L43) | The kernel and weak Li–Yau inequalities at zero defect for a connected metric graph with finitely many edges, with constants depending only on the number of edges. |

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
