# Historical interfaces and additional Lean names

The [manuscript index](MANUSCRIPT.md#statement-index) identifies the release
proofs. This page records earlier conditional arguments, the [field audit](#field-audit)
and [other declarations by paper label](#paper-labels-and-additional-lean-names).
The historical interfaces impose additional hypotheses. Some combinations
of these hypotheses exclude all nontrivial examples.

## The one-point model and its limits

`Model.consistent` realizes the original interfaces together on the one-point
space with Dirac measure, constant kernel 1 and zero energy. The model
lies outside the paper's two-point setting. The interval exposes an obstruction
to the original unrestricted Poisson extension law. The default Borel
scope requires a measurable replacement. Use the explicit `.unrestricted` scope only for historical comparisons.
Separately, `PoissonScope.noLinkAcceptsRegular` rules out combining
`LinkKernel` with `FormData.AcceptsRegular` on any nontrivial geodesic Borel metric space,
even after changing the default. Local regularity on the empty cylinder places no
restriction on an extension, whereas the slice rule would make it globally measurable.
[CheckRoutes](../tools/CheckRoutes.lean) checks that the current A–E proofs avoid these interfaces.

The direct weak-solution proofs are also instantiated on this space.
[ModelForm](../LiYau/ModelForm.lean) uses the complete domain ℝ and zero energy.
The original `Model.S1` requires global constancy even for solutions on a
small cylinder. [ModelLocal](../LiYau/ModelLocal.lean) therefore defines
`localClass` by the classical equation v′ = vt = 0 near each point of the
specified set. [ModelLink](../LiYau/ModelLink.lean) keeps the same heat kernel,
measure and energy. [ModelFoundations](../LiYau/ModelFoundations.lean)
derives D(a) and the weak conclusion of D(c) at every finite positive
scale. The representation theorem gives a single positive constant a.e.
for every positive integrated solution on the infinite strip.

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
| `PIKernel.energy` | `∫_U∫_U (f(x)−f(z))² p^U_t(x,z) ≤ 2t∫_UΓ(f)` | Proved in [Form.JumpLocal](../LiYau/Form/JumpLocal.lean) for the part form |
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
| Kernel gradient | `TKernel.{Gk, Gk_meas, Gk_version}` | Lemma `kernel-gradient`(a), restricted to almost every pole in this interface |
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

## Conditional weak-solution proofs

The combination of `LinkKernel` and `AcceptsRegular` below is inconsistent
on a nontrivial geodesic Borel metric space. For applications of C and D,
use the [form-based proofs](LIBRARY.md#initial-measure-for-positive-weak-solutions).
The results below document the hypotheses used during development.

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
- `LinkKernel.localChar_i_iff_a_form` gives a conditional form of Theorem D(a). For the reverse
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

### Historical strip representation

`W.OnStrip T u` tests `W.Weak` on every interior cylinder in each translated time
coordinate. This makes the time translations explicit because the abstract predicate
does not include a translation law. For `FormData.PositiveWeak`, `PositiveWeak.cylinder` derives all
translated local equations. `LinkKernel.form_representation`,
`form_representation_forever` and `form_positive_LY` use the existing
`WeakSolData` with the explicit identification `W.Weak = D.Cylinder`.

A conditional finite-strip proof uses `LinkKernel.positive_form_representation`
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
with [the interface restrictions](../LiYau/PoissonCompatibility.lean). Use the
[current index](MANUSCRIPT.md#statement-index) for the release proofs.

The restriction on `LinkKernel` with `AcceptsRegular` affects the older
`localChar_i_iff_a_form` and `localChar_i_iff_c_form` results.

Labels of `paper/li-yau.tex`, in order. The entries for Sections 7–8 and Appendix A specify the geometric and PDE inputs still used.

| Label | Lean |
|---|---|
| Definition `def:LY` | `HeatKernelSpace.LY` |
| Theorem `thm:geometry` | (a) `GradientKernel.conservative`; (b) `volume_growth'`, `volume_entropy`; (c) `gaussian_lower_paper'`, `gaussian_lower`, `GaussianKernel.gaussian_upper_explicit`, `gaussian_upper_eps`; (d) `PoincareKernel.poincare_A`, `poincare_A_K` |
| Theorem `thm:main-semigroup-gradient` | (a), (b) with one constant: `gradient_gaussian_main`, `theoremB_main`, `theoremB_F_main`; (a) `ScoreKernel.gradient_gaussian_explicit`, `gradient_gaussian`; (b) `TKernel.theoremB` (bounded Borel `f ∈ 𝓕_loc`), `DKernel.theoremB_F` (all `f ∈ 𝓕`) |
| Theorem `thm:elliptic-LY` | `theoremC_i_iff_ii` (`IIKernel`), `theoremC_i_iff_iii`, `theoremC_i_iff_iv`, `theoremC_i_iff_v`, `theoremC_i_iff_vi` (`LinkKernel`), `LinkDKernel.theoremC_i_iff_vF`, `theoremC_i_iff_viF` (every `f ∈ 𝓕`); `*_unif`, `*_scale_invariant` |
| Ornstein–Uhlenbeck remark after `thm:elliptic-LY` | `LiYau.OU.counterexample`, `OU.no_bound`, `OU.volume_ratio` |
| Definition `def:hub` | `FormData.WeakPHI` (integrated equation), `SolClass.PHI` (regular solutions), `SolClass.WeakSolData.PHIwn` (nonnegative weak solutions), `PHIw` (positive weak solutions), `SolClass.PE` |
| Theorem `thm:local-characterizations` | `LinkKernel.localChar_a_scale_invariant`, `LinkKernel.localChar_b_scale_invariant`, `LinkKernel.localChar_i_iff_a`, `localChar_i_iff_a_weak`, `localChar_a_scale_invariant_weak`, `LinkKernel.localChar_i_iff_b`, `LinkKernel.localChar_i_iff_c`, `LinkKernel.localChar_i_iff_c_form`, `LinkKernel.locLY_of_form`, `SolClass.HG_locLY`, `locLY_kernel`, `LinkKernel.locLY_to_i` |
| Theorem `thm:intro-Li` | `Stratification.gradient` with dimension-only constant for Carnot groups, `Hormander.nilpotent_gradient` for connected nilpotent groups, `Hormander.gradient_global` under global doubling. [Hormander.polynomial_gradient](../LiYau/Lie/Polynomial.lean) for every connected Lie group of polynomial growth. |
| Lemma `lem:Lipschitz-calculus` | (b) `FormData.Compatible.multiplier`; (a), (c) fields `EnergyStructure.lipschitz`, `slope` (group A); (gradient-test) field `PoincareKernel.test_fn` (B) |
| Lemma `lem:kernel-L2` | Proved for the constructed flow from Assumption (c) in `FormKernelRows`, `FormKernelJet`, `FormKernelTime`. Abstract interfaces still expose fields. |
| Lemma `lem:Davies-Gaffney` | `davies_L2`, `intrinsic_dg`, `Kernel.dg_avg`, `Kernel.dg_short` |
| Lemma `lem:kernel-from-VD-PI` | [`kernel_from_VD_PI`](../LiYau/Form/KernelExistence.lean) for general complete intrinsic spaces, including joint continuity and everywhere positivity. |
| Lemma `lem:kernel-gradient` | (a) [Kernel.kernel_gradient_version](../LiYau/KernelGradientVersion.lean) works for every pole and proves uniqueness modulo product-null sets. The fields `TKernel.{Gk, Gk_meas, Gk_version}` need only almost every pole. (b) `TKernel.grad_rep_cpt` (from field `kernel_ucont`, Lemma `kernel-L2`(a)), `TKernel.floc_P`, `floc_P_all`; (c) `TKernel.grad_rep` |
| Definition `def:weak-solution` | `FormData.Weak`, `FormData.weak_iff_tests`, `FormData.lift_iff_local`, `FormData.Weak.cutoff_derivative` |
| Lemma `lem:Harnack-form` | `LiYau.harnack_of_LY`, `LiYau.LY_of_harnack`, `LiYau.LY_iff_harnack`, `HeatKernelSpace.positive_LY` |
| Corollary `cor:kernel-Harnack` | `HeatKernelSpace.LY_iff_kernel_harnack`, `kernel_harnack_of_LY`, `EntropyKernel.time_gauss`, `deriv_dom`, `dom`, `positive_regular` |
| Remark `rem:small-times` | `HeatKernelSpace.LY_of_small_times`, `harnack_shift`, `LY_shift` |
| Lemma `lem:LY-delta-lower-bound` | [Main.one_le_delta_of_short_time](../LiYau/MainTheorems.lean#L36), `Main.one_le_delta`, `Main.subsingleton_of_delta_lt_one`. The underlying kernel results include `ShortTimeKernel.one_le_delta_real`, `comparison` and `inner_le`. |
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
| Corollary `cor:score` | [Kernel.score_bound](../LiYau/Form/Score.lean) gives the square-root bound on the intrinsic form using `EntropyKernel.score`. |
| Lemma `lem:bounded-data` | `TKernel.Gk_dom`, `Gk_nonneg`, `rep_const`, `TKernel.bounded_data_c`, `bounded_data_c_all`, `floc_P_all`, `tendsto_P` |
| Lemma `lem:weighted-heat-Poincare` | `BKernel.weighted_local`, `BKernel.weighted_poincare_of_step1`, `WKernel.step1_cut`, `WKernel.step1`, `WKernel.weighted_poincare` |
| Equation `eq:representation` | `LinkKernel.weak_foundations`, `LinkKernel.weak_foundations_forever`, `LinkKernel.form_representation_forever_of_elliptic`, `LinkKernel.form_LY_of_elliptic`, `LinkKernel.form_LY_of_weakPHI`, `LinkKernel.form_representation_forever_of_weakPHI`, `LinkKernel.positive_form_representation`, `LinkKernel.representation_from_form_forever`, `LinkKernel.weak_representation`, `LinkKernel.weak_representation_forever` |
| Proposition `prop:positive` | `LinkKernel.weak_foundations`, `LinkKernel.weak_foundations_forever`, `LinkKernel.form_LY_of_elliptic`, `LinkKernel.form_LY_of_weakPHI`, `LinkKernel.positive_form_LY`, `LinkKernel.positive_LY_strip`, `LinkKernel.positive_LY_forever`, `EntropyKernel.positive_LY_weak`, `HeatKernelSpace.positive_LY`, `EntropyKernel.time_gauss`, `deriv_dom`, `dom`, `positive_regular`, `EntropyKernel.positive_LY_of_rep` |
| Proposition `prop:compact-abstract` | `CDKernel.compact_abstract`, `TKernel.compact_abstract_a_of_short_time`, `GradientKernel.compact_spectral_theorem`, `CDKernel.compact_abstract_b_spectral`, `CDKernel.gradient_rate_le_eigenvalue` |
| Definition `def:regular-solution` | `SolClass.Sol` and its fields, `FormData.RegularOn`, `FormData.Weak.regular_approx`, `FormData.SmoothLift.lipschitz_cutoff` |
| Lemma `lem:temporal` | `LiYau.temporal`, `temporal_center`, `SolClass.temporal_sol_at` |
| Proposition `prop:local-mechanism` | [compact_mechanism](../LiYau/Compact/Cylinder.lean) works on one compact cylinder. The earlier theorem is `LiYau.local_mechanism`. |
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
| Proposition `prop:intrinsic-id` | [VectorForm.SmoothDensity.intrinsic](../LiYau/Vector/SmoothDensity.lean) for global smooth vector fields with smooth positive density and the polar speed on absolutely continuous paths. [ControlDistance.intrinsic](../LiYau/Vector/Intrinsic.lean) treats differentiable control arcs separately. [DiffusionSymbol.intrinsic](../LiYau/Symbol/Metric.lean) constructs the regular strongly local closure and identifies the intrinsic distance for a smooth nonnegative symbol with smooth positive density, without a factorization hypothesis. |
| Corollary `cor:BG-LY` | [DiffusionSymbol.cd_li_yau](../LiYau/Symbol/Corollaries.lean) gives the pointwise estimate from generalized CD, commutation and the [standing analytic hypotheses](MANUSCRIPT.md#intermediate-results) |
| Corollary `cor:BG-Poincare` | [DiffusionSymbol.cd_poincare](../LiYau/Symbol/Corollaries.lean) and [cd_uniform](../LiYau/Symbol/Corollaries.lean) for functions smooth near the closed ball, with the same inputs |
| Lemma `lem:DG-local` | [VectorForm.LocalInterior.dg_local](../LiYau/Vector/LocalLY.lean) from the patchwise DG interior estimates of orders zero and one. [DGOrders.uniform](../LiYau/Vector/DGOrders.lean) and [SmoothDensity.dg](../LiYau/Vector/ChartInterior.lean) reduce these to the two estimates for an individual Euclidean solution in dimension at least three. [Signature.dg08](../LiYau/Signature/Interior.lean) supplies them. |
| Proposition `prop:Hormander-local-LY` | [SmoothDensity.local_hormander](../LiYau/Vector/HormanderAll.lean) proves the estimate for positive classical solutions under bracket generation. [SmoothDensity.local_weak_hormander](../LiYau/Vector/OpenHormander.lean) covers positive integrated weak solutions on open rectangles. |
| Theorem `thm:compact-LY` | [SmoothDensity.compact_hormander](../LiYau/Vector/HormanderAll.lean) proves both parts at arbitrary bracket length, including optimality of the gradient decay rate. |
| Proposition `prop:homogeneous-LY` | [VectorForm.weighted_smooth_kernel](../LiYau/Vector/BracketJoint.lean) constructs the jointly smooth kernel. [weighted_all](../LiYau/Vector/WeightedAll.lean) proves both parts at arbitrary bracket length, including the global estimate for smooth representatives of positive weak solutions. |
| Example `ex:Grushin` | [grushin_all](../LiYau/Vector/Grushin.lean) and [martinet_all](../LiYau/Vector/Martinet.lean) |
| Theorem `thm:Lie-groups` | `Hormander.estimates` (a), `Hormander.entropy` (c). [Hormander.characterization](../LiYau/Lie/Characterization.lean) proves (b) for polynomial upper growth, including the smooth and weak converses. |
| Proposition `prop:Carnot-LY` | `Stratification.local_cylinder` and `Stratification.estimates` directly from algebraic stratification |
| Corollary `cor:poly-gradient` | `Hormander.gradient` (a), `Hormander.polynomial_gradient` (b), `Stratification.gradient` (c) for the full form domain and pointwise on smooth compact data |
| Lemma `lem:tree-form` | [Tree.Dirichlet](../LiYau/Tree/Dirichlet.lean), [Tree.Absolute](../LiYau/Tree/Absolute.lean), [Tree.Gamma](../LiYau/Tree/Gamma.lean), [Tree.Intrinsic](../LiYau/Tree/Intrinsic.lean) |
| Theorem `thm:tree-linear` | [Tree.Linear](../LiYau/Tree/Linear.lean), [Tree.Ahlfors](../LiYau/Tree/Ahlfors.lean), [Tree.Weak](../LiYau/Tree/Weak.lean) |
| Lemma `lem:tree-CY` | `Radial.cheng_yau`, `Radial.bounded_harmonic` |
| Example `ex:finite-graphs` | `Network.estimates` in [Graph.Estimate](../LiYau/Graph/Estimate.lean) |
| Proposition `prop:euclidean-books` | `Book.euclidean_books` in [Book.Theorem](../LiYau/Book/Theorem.lean) |
