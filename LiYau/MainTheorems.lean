import LiYau.FormTheoremCD
import LiYau.FormTraceRegular
import LiYau.LiePolynomial
import LiYau.CarnotTheorem

/-! # Theorems A–E of Li_Yau_formalized.tex

The metric, form domain, density and heat kernel below implement Assumption 1.1.
The explicit factors in A and B have no dependence on the space. The
positive parameter δ may even be smaller than one in the implications.
For C and D use S = {R₀} at finite scale and S = univ at infinite scale.
The positive weak extension in C uses one version on the entire strip.
-/

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau
open FormData.IsDirichlet
namespace Main
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓔 : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : 𝓔.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

variable {A Λ δ ε r R q : ℝ} {a : F} {o : X}
include K m

theorem A_conservative (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (x : X) : ∫ y, p t x y ∂μ = 1 :=
  K.conservative h d m hA hΛ hδ L ht x

theorem A_volume (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) (hr : 0 < r) (j : r ≤ R) :
    (μ (ball x R)).toReal ≤ vg A δ (thetaA A) 1 0 * (R/r) ^ (2*A/δ) *
      exp (√Λ * R) * (μ (ball x r)).toReal :=
  K.volume_growth h d m hA hΛ hδ L x hr j

theorem A_entropy (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) (u : 0 < ε) :
    ∀ᶠ R in atTop, Real.log (μ (ball x R)).toReal ≤ (√Λ + ε) * R :=
  K.volume_entropy h d m hA hΛ hδ L x u

theorem A_gaussian (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (u : 0 < ε) (ht : 0 < t) (x y : X) :
    let V := Real.sqrt ((μ (ball x (√t))).toReal * (μ (ball y (√t))).toReal)
    let C := max (A/(2*δ) + 1/δ) (δ/2)
    (2 * thetaA A) ^ (A/δ) * exp (-(A/(2*δ))) / 4 / V *
      exp (-(C * Λ * t) - C * (dist x y ^ 2 / t)) ≤ p t x y ∧
    p t x y ≤ GaussianKernel.CUeps A δ ε / V *
      exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) :=
  K.gaussian_bounds h d m hA hΛ hδ L u ht x y

theorem A_poincare (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hr : 0 < r) (hq : 1 ≤ q)
    (hf : 𝓔.LocalDomain (closure (ball o r)) f) :
    let C := ballConstant A δ (thetaA A)
    ((μ (ball o r))⁻¹ *
      ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ q ∂μ) ^ q⁻¹ ≤
      ENNReal.ofReal (C * r * exp (C * (√Λ * r))) * ((μ (ball o r))⁻¹ *
        ∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ q ∂μ) ^ q⁻¹ :=
  K.poincare h d m hA hΛ hδ L hr hq hf

theorem B_kernel (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (y : X) :
    ∀ᵐ x ∂μ, Real.sqrt (h.localGamma d (fun w => p t w y) x) ≤
      CBmain A δ (thetaA A) / (Real.sqrt t * (μ (Metric.ball y (Real.sqrt t))).toReal) *
        Real.exp (CBmain A δ (thetaA A) * Λ * t - dist x y ^ 2 / (CBmain A δ (thetaA A) * t)) :=
  K.gradient_gaussian h d m hA hΛ hδ L ht y

theorem B_domain (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (e : ⇑(𝓔.j a) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (Real.sqrt (h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal (CBmain A δ (thetaA A) * Real.exp (CBmain A δ (thetaA A) * (Λ*t))) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (Real.sqrt (h.localGamma d f y)) ∂μ :=
  K.gradient_domain h d m hA hΛ hδ L ht e

theorem C (S : Set ℝ) :
    (h.UniformLY d p S ↔ h.UniformElliptic d S) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasWBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasGGB d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE2 d p)) :=
  K.theoremC h d m S

theorem D (S : Set ℝ) :
    letI : ProperSpace X := h.intrinsic_proper d m
    (h.UniformLY d p S ↔ h.UniformHub d S) ∧
    (h.UniformLY d p S ↔ h.UniformHG d S) ∧
    (h.UniformLY d p S ↔ h.UniformLocalLY d S) :=
  K.theoremD h d m S

theorem C_strip [Nonempty X] {T : ℝ} {v : ℝ → X → ℝ}
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 1 ≤ δ) (L : h.HasLY d p A Λ δ)
    (ht : 0 < T) (hu : 𝓔.PositiveWeak T v) :
    ∃ w, h.SolutionLY d T A Λ δ v w :=
  K.positive_weak_LY h d m hA hΛ (zero_lt_one.trans_le hδ) L ht hu

theorem C_forever [Nonempty X] {v : ℝ → X → ℝ}
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 1 ≤ δ) (L : h.HasLY d p A Λ δ)
    (hw : 𝓔.Weak (Ioi 0) univ v) (hu : FormData.Positive μ (Ioi 0 ×ˢ univ) v) :
    ∃ w, ∀ T > 0, h.SolutionLY d T A Λ δ v w :=
  K.positive_weak_forever_LY h d m hA hΛ (zero_lt_one.trans_le hδ) L hw hu

end
open scoped Manifold ContDiff
open Horizontal
variable {W H G ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
  [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [Fintype ι] {V : ι → GroupLieAlgebra I G}
  [MeasurableSpace G] [BorelSpace G] [I.Boundaryless] [IsTopologicalGroup G]
  [FiniteDimensional ℝ W] [LocallyCompactSpace G] [SecondCountableTopology G]

local instance : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n:=∞) (by simp)

/-- thm:intro-Li. GradientEstimate includes every point for smooth compact
data and an almost-everywhere bound for arbitrary form-domain data. -/
theorem E [PreconnectedSpace G] (b : Hormander V) (μ : Measure G) [μ.IsHaarMeasure] :
    let : MetricSpace G := b.generates.metric
    PolynomialGrowth μ 1 → ∃ C ≥ (1:ℝ), Hormander.GradientEstimate μ V (fun _ => C) :=
  b.polynomial_gradient μ

theorem E_carnot [SimplyConnectedSpace G] {s : ℕ} (b : Stratification V s)
    (μ : Measure G) [μ.IsHaarMeasure] :
    let : MetricSpace G := b.hormander.generates.metric
    Hormander.GradientEstimate μ V (fun _ => Kernel.homogeneousCost b.dimension) :=
  b.gradient μ

end Main
end LiYau
