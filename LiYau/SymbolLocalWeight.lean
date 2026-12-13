import LiYau.SymbolLocalizedCut

/-! # Localizing the two error terms in the energy estimate -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [μ.Regular] [CompleteSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open FormData FormData.IsDirichlet
open Comparison
variable [I.Boundaryless] (d : A.SubunitDistance) {R B M : ℝ}
include d
omit d [CompleteSpace X] [I.Boundaryless] in
theorem local_weight (v : A.Test μ) (a : A.Space μ)
    (i : ∀ᵐ z ∂μ, (A.dirichlet s).formGamma (A.isClosure s).dominant a z ≤ R^2)
    (w : X → ℝ) (c : Continuous w) (j : ∀ x, 0 ≤ w x)
    (m : 0 ≤ M) (l : ∀ x ∈ tsupport v.val, w x ≤ M)
    (k : Integrable (fun x => w x ^ 2) μ) (b : (∫ x, w x ^ 2 ∂μ) ≤ B) :
    let G := (A.dirichlet s).formSlope (A.isClosure s).dominant
    (∫ x, w x ^ 2 * A.pair v.val v.val x ∂μ) ≤
      2*B*R^2 + 2*M^2*‖G v - G a‖^2 := by
  let W := fun x => min (w x) M
  have P (x) : 0 ≤ W x := le_min (j x) m
  have H (x) : W x ^ 2 ≤ w x ^ 2 := pow_le_pow_left₀ (P x) (min_le_left _ _) 2
  have I : Integrable (fun x => W x ^ 2) μ :=
    k.mono' ((c.min continuous_const).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact H x)
  have e := (A.isClosure s).weighted_norm v.smooth v.ae i (w:=W) (c.min continuous_const)
    (fun x => pow_le_pow_left₀ (P x) (min_le_right _ M) 2) I ((integral_mono I k H).trans b)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) e
  filter_upwards with x
  by_cases z : x ∈ tsupport v.val
  · rw [show W x = w x from min_eq_left (l x z)]
  have h : A.pair v.val v.val x = 0 := off (A.grad v.smooth) z
  rw [h,mul_zero,mul_zero]

omit d s [LocallyCompactSpace X] [SecondCountableTopology X] [I.Boundaryless] [CompleteSpace X] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem local_potential (v : A.Test μ) (a : A.Space μ)
    (e : ⇑((A.form μ).j a) =ᵐ[μ] LiYau.cutoff x 1 R⁻¹)
    (φ : X → ℝ) (c : Continuous φ) (j : ∀ x, 0 ≤ φ x)
    (m : 0 ≤ M) (l : ∀ y ∈ ball x 1, φ y ≤ M) :
    (∫ y in ball x 1, φ y ∂μ) ≤ 2 * (∫ y, φ y * v.val y ^ 2 ∂μ) +
      (2*M) * ‖(A.form μ).j a - (A.form μ).j v‖^2 := by
  let W := fun y => min (φ y) M
  have P (y) : 0 ≤ W y := le_min (j y) m
  have C : Continuous W := c.min continuous_const
  have b (y) : W y ≤ M := min_le_right _ _
  have s := weight_le C.aestronglyMeasurable P b e v.ae
  have y' : EqOn φ (fun y => W y * (LiYau.cutoff x 1 R⁻¹ y)^2) (ball x 1) :=
    fun y hy => by simp [show LiYau.cutoff x 1 R⁻¹ y = 1 from cutoff_one hy,W,min_eq_left (l y hy)]
  rw [setIntegral_congr_fun measurableSet_ball y']
  apply (setIntegral_le_integral (weight_mem C.aestronglyMeasurable P b e)
    (Eventually.of_forall fun y => mul_nonneg (P y) (sq_nonneg _))).trans
  refine s.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  have K : HasCompactSupport (fun y => v.val y ^ 2) := by
    simp_rw [sq]
    exact v.compact.mul_right
  have I := (c.mul (v.smooth.continuous.pow 2)).integrable_of_hasCompactSupport
    (μ:=μ) K.mul_left
  exact integral_mono (weight_mem C.aestronglyMeasurable P b v.ae) I
    (fun y => mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
end DiffusionSymbol
end
end LiYau
