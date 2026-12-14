import LiYau.SymbolWeightedLimit

/-! # Convex testing with linear growth -/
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
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)

open Curvature
variable [I.Boundaryless]

namespace Comparison
def soft (r : ℝ) := ∫ a in (0:ℝ)..r, smoothTransition a

theorem soft_has (r : ℝ) : HasDerivAt soft (smoothTransition r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable _ _)
    (smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    smoothTransition.continuous.continuousAt

theorem soft_smooth : ContDiff ℝ ∞ soft := by
  rw [contDiff_infty_iff_deriv,show deriv soft = smoothTransition from funext fun r => (soft_has r).deriv]
  exact ⟨fun r => (soft_has r).differentiableAt,smoothTransition.contDiff⟩

theorem soft_zero {r : ℝ} (h : r ≤ 0) : soft r = 0 := by
  rw [soft,intervalIntegral.integral_symm,intervalIntegral.integral_of_le h,neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact smoothTransition.zero_of_nonpos hy.2

theorem soft_pos {r : ℝ} (h : 0 < r) : 0 < soft r := by
  apply intervalIntegral.integral_pos h smoothTransition.continuous.continuousOn
    (fun x _ => smoothTransition.nonneg x)
  exact ⟨r,right_mem_Icc.mpr h.le,smoothTransition.pos_of_pos h⟩

theorem soft_bounds (r : ℝ) : 0 ≤ soft r ∧ soft r ≤ max r 0 := by
  rcases le_or_gt r 0 with h|h
  · simp [soft_zero h,h]
  refine ⟨(soft_pos h).le,?_⟩
  rw [max_eq_left h.le]
  have H := intervalIntegral.integral_mono_on (μ:=volume) h.le
    (smoothTransition.continuous.intervalIntegrable _ _)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun x _ => smoothTransition.le_one x)
  simpa [soft] using H

variable [IsLocallyFiniteMeasure μ]
include s in
theorem soft_test (c : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g)
    (h : ∀ x, 0 ≤ g x) {v : X → ℝ} (q : Continuous v)
    (l : ∀ x, v x ≤ A.operator s f x) :
    (∫ x, smoothTransition (f x)*v x*g x ∂μ) ≤ ∫ x, soft (f x)*A.operator s g x ∂μ := by
  let z := (smoothTransition ∘ f)*g
  have b : CMDiff ∞ (smoothTransition ∘ f) := smoothTransition.contDiff.contMDiff.comp c
  have a : CMDiff ∞ (soft ∘ f) := soft_smooth.contMDiff.comp c
  have e : CMDiff ∞ z := b.mul d
  have m : HasCompactSupport z := k.mul_left
  have P {w : X → ℝ} (u : CMDiff ∞ w) {y : X → ℝ} (j : CMDiff ∞ y)
      (K : HasCompactSupport y) : Integrable (A.pair w y) μ := by
    rw [show A.pair w y = A.pair y w from funext (A.pair_comm _ _)]
    exact (A.pair_continuous j u).integrable_of_hasCompactSupport (A.pair_support _ K)
  have L : (∫ x, A.pair (soft ∘ f) g x ∂μ) ≤ ∫ x, A.pair f z x ∂μ := by
    apply integral_mono (P a d k) (P c e m)
    intro x
    rw [A.pair_comm (soft ∘ f)]
    change VectorForm.horizontal (A.grad d) (soft ∘ f) x ≤ VectorForm.horizontal (A.grad c) ((smoothTransition ∘ f)*g) x
    rw [VectorForm.chain _ c soft_smooth,VectorForm.horizontal_mul _ b d,
      VectorForm.chain _ c smoothTransition.contDiff,(soft_has _).deriv]
    change A.pair g f x * smoothTransition (f x) ≤ smoothTransition (f x)*A.pair f g x +
      g x*(A.pair f f x * deriv smoothTransition (f x))
    rw [A.pair_comm g f,mul_comm]
    exact le_add_of_nonneg_right (mul_nonneg (h x)
      (mul_nonneg (A.pair_nonneg _ _) (smoothTransition.monotone.deriv_nonneg)))
  rw [A.op_parts s a d k,A.op_parts s c e m,neg_le_neg_iff,compact_symmetry s a d k] at L
  apply le_trans _ L
  apply integral_mono (((b.continuous.mul q).mul d.continuous).integrable_of_hasCompactSupport k.mul_left)
    (((A.op_smooth s c).continuous.mul e.continuous).integrable_of_hasCompactSupport m.mul_left)
  intro x
  change smoothTransition (f x)*v x*g x ≤ A.operator s f x * (smoothTransition (f x)*g x)
  rw [mul_comm _ (v x),mul_assoc]
  exact mul_le_mul_of_nonneg_right (l x) (mul_nonneg (smoothTransition.nonneg _) (h x))
end Comparison
end DiffusionSymbol
end
end LiYau
