import LiYau.SymbolLinearTest
import LiYau.SymbolSplitCD
import LiYau.SymbolFirstCut

/-! # Convex testing of a localized flux inequality -/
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
variable [IsLocallyFiniteMeasure μ]
include s
omit [I.Boundaryless] in
theorem first_test (c : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g)
    {v E : X → ℝ} (q : Continuous v) (m : Integrable E μ) (p : ∀ x, 0 ≤ E x)
    (l : ∀ x, g x ^ 2 * (v x - A.operator s f x) - A.pair f (g*g) x ≤ E x) :
    (∫ x, smoothTransition (f x)*v x*(g*g) x ∂μ) ≤ ∫ x, E x ∂μ := by
  let z := (smoothTransition ∘ f)*(g*g)
  have b : CMDiff ∞ (smoothTransition ∘ f) := smoothTransition.contDiff.contMDiff.comp c
  have e : CMDiff ∞ z := b.mul (d.mul d)
  have K : HasCompactSupport z := k.mul_right.mul_left
  obtain ⟨I,Q⟩ := firstFlux_test (A:=A) s c q e K
  have Y : (∫ x, smoothTransition (f x)*v x*(g*g) x ∂μ) = ∫ x, v x*z x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [z,Pi.mul_apply,Function.comp_apply]
    ring
  rw [Y,← Q]
  apply integral_mono I m
  intro x
  have R : A.pair f z x = smoothTransition (f x)*A.pair f (g*g) x +
      (g*g) x*(A.pair f f x * deriv smoothTransition (f x)) := by
    unfold z
    rw [A.pair_leibniz c b (d.mul d)]
    change _ + _ * VectorForm.horizontal (A.grad c) (smoothTransition ∘ f) x = _
    rw [VectorForm.chain _ c smoothTransition.contDiff]
    rfl
  unfold firstFlux
  rw [R]
  have H := (mul_le_mul_of_nonneg_left (l x) (smoothTransition.nonneg (f x))).trans
    (mul_le_of_le_one_left (p x) (smoothTransition.le_one _))
  have J := mul_nonneg (sq_nonneg (g x))
    (mul_nonneg (A.pair_nonneg f x) (show 0 ≤ deriv smoothTransition (f x) from
      smoothTransition.monotone.deriv_nonneg))
  simp only [z,Pi.mul_apply,Function.comp_apply]
  linarith only [H,J]
end Comparison
end DiffusionSymbol
end
end LiYau
