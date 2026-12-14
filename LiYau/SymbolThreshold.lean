import LiYau.SymbolNestedCut
import LiYau.CutTransition

/-! # Smooth thresholding of bounded functions -/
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

include s in
theorem op_compose {φ : ℝ → ℝ} (b : ContDiff ℝ ∞ φ) (c : CMDiff ∞ f) (x : X) :
    A.operator s (φ ∘ f) x = A.operator s f x * deriv φ (f x) +
      A.pair f f x * deriv (deriv φ) (f x) := by
  have := s.locallyFinite
  have J := (contDiff_infty_iff_deriv.mp b).2
  have d : CMDiff ∞ (deriv φ ∘ f) := J.contMDiff.comp c
  let h := (-(A.operator s f)) * (deriv φ ∘ f) - A.pair f (deriv φ ∘ f)
  have D : CMDiff ∞ h := ((A.op_smooth s c).neg.mul d).sub (A.pair_reg c d)
  have E : A.operator s (φ ∘ f) x = -h x := by
    apply A.op_local s isOpen_univ (mem_univ x) (b.contMDiff.comp c) D
    intro g a k _
    have T : (∫ y, (deriv φ ∘ f) y * VectorForm.horizontal (A.grad c) g y ∂μ) = ∫ y, h y * g y ∂μ := by
      exact weighted_parts (A.op_adjoint s c) d a k
    rw [← T]
    apply integral_congr_ae
    filter_upwards with y
    rw [A.pair_comm]
    change VectorForm.horizontal (A.grad a) (φ ∘ f) y = deriv φ (f y)*A.pair f g y
    rw [VectorForm.chain _ c b,mul_comm,A.pair_comm f]
    rfl
  rw [E]
  change -(-A.operator s f x * deriv φ (f x) -
    VectorForm.horizontal (A.grad c) (deriv φ ∘ f) x) = _
  rw [VectorForm.chain _ c J]
  change -(-A.operator s f x * deriv φ (f x) - A.pair f f x * _) = _
  ring

open LiYau.Interval
theorem threshold_smooth : ContDiff ℝ ∞ transition :=
  smoothTransition.contDiff.comp (f:=fun t : ℝ => 2*t-1/2) (by fun_prop)

include s in
theorem threshold_bounds {B C a b : ℝ} (h : CMDiff ∞ f)
    (Q : 0 ≤ B) (l : A.operator s f x ≤ B) (g : A.pair f f x ≤ C)
    (u : ∀ t, |deriv transition t| ≤ a) (v : ∀ t, |deriv (deriv transition) t| ≤ b) :
    A.operator s (transition ∘ f) x ≤ max (B*a+C*b) (C*a^2) ∧
    A.pair (transition ∘ f) (transition ∘ f) x ≤ max (B*a+C*b) (C*a^2) := by
  have P := (A.pair_nonneg _ _).trans g
  constructor
  · apply le_max_of_le_left
    rw [op_compose s threshold_smooth h]
    apply add_le_add
    · have T : Monotone transition := fun _ _ i =>
        smoothTransition.monotone (by linarith)
      exact mul_le_mul l ((le_abs_self _).trans (u _)) T.deriv_nonneg Q
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (v _)) (A.pair_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right g ((abs_nonneg _).trans (v 0)))
  apply le_max_of_le_right
  have d := threshold_smooth.contMDiff.comp h
  change VectorForm.horizontal (A.grad d) (transition ∘ f) x ≤ _
  rw [VectorForm.chain _ h threshold_smooth]
  change A.pair (transition ∘ f) f x * _ ≤ _
  rw [A.pair_comm]
  change VectorForm.horizontal (A.grad h) (transition ∘ f) x * _ ≤ _
  rw [VectorForm.chain _ h threshold_smooth,mul_assoc,← sq]
  exact mul_le_mul g (sq_le_sq.mpr ((u _).trans (le_abs_self _))) (sq_nonneg _) P
end DiffusionSymbol
end
end LiYau
