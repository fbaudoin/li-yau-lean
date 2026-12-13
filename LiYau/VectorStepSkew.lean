import LiYau.VectorStepVertical

/-! # Infinitesimal rotations of a horizontal frame -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] [Fintype α] {V : ι → Field I X} {Z : α → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
set_option backward.isDefEq.respectTransparency false
local notation "Y" => horizontal
variable [FiniteDimensional ℝ E]
namespace Bochner

/-- Pointwise skew coefficients suffice. No choice of a smooth matrix is required. -/
def Rotates (V : ι → Field I X) (w : Field I X) :=
  ∀ x, ∃ M : ι → ι → ℝ, (∀ i j, M i j = - M j i) ∧
    ∀ i, (lie w (V i)).val x = ∑ j, M i j • (V j).val x

variable [MeasurableSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  (s : SmoothDensity I μ ν)
include s

theorem Rotates.pair {w : Field I X} (r : Rotates V w)
    (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    Y w (horizontalPair V f g) x =
      horizontalPair V (Y w f) g x + horizontalPair V f (Y w g) x := by
  obtain ⟨M,k,l⟩ := r x
  have t (i : ι) {u : X → ℝ} (a : CMDiff ∞ u) :
      Y w (Y (V i) u) x = Y (V i) (Y w u) x + ∑ j, M i j * Y (V j) u x := by
    have e : Y (lie w (V i)) u x = ∑ j, M i j * Y (V j) u x := by
      simp [horizontal,l i,map_sum,smul_eq_mul]
    rw [s.action _ _ a] at e
    linarith
  have e : (∑ i, (∑ j, M i j * Y (V j) f x) * Y (V i) g x) =
      -(∑ i, Y (V i) f x * (∑ j, M i j * Y (V j) g x)) := by
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [k j i]
    ring
  change Y w (fun y => ∑ i, (Y (V i) f * Y (V i) g) y) x = _
  rw [sum _ (F:=fun i => Y (V i) f * Y (V i) g) (fun i => (smooth _ c).mul (smooth _ d))]
  simp only [horizontal_mul _ (smooth _ c) (smooth _ d),t _ c,t _ d,mul_add,
    Finset.sum_add_distrib,horizontalPair]
  simp_rw [mul_comm (Y _ g x)]
  linarith

end Bochner
end
end LiYau.VectorForm
