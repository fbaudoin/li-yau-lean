import LiYau.CDFlow

/-! # Linearity and logarithmic chain rule for the second derivative of a flow -/
open Set Filter Topology Real
open scoped Manifold ContDiff
namespace LiYau.Curvature
noncomputable section
variable {X : Type*} [MetricSpace X]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I ∞ X]
local notation "Fn" => X → ℝ
variable {J : Set ℝ} {u g : ℝ → X → ℝ} {s t a b N R c κ ρ : ℝ} {x : X}

variable {f v : X → ℝ}
set_option backward.isDefEq.respectTransparency false

namespace Flow
variable (V : Flow I X)


omit [IsManifold I ∞ X] in
theorem add_diff (h : CMDiff ∞ f) (k : CMDiff ∞ v) :
    V.diff (f+v) = V.diff f + V.diff v := by
  ext x
  exact ((V.at_zero h x).add (V.at_zero k x)).deriv

omit [IsManifold I ∞ X] in
theorem scale_diff (h : CMDiff ∞ f) (r : ℝ) :
    V.diff (r • f) = r • V.diff f := by
  ext x
  exact ((V.at_zero h x).const_mul r).deriv

omit [IsManifold I ∞ X] in
theorem log_diff (h : CMDiff ∞ f) (k : ∀ x, 0 < f x) (x : X) :
    V.diff (log ∘ f) x = V.diff f x / f x := by
  have y := ((V.at_zero h x).log (k (V.act 0 x)).ne').deriv
  simp only [V.zero] at y
  exact y

theorem log_second (h : CMDiff ∞ f) (k : ∀ x, 0 < f x) (x : X) :
    V.diff (V.diff (log ∘ f)) x + V.diff (log ∘ f) x * V.diff (log ∘ f) x =
      V.diff (V.diff f) x / f x := by
  have y := ((V.at_zero (V.regular h) x).div (V.at_zero h x) (k (V.act 0 x)).ne').deriv
  simp only [V.zero] at y
  rw [show V.diff (log ∘ f) = fun z => V.diff f z / f z from funext (V.log_diff h k)]
  unfold diff at *
  erw [y]
  dsimp only
  field_simp [(k x).ne']
  ring

end Flow
end
end LiYau.Curvature
