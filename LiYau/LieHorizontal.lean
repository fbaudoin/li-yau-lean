import LiYau.MathlibAll

/-! # Horizontal derivatives of functions on a real Lie group -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}

def horizontal (v : GroupLieAlgebra I X) (f : X → ℝ) (x : X) : ℝ :=
  mvfderiv I f x (mulInvariantVectorField v x)

def horizontalPair (V : ι → GroupLieAlgebra I X) (f g : X → ℝ) (x : X) : ℝ :=
  ∑ i, horizontal (V i) f x * horizontal (V i) g x

def horizontalNorm (V : ι → GroupLieAlgebra I X) (f : X → ℝ) (x : X) : ℝ :=
  √(horizontalPair V f f x)

omit [LieGroup I ∞ X] in
theorem horizontal_mul (v : GroupLieAlgebra I X) (a : CMDiff ∞ f) (b : CMDiff ∞ g) (x : X) :
    horizontal v (f*g) x = f x * horizontal v g x + g x * horizontal v f x := by
  unfold horizontal
  rw [mvfderiv_mul ((a x).mdifferentiableAt (by simp)) ((b x).mdifferentiableAt (by simp))]
  rfl

theorem horizontal_continuous (v : GroupLieAlgebra I X) (a : CMDiff ∞ f) :
    Continuous (horizontal v f) := by
  have : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
  have i := contMDiff_mulInvariantVectorField v
  exact (a.mvfderiv i (by simp)).continuous

theorem horizontalPair_continuous (V : ι → GroupLieAlgebra I X)
    (a : CMDiff ∞ f) (b : CMDiff ∞ g) : Continuous (horizontalPair V f g) :=
  continuous_finsetSum _ fun i _ => (horizontal_continuous (V i) a).mul (horizontal_continuous (V i) b)

theorem horizontalNorm_continuous (V : ι → GroupLieAlgebra I X) (a : CMDiff ∞ f) :
    Continuous (horizontalNorm V f) := (horizontalPair_continuous V a a).sqrt

theorem horizontal_shift (v : GroupLieAlgebra I X) (a : CMDiff ∞ f) (z x : X) :
    horizontal v (f ∘ (z * ·)) x = horizontal v f (z*x) := by
  have e : (fun y => z*x*y) = (z * ·) ∘ (x * ·) := by ext y; simp [mul_assoc]
  have k (z : X) (x : X) : MDifferentiableAt I I (z * ·) x :=
    (contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  unfold horizontal
  rw [mvfderiv_comp_apply x ((a _).mdifferentiableAt (by simp)) (k z x) (mulInvariantVectorField v x)]
  have j := mfderiv_comp_apply_of_eq (1:X) (k z x) (k x 1) (mul_one x) v
  rw [← e] at j
  exact congrArg (mvfderiv I f (z*x)) j.symm

end
end LiYau
