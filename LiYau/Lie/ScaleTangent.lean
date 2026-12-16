import LiYau.Lie.Reverse

/-! # The differential of a dilation on horizontal velocities -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable {T : X ≃* X} {b : ℝ}
set_option backward.isDefEq.respectTransparency false

omit [Fintype ι] in
theorem Scales.tangent (h : Scales V T b) (m : CMDiff ∞ T) (i : ι) (x : X) :
    mfderiv I I T x (mulInvariantVectorField (V i) x) =
      b • mulInvariantVectorField (V i) (T x) := by
  have e : T ∘ (x * ·) = (T x * ·) ∘ T := by ext; simp
  have k (z : X) (w : X) : MDifferentiableAt I I (z * ·) w :=
    (contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have j := mfderiv_comp_apply_of_eq (1:X) ((m x).mdifferentiableAt (by simp))
    (k x 1) (mul_one x) (V i)
  have q := mfderiv_comp_apply_of_eq (1:X) (k (T x) 1) ((m 1).mdifferentiableAt (by simp))
    (map_one T) (V i)
  rw [e] at j
  refine j.symm.trans (q.trans ?_)
  rw [h i,map_smul]
  have a (z : X) (l : z = 1) :
      mfderiv I I (T x * ·) 1 (mulInvariantVectorField (V i) z) =
      mulInvariantVectorField (V i) (T x) := by
    subst z
    unfold mulInvariantVectorField
    rw [show (fun y : X => 1*y) = id by ext; simp,mfderiv_id]
    rfl
  rw [a _ (map_one T)]

theorem Scales.sum (h : Scales V T b) (m : CMDiff ∞ T) (a : ι → ℝ) (x : X) :
    mfderiv I I T x (mulInvariantVectorField (∑ i, a i • V i) x) =
      b • mulInvariantVectorField (∑ i, a i • V i) (T x) := by
  have k := fun i => h.tangent m i x
  unfold mulInvariantVectorField at *
  simp only [map_sum,map_smul,k,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end Horizontal
end
end LiYau
