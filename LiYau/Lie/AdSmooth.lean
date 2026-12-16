import LiYau.Lie.AdDerivative

/-! # Smooth adjoint action and its differential at the identity -/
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


set_option backward.isDefEq.respectTransparency false

omit [Fintype ι] in
theorem smooth_Ad (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] [LieGroup I ∞ X] : ContMDiff I 𝓘(ℝ,E →L[ℝ] E) ∞ (Ad I (X:=X)) := by
  intro x
  have c : ContMDiff (I.prod I) I ∞ (Function.uncurry (conjugate (X:=X))) :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have k := (c (x,1)).mfderiv conjugate (fun _ => (1:X))
    (contMDiffAt_const (n:=∞)) (by simp)
  apply k.congr_of_eventuallyEq
  filter_upwards with y
  symm
  rw [inTangentCoordinates_eq _ _ _ (by simp) (by simp [conjugate])]
  ext w
  simp only [ContinuousLinearMap.comp_apply]
  have a (z : X) (w : E) :
      (tangentBundleCore I X).coordChange (achart H z) (achart H z) z w = w :=
    (tangentBundleCore I X).coordChange_self _ _ (mem_chart_source _ _) _
  erw [a]
  have b : achart H (conjugate x 1) = achart H (conjugate y 1) := by simp [conjugate]
  erw [b,a]
  rfl

def infinitesimal (v : GroupLieAlgebra I X) (w : E) :=
  mvfderiv I (fun x : X => Ad I x w) 1 v

omit [Fintype ι] in
theorem smooth_action (w : E) :
    ContMDiff I 𝓘(ℝ,E) ∞ (fun x : X => Ad I x w) :=
  (smooth_Ad I).clm_apply contMDiff_const

theorem flow_action (w : E) (j : γ 0 = 1) (h : Velocity V γ 0 a) :
    HasDerivAt (fun t => Ad I (γ t) w) (infinitesimal (∑ i, a i • V i) w) 0 := by
  have m := ((smooth_action (I:=I) w (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt
  have q := (m.comp 0 h).hasFDerivAt.hasDerivAt
  convert q using 1 <;> try rfl
  change _ = mvfderiv I (fun x : X => Ad I x w) (γ 0)
    ((1:ℝ) • mulInvariantVectorField (∑ i, a i • V i) (γ 0))
  rw [one_smul,j]
  unfold mulInvariantVectorField
  rw [show (fun y : X => 1*y) = id by ext; simp,mfderiv_id]
  rfl

end Horizontal
end
end LiYau
