import LiYau.Lie.Horizontal

/-! # Subunit distance via concatenations of horizontal curves -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
namespace Horizontal
section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}

def Velocity (V : ι → GroupLieAlgebra I X) (γ : ℝ → X) (t : ℝ) (a : ι → ℝ) : Prop :=
  HasMFDerivAt 𝓘(ℝ,ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight
    (mulInvariantVectorField (∑ i, a i • V i) (γ t)))

/-- Travel in the specified time along finitely many differentiable subunit arcs.
The control may vary with time, and no velocity is prescribed at the joins. -/
inductive Travel (V : ι → GroupLieAlgebra I X) : X → X → ℝ → Prop
  | arc {r : ℝ} {γ : ℝ → X} (p : 0 ≤ r) (c : ContinuousOn γ (Icc 0 r))
      (d : ∀ t ∈ Ioo 0 r, ∃ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 ∧ Velocity V γ t a) :
      Travel V (γ 0) (γ r) r
  | join {x y z : X} {r s : ℝ} (p : Travel V x y r) (q : Travel V y z s) :
      Travel V x z (r+s)

end
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}

/-- Identification of the ambient distance with the infimum of subunit travel times. -/
def ControlDistance (V : ι → GroupLieAlgebra I X) : Prop :=
  ∀ x y, IsGLB {r | Travel V x y r} (dist x y)

set_option backward.isDefEq.respectTransparency false

omit [LieGroup I ∞ X] in
theorem Velocity.apply (h : Velocity V γ t a) (c : CMDiff ∞ f) :
    HasDerivAt (f ∘ γ) (∑ i, a i * horizontal (V i) f (γ t)) t := by
  have b := ((c (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have l := (b.comp t h).hasFDerivAt
  have e : horizontal (∑ i, a i • V i) f (γ t) =
      ∑ i, a i * horizontal (V i) f (γ t) := by
    unfold horizontal mulInvariantVectorField
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [← e]
  rw [hasDerivAt_iff_hasFDerivAt]
  convert l using 1 <;> try rfl
  ext
  change (1:ℝ) • horizontal (∑ i, a i • V i) f (γ t) = mvfderiv I f (γ t) ((1:ℝ) • mulInvariantVectorField (∑ i, a i • V i) (γ t))
  rw [one_smul,one_smul];rfl

theorem Velocity.shift (h : Velocity V γ t a) (z : X) :
    Velocity V (fun s => z * γ s) t a := by
  have k (z : X) (x : X) : MDifferentiableAt I I (z * ·) x :=
    (contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  apply ((k z (γ t)).hasMFDerivAt.comp t h).congr_mfderiv
  have e : (fun y => z*γ t*y) = (z * ·) ∘ (γ t * ·) := by ext y; simp [mul_assoc]
  have j := mfderiv_comp_apply_of_eq (1:X) (k z (γ t)) (k (γ t) 1) (mul_one (γ t))
    (∑ i, a i • V i)
  rw [← e] at j
  ext
  unfold mulInvariantVectorField
  rw [j]
  change mfderiv I I (z * ·) (γ t) ((1:ℝ) • _) = (1:ℝ) • _
  rw [one_smul,one_smul]

theorem Travel.shift (h : Travel V x y r) (z : X) : Travel V (z*x) (z*y) r := by
  induction h with
  | @arc r γ p c d =>
    refine Travel.arc (γ:=fun s => z*γ s) p ((contMDiff_mul_left (I:=I) (n:=∞)).continuous.comp_continuousOn c) ?_
    intro t i
    obtain ⟨a,k,l⟩ := d t i
    exact ⟨a,k,l.shift z⟩
  | join _ _ a b => exact a.join b

theorem ControlDistance.isometric (h : ControlDistance V) : IsIsometricSMul X X := by
  have b (z x y : X) : dist (z*x) (z*y) ≤ dist x y :=
    (h x y).2 fun _ p => (h _ _).1 (Travel.shift p z)
  refine ⟨fun z => Isometry.of_dist_eq fun x y => le_antisymm (b z x y) ?_⟩
  simpa using b z⁻¹ (z*x) (z*y)

end Horizontal
end
end LiYau
