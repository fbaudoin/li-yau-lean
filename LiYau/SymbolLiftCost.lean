import LiYau.SymbolSplitCost

/-! # Pointwise costs for a single cutoff -/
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
variable (Z : DiffusionSymbol I X)

/-- Two lifts for the differential of one cutoff at a point.
Only their energies at that point enter the estimate. -/
def LiftCost (g : X → ℝ) (x : X) (v D : ℝ) : Prop :=
  A.pair g g x ≤ D ∧ ∃ w y : X → ℝ, CMDiff ∞ w ∧ CMDiff ∞ y ∧
    (∀ b, A.pair w b x = A.pair g b x) ∧ (∀ b, A.pair y b x = Z.pair w b x) ∧
    A.pair w w x ≤ D ∧ v*Z.pair w w x ≤ D ∧
    v^2*A.pair y y x ≤ D ∧ v^3*Z.pair y y x ≤ D

/-- Cost factor K is needed only for the test function g. -/
def TestCost (g : X → ℝ) (V K : ℝ) : Prop :=
  1 ≤ K ∧ Dense {x | ∀ v, 0 < v → v ≤ V → A.LiftCost Z g x v (K*A.pair g g x)}

/-- A continuous upper bound for the cost. The lifts themselves need not
vary continuously, even where they exist. -/
def LiftControl (g : X → ℝ) (V : ℝ) (Φ : X → ℝ) : Prop :=
  Continuous Φ ∧ (∀ x, A.pair g g x ≤ Φ x) ∧
    Dense {x | ∀ v, 0 < v → v ≤ V → A.LiftCost Z g x v (Φ x)}

variable {A Z} {v V K C : ℝ}
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless]

theorem OverlapAt.cost (t : A.OverlapAt Z C x) (c : 0 ≤ C) (d : CMDiff ∞ g)
    (p : 0 < v) (k : 1 ≤ K) (l : (v*C)^3 ≤ K) :
    A.LiftCost Z g x v (K*A.pair g g x) := by
  obtain ⟨w,y,a,b,h,u,m,r,e,f⟩ := overlap_probe t d
  have P := A.pair_nonneg g x
  have B := le_mul_of_one_le_left P k
  have L (i : ℕ) (j : i ≤ 3) : (v*C)^i ≤ K := by
    rcases le_total (v*C) 1 with q|q
    · exact (pow_le_one₀ (by positivity) q).trans k
    exact (pow_le_pow_right₀ q j).trans l
  refine ⟨B,w,y,a,b,h,u,m.trans_le B,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left r p.le,mul_le_mul_of_nonneg_right (L 1 (by decide)) P]
  · linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg v),
      mul_le_mul_of_nonneg_right (L 2 (by decide)) P]
  have F := f.trans (mul_le_mul_of_nonneg_left e c)
  linarith only [mul_le_mul_of_nonneg_left F (show 0 ≤ v^3 by positivity),
    mul_le_mul_of_nonneg_right l P]

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless] in
theorem liftCost_flat (z : A.pair g g x = 0) : A.LiftCost Z g x v (K*A.pair g g x) := by
  have P (B : DiffusionSymbol I X) (b : X → ℝ) : B.pair 0 b x = 0 :=
    by simp [pair,mvfderiv_zero]
  have D (b : X → ℝ) : A.pair g b x = 0 := by
    have H := A.mixed_square g b x
    rw [z,zero_mul] at H
    exact sq_eq_zero_iff.mp (H.antisymm (sq_nonneg _))
  refine ⟨by simp [z],0,0,contMDiff_const,contMDiff_const,?_,?_,?_,?_,?_,?_⟩ <;> simp [P,z,D]

theorem BoundedOverlap.testCost (t : A.BoundedOverlap Z C) (c : 0 ≤ C) (d : CMDiff ∞ g)
    (l : V*C ≤ 1) : A.TestCost Z g V 1 := by
  refine ⟨le_rfl,t.mono ?_⟩
  intro x hx v p j
  exact OverlapAt.cost hx c d p le_rfl (pow_le_one₀ (by positivity)
    ((mul_le_mul_of_nonneg_right j c).trans l))
omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] [I.Boundaryless] in
theorem TestCost.control (t : A.TestCost Z g V K) (d : CMDiff ∞ g) :
    A.LiftControl Z g V (fun x => K*A.pair g g x) :=
  ⟨continuous_const.mul (A.pair_reg d d).continuous,
    fun x => le_mul_of_one_le_left (A.pair_nonneg g x) t.1,t.2⟩

end DiffusionSymbol
end
end LiYau
