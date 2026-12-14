import LiYau.SymbolCommonRange

/-! # Conformal action on horizontal directions -/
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
def ScalarAt (a : X → ℝ) (x : X) : Prop :=
  ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ∃ w : TangentSpace I x →L[ℝ] ℝ,
    A.map x w = A.map x ξ ∧ Z.map x w = a x • A.map x w

/-- Every horizontal vector has a covector representative on which Z
acts by the same scalar relative to A. This is a pointwise condition
without any uniform bound or regularity of the representatives. -/
def ScalarOverlap (a : X → ℝ) : Prop :=
  ∀ x, A.ScalarAt Z a x

variable {A Z} {a : X → ℝ}

theorem ScalarAt.lower (t : A.ScalarAt Z a x) (f : X → ℝ) :
    a x * A.pair f f x ≤ Z.pair f f x := by
  let ξ := mvfderiv I f x
  obtain ⟨w,u,v⟩ := t ξ
  have H := Z.nonneg x (ξ-w)
  have W : w (A.map x ξ) = ξ (A.map x ξ) := by rw [A.symm,u]
  simp only [map_sub,sub_apply,Z.symm x w ξ,v,u,map_smul,smul_eq_mul,W] at H
  change a x * ξ (A.map x ξ) ≤ ξ (Z.map x ξ)
  linarith only [H]

theorem ScalarAt.common (t : A.ScalarAt Z a x)
    (ξ η : TangentSpace I x →L[ℝ] ℝ) (e : Z.map x ξ = A.map x η) :
    η (A.map x η) = a x * ξ (Z.map x ξ) := by
  obtain ⟨w,u,v⟩ := t η
  calc
    _ = w (A.map x η) := by rw [A.symm x w η,u]
    _ = ξ (Z.map x w) := by rw [← e,Z.symm]
    _ = _ := by rw [v,u,← e,map_smul,smul_eq_mul]

/-- A transverse summand is invisible to the scalar comparison. -/
theorem scalar_at_transverse {B : DiffusionSymbol I X}
    (t : Disjoint (LinearMap.range (A.map x).toLinearMap) (LinearMap.range (B.map x).toLinearMap))
    (e : ∀ ξ : TangentSpace I x →L[ℝ] ℝ, Z.map x ξ = B.map x ξ + a x • A.map x ξ)
    [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless] : A.ScalarAt Z a x := by
  intro ξ
  obtain ⟨w,η,u,v⟩ := common_lift A B ξ
  have H : B.map x w = 0 := Submodule.disjoint_def.mp t _ ⟨η,v.symm⟩ ⟨w,rfl⟩
  exact ⟨w,u,by rw [e,H,zero_add]⟩
end DiffusionSymbol
end
end LiYau
