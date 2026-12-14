import LiYau.SymbolSplitProbe

/-! # Comparison of lengths on the common range -/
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
/-- Comparison of the two squared lengths only on vectors in both ranges. -/
def CommonBound (C : ℝ) : Prop :=
  Dense {x : X | ∀ (ξ η : TangentSpace I x →L[ℝ] ℝ), Z.map x ξ = A.map x η →
    η (A.map x η) ≤ C * ξ (Z.map x ξ)}

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless]
theorem realize_covector (ξ : TangentSpace I x →L[ℝ] ℝ) :
    ∃ f : X → ℝ, CMDiff ∞ f ∧ mvfderiv I f x = ξ := by
  obtain ⟨f,c,j⟩ := chart_probe I x ξ
  refine ⟨f,c,?_⟩
  ext a
  rw [j.self_of_nhds a,mfderiv_extChartAt_self]
  rfl

private theorem null_vector (ξ : TangentSpace I x →L[ℝ] ℝ)
    (h : ξ (A.map x ξ) = 0) : A.map x ξ = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro η
  obtain ⟨f,_,a⟩ := realize_covector ξ
  obtain ⟨g,_,b⟩ := realize_covector (x:=x) (LinearMap.toContinuousLinearMap η)
  have H := A.mixed_square f g x
  unfold pair at H
  rw [a,b,h,zero_mul] at H
  exact sq_eq_zero_iff.mp (H.antisymm (sq_nonneg _))

/-- Subtracting a covector in the horizontal kernel puts the auxiliary
gradient in the horizontal range. This is purely pointwise linear algebra. -/
theorem common_lift (ξ : TangentSpace I x →L[ℝ] ℝ) :
    ∃ w η : TangentSpace I x →L[ℝ] ℝ, A.map x w = A.map x ξ ∧ Z.map x w = A.map x η := by
  let P := LinearMap.range (A.map x).toLinearMap
  let Q := (LinearMap.ker (A.map x).toLinearMap).map (Z.map x).toLinearMap
  have H : Z.map x ξ ∈ P ⊔ Q := by
    by_contra h
    obtain ⟨φ,n,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    let L := LinearMap.toContinuousLinearMap φ
    have B (v) (hv : v ∈ P ⊔ Q) : L v = 0 := by
      change φ v = 0
      rw [← Submodule.mem_bot ℝ,← k]
      exact ⟨v,hv,rfl⟩
    have D := null_vector A (x:=x) L (B _ (Submodule.mem_sup_left ⟨L,rfl⟩))
    have U := null_vector Z (x:=x) L (B _ (Submodule.mem_sup_right ⟨L,D,rfl⟩))
    apply n
    change L (Z.map x ξ) = 0
    rw [Z.symm,U,map_zero]
  obtain ⟨_,⟨η,rfl⟩,_,⟨δ,h,rfl⟩,e⟩ := Submodule.mem_sup.mp H
  change A.map x η + Z.map x δ = Z.map x ξ at e
  change A.map x δ = 0 at h
  exact ⟨ξ-δ,η,by rw [map_sub,h,sub_zero],by rw [map_sub,← e,add_sub_cancel_right]⟩

variable {A Z} {C : ℝ}

theorem overlapAt_of_common (k : 0 ≤ C)
    (hx : ∀ (ξ η : TangentSpace I x →L[ℝ] ℝ), Z.map x ξ = A.map x η →
      η (A.map x η) ≤ C * ξ (Z.map x ξ)) : A.OverlapAt Z C x := by
  intro g _
  obtain ⟨ξ,η,u,v⟩ := common_lift A Z (mvfderiv I g x)
  obtain ⟨w,d,l⟩ := realize_covector ξ
  obtain ⟨y,_,m⟩ := realize_covector η
  refine ⟨w,d,fun b => by rw [pair,pair,l,u],?_,?_⟩
  · have W := A.mixed_square w y x
    have H := hx ξ η v
    have D := mul_le_mul_of_nonneg_left H (A.nonneg x ξ)
    have E : ξ (A.map x ξ) = A.pair g g x := by rw [u,A.symm,u,pair]
    have F : A.pair w y x = ξ (Z.map x ξ) := by rw [pair,l,m,A.symm,v]
    rw [F,pair,pair,l,m] at W
    have T := W.trans D
    rw [E] at T
    rw [pair,l]
    rcases (Z.nonneg x ξ).eq_or_lt with q|q
    · rw [← q]
      exact mul_nonneg k (A.pair_nonneg _ _)
    apply le_of_mul_le_mul_right _ q
    linarith only [T]
  intro b _ i
  rw [pair,l,v,A.symm,null_vector A _ i,map_zero]

theorem CommonBound.bounded (h : A.CommonBound Z C) (k : 0 ≤ C) : A.BoundedOverlap Z C := by
  exact h.mono (fun _ hx => overlapAt_of_common k hx)

theorem BoundedOverlap.common (c : 0 ≤ C) (h : A.BoundedOverlap Z C) : A.CommonBound Z C := by
  apply h.mono
  intro x hx ξ η e
  obtain ⟨f,_,i⟩ := realize_covector ξ
  obtain ⟨g,b,j⟩ := realize_covector η
  obtain ⟨w,_,v,k,_⟩ := hx g b
  have P : Z.pair f w x = A.pair g g x := by
    rw [pair,i,e,← j]
    change A.pair g w x = _
    rw [A.pair_comm,v]
  have H := (Z.mixed_square f w x).trans (mul_le_mul_of_nonneg_left k (Z.pair_nonneg f x))
  rw [P] at H
  rw [← i,← j]
  change A.pair g g x ≤ C * Z.pair f f x
  rcases (A.pair_nonneg g x).eq_or_lt with z|z
  · exact z.symm.trans_le (mul_nonneg c (Z.pair_nonneg _ _))
  apply le_of_mul_le_mul_right _ z
  linarith only [H]

theorem overlap_iff_common (k : 0 ≤ C) :
    A.BoundedOverlap Z C ↔ A.CommonBound Z C :=
  ⟨BoundedOverlap.common k,fun h => h.bounded k⟩

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless] in
theorem common_of_dense_disjoint (t : Dense {x | Disjoint
    (LinearMap.range (A.map x).toLinearMap) (LinearMap.range (Z.map x).toLinearMap)}) :
    A.CommonBound Z 0 := by
  apply t.mono
  intro x hx ξ η e
  have H : A.map x η = 0 := Submodule.disjoint_def.mp hx _ ⟨η,rfl⟩ ⟨ξ,e⟩
  rw [H,map_zero,zero_mul]
end DiffusionSymbol
end
end LiYau
