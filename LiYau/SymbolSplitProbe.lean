import LiYau.SymbolSplitDual

/-! # Splitting a cotangent vector at one point -/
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
def Transverse : Prop :=
  ∀ x, Disjoint (LinearMap.range (A.map x).toLinearMap) (LinearMap.range (Z.map x).toLinearMap)

private theorem separate {U : Type*} [AddCommGroup U] [Module ℝ U]
    (P Q : Submodule ℝ U) (h : Disjoint P Q) (ξ : U →ₗ[ℝ] ℝ) :
    ∃ η : U →ₗ[ℝ] ℝ, (∀ a ∈ P, η a = ξ a) ∧ (∀ b ∈ Q, η b = 0) := by
  let T := P.subtype.coprod Q.subtype
  have K : T.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨a,b⟩ i
    change (a : U) + (b : U) = 0 at i
    have H := eq_neg_of_add_eq_zero_left i
    have W : (a : U) = 0 := Submodule.disjoint_def.mp h _ a.property (H.symm ▸ Q.neg_mem b.property)
    rw [W,zero_add] at i
    exact Prod.ext (Subtype.ext W) (Subtype.ext i)
  obtain ⟨S,u⟩ := T.exists_leftInverse_of_injective K
  refine ⟨ξ.comp (P.subtype.comp ((LinearMap.fst ℝ P Q).comp S)),?_,?_⟩
  · intro a ha
    have E : S a = (⟨a,ha⟩,0) := by
      simpa [T] using LinearMap.congr_fun u ((⟨a,ha⟩,0) : P × Q)
    simp [E]
  intro b hb
  have E : S b = (0,⟨b,hb⟩) := by
    simpa [T] using LinearMap.congr_fun u ((0,⟨b,hb⟩) : P × Q)
  simp [E]

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless]

theorem split_probe (t : A.Transverse Z) (g : X → ℝ) (x : X) :
    ∃ w : X → ℝ, CMDiff ∞ w ∧ (∀ b, Z.pair w b x = 0) ∧
      (∀ b, A.pair w b x = A.pair g b x) ∧ A.pair w w x = A.pair g g x := by
  obtain ⟨η,P,Q⟩ := separate _ _ (t x) (mvfderiv I g x).toLinearMap
  let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from η)
  obtain ⟨w,c,h⟩ := chart_probe I x L
  have H (v) : mvfderiv I w x v = η v := by
    rw [h.self_of_nhds v,mfderiv_extChartAt_self]
    rfl
  have J (b) : A.pair w b x = A.pair g b x := by
    rw [A.pair_comm w,A.pair_comm g,pair,pair,H]
    exact P _ ⟨_,rfl⟩
  refine ⟨w,c,?_,J,by rw [J,A.pair_comm g,J]⟩
  intro b
  rw [Z.pair_comm,pair,H]
  exact Q _ ⟨_,rfl⟩

/-- Uniform control of the auxiliary energy after lifting a horizontal
covector. The last condition says that the lift minimizes auxiliary energy
among all lifts with the same horizontal component. -/
def OverlapAt (C : ℝ) (x : X) : Prop :=
  ∀ (g : X → ℝ), CMDiff ∞ g →
    ∃ w : X → ℝ, CMDiff ∞ w ∧ (∀ b, A.pair w b x = A.pair g b x) ∧
      Z.pair w w x ≤ C * A.pair g g x ∧
      ∀ b : X → ℝ, CMDiff ∞ b → A.pair b b x = 0 → Z.pair w b x = 0

/-- The same overlap constant works on a dense set. -/
def BoundedOverlap (C : ℝ) : Prop := Dense {x | A.OverlapAt Z C x}

variable {A Z} {C : ℝ}

theorem Transverse.bounded (t : A.Transverse Z) : A.BoundedOverlap Z 0 := by
  intro x
  apply subset_closure
  intro g _
  obtain ⟨w,d,z,b,_⟩ := A.split_probe Z t g x
  exact ⟨w,d,b,by rw [z,zero_mul],fun _ _ _ => z _⟩

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless] in
theorem overlap_of_domination (h : ∀ (x : X) (g : X → ℝ), CMDiff ∞ g →
    Z.pair g g x ≤ C * A.pair g g x) : A.BoundedOverlap Z C := by
  intro x
  apply subset_closure
  intro g d
  refine ⟨g,d,fun _ => rfl,h x g d,fun b e i => ?_⟩
  have P := h x b e
  rw [i,mul_zero] at P
  have Q := Z.mixed_square g b x
  rw [P.antisymm (Z.pair_nonneg _ _),mul_zero] at Q
  exact sq_eq_zero_iff.mp (Q.antisymm (sq_nonneg _))

private theorem horizontal_probe (d : ∀ b : X → ℝ, CMDiff ∞ b →
    A.pair b b x = 0 → Z.pair f b x = 0) :
    ∃ v : X → ℝ, CMDiff ∞ v ∧ ∀ b, A.pair v b x = Z.pair f b x := by
  have P : Z.map x (mvfderiv I f x) ∈ LinearMap.range (A.map x).toLinearMap := by
    by_contra h
    obtain ⟨η,n,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from η)
    obtain ⟨b,c,j⟩ := chart_probe I x L
    have H (v) : mvfderiv I b x v = η v := by
      rw [j.self_of_nhds v,mfderiv_extChartAt_self]
      rfl
    apply n
    rw [← H]
    apply d _ c
    rw [pair,H,← Submodule.mem_bot ℝ,← k]
    exact ⟨_,⟨_,rfl⟩,rfl⟩
  obtain ⟨L,h⟩ := P
  obtain ⟨v,c,j⟩ := chart_probe I x L
  refine ⟨v,c,fun b => ?_⟩
  have J : mvfderiv I v x = L := by
    ext a
    rw [j.self_of_nhds a,mfderiv_extChartAt_self]
    rfl
  change A.map x L = _ at h
  rw [pair,J,h,pair]

theorem overlap_probe (t : A.OverlapAt Z C x) (d : CMDiff ∞ g) :
    ∃ w y : X → ℝ, CMDiff ∞ w ∧ CMDiff ∞ y ∧
      (∀ b, A.pair w b x = A.pair g b x) ∧ (∀ b, A.pair y b x = Z.pair w b x) ∧
      A.pair w w x = A.pair g g x ∧ Z.pair w w x ≤ C * A.pair g g x ∧
      A.pair y y x ≤ C ^ 2 * A.pair g g x ∧ Z.pair y y x ≤ C * A.pair y y x := by
  obtain ⟨w,a,h,m,e⟩ := t g d
  obtain ⟨v,b,u⟩ := horizontal_probe e
  obtain ⟨y,c,l,r,_⟩ := t v b
  have B : A.pair y y x = A.pair v v x := by rw [l,A.pair_comm v,l]
  rw [← B] at r
  refine ⟨w,y,a,c,h,fun b => (l b).trans (u b),by rw [h,A.pair_comm g,h],m,?_,r⟩
  have Q := (Z.mixed_square w y x).trans
    (mul_le_mul m r (Z.pair_nonneg _ _) ((Z.pair_nonneg _ _).trans m))
  rw [← u,← l] at Q
  rcases (A.pair_nonneg y x).eq_or_lt with o|o
  · rw [← o]
    exact mul_nonneg (sq_nonneg _) (A.pair_nonneg _ _)
  apply le_of_mul_le_mul_right _ o
  linarith only [Q]
end DiffusionSymbol
end
end LiYau
