import LiYau.SymbolLiftTests
import LiYau.SymbolCommonRange

/-! # Endpoint energies for two pointwise lifts -/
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

variable {A} {Z : DiffusionSymbol I X} {r B C : ℝ}

/-- The order-zero and order-three energies of a covector on the
horizontal range. Intermediates are bounded by convexity. -/
def CubicBound (A Z : DiffusionSymbol I X) (x : X)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (B : ℝ) : Prop :=
  ξ (A.map x ξ) ≤ B ∧ ∃ w y : TangentSpace I x →L[ℝ] ℝ,
    A.map x w = A.map x ξ ∧ Z.map x w = A.map x y ∧ y (Z.map x y) ≤ B

variable {ξ w y : TangentSpace I x →L[ℝ] ℝ}

theorem middle_cost (u : A.map x w = A.map x ξ) (v : Z.map x w = A.map x y)
    (p : ξ (A.map x ξ) ≤ B) (q : y (Z.map x y) ≤ B) :
    w (Z.map x w) ≤ B ∧ y (A.map x y) ≤ B := by
  have H := A.nonneg x (w-y)
  have L := Z.nonneg x (w-y)
  simp only [map_sub,sub_apply] at H L
  have W : w (A.map x w) = ξ (A.map x ξ) := by rw [u,A.symm,u]
  rw [A.symm x y w,← v,W] at H
  rw [Z.symm x w y,v] at L
  rw [show y (Z.map x w) = y (A.map x y) by rw [v]] at H
  rw [show w (A.map x y) = w (Z.map x w) by rw [v]] at L
  constructor <;> linarith only [H,L,p,q]

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless]

private theorem map_eq_of_pair {w : X → ℝ}
    (b : ∀ g, A.pair w g x = Z.pair f g x) :
    A.map x (mvfderiv I w x) = Z.map x (mvfderiv I f x) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro η
  obtain ⟨g,_,j⟩ := realize_covector (x:=x) (LinearMap.toContinuousLinearMap η)
  have H := b g
  rw [pair,pair,j] at H
  rw [map_sub,sub_eq_zero]
  exact H

theorem cubic_iff_lift :
    A.CubicBound Z x (mvfderiv I f x) B ↔ A.LiftCost Z f x 1 B := by
  constructor
  · rintro ⟨p,w,y,u,v,q⟩
    obtain ⟨g,c,e⟩ := realize_covector w
    obtain ⟨h,d,i⟩ := realize_covector y
    obtain ⟨a,b⟩ := middle_cost u v p q
    refine ⟨p,g,h,c,d,fun z => ?_,fun z => ?_,?_,?_,?_,?_⟩
    · rw [pair,pair,e,u]
    · rw [pair,pair,e,i,v]
    · rw [pair,e,u,A.symm,u]
      exact p
    · rwa [one_mul,pair,e]
    · rwa [one_pow,one_mul,pair,i]
    rwa [one_pow,one_mul,pair,i]
  rintro ⟨p,g,h,_,_,u,v,_,_,_,q⟩
  exact ⟨p,_,_,map_eq_of_pair u,(map_eq_of_pair v).symm,by simpa only [one_pow,one_mul] using! q⟩
end DiffusionSymbol
end
end LiYau
