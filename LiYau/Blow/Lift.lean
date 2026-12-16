import LiYau.Blow.Bound
import LiYau.Lie.LargeLift

/-! # Quantitative path lifting with bounded normalized distortion -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


set_option backward.isDefEq.respectTransparency false
variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
open Weighted LiYau.Rotation
variable {N : ℕ} {L R : E →L[ℝ] E →L[ℝ] E} (W : Weights (layers L N))
variable {F G : ℝ → E → X} {J M K : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E} {u : E} {ρ C D : ℝ}
open Large (body_comp Speed field_inj cast_field section_at)
omit [Fintype ι] [I.Boundaryless]
def Good (C : ℝ) (A : E →L[ℝ] E) : Prop :=
  ∀ v, ‖v‖ ≤ C*‖A v‖ ∧ ‖A v‖ ≤ C*‖v‖

theorem injective (p : r ≠ 0) (j : Good D A) :
    Function.Injective (scale W r * A) := by
  intro u v e
  have l := congrArg (scale W r⁻¹) e
  change scale W r⁻¹ (scale W r (A u)) = scale W r⁻¹ (scale W r (A v)) at l
  rw [cancel' W p,cancel' W p] at l
  have k := (j (u-v)).1
  rw [map_sub,l,sub_self,norm_zero,mul_zero] at k
  exact sub_eq_zero.mp (norm_le_zero_iff.mp k)

theorem lift_speed (hd : 0 ≤ D) (p : r ≠ 0) (j : Good D A)
    (k : Body I P (Q (γ s)) (scale W r * A))
    (l : MDifferentiableAt I 𝓘(ℝ,E) Q (γ s)) (d : MDifferentiableAt 𝓘(ℝ,ℝ) I γ s)
    (e : P ∘ (Q ∘ γ) =ᶠ[𝓝 s] γ)
    (b : Speed I γ s (scale W r) C) :
    ∃ w, HasDerivAt (Q ∘ γ) w s ∧ ‖w‖ ≤ D*C := by
  obtain ⟨v,hv,he⟩ := b
  have a := (l.comp s d).hasMFDerivAt.hasFDerivAt
  have B := body_comp (φ:=Q ∘ γ) (z:=s) k a
  have g := B.2 (1:ℝ)
  rw [e.mfderiv_eq,ContinuousLinearMap.comp_apply,he] at g
  have g := (cast_field _ _ e.eq_of_nhds.symm ((T).symm (scale W r v))).symm.trans g
  have f := (T).symm.injective (field_inj _ _ _ g)
  let w : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (Q ∘ γ) s (1:ℝ)
  change scale W r v = scale W r (A w) at f
  have y := congrArg (scale W r⁻¹) f
  rw [cancel' W p,cancel' W p] at y
  refine ⟨w,a.hasDerivAt,?_⟩
  apply (j _).1.trans
  rw [← y]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

structure Chart (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (P : E → X) (L : Op) (ρ D : ℝ) : Prop where
  nonneg : 0 ≤ D
  center : P 0 = 1
  smooth : ∀ u, ContMDiffAt 𝓘(ℝ,E) I 1 P u
  bounds : ∀ u, ‖u‖ < ρ → ∃ A : Op, Good D A ∧ Body I P u (L * A)

theorem cover_path (p : r ≠ 0) (l : Chart I P (scale W r) ρ D) (ht : 0 ≤ t)
    (m : 0 ≤ C) (c : ContinuousOn γ (Icc 0 t)) (i : P u = γ 0) (b : ‖u‖ + D*C*t < ρ)
    (q : ∀ s ∈ Ioo 0 t, MDifferentiableAt 𝓘(ℝ,ℝ) I γ s ∧ Speed I γ s (scale W r) C) :
    ∃ v, P v = γ t ∧ ‖v‖ ≤ ‖u‖ + D*C*t := by
  have hd := l.nonneg
  apply continue_lift ht (by positivity) c
    (continuous_iff_continuousAt.mpr fun x => (l.smooth x).continuousAt) i b
  intro v hv
  obtain ⟨A,j,h⟩ := l.bounds v hv
  obtain ⟨Q,a,g⟩ := section_at (l.smooth v) h (injective W p j)
  have f := g.self_of_nhds.2.continuousAt.tendsto
  rw [a] at f
  refine ⟨Q,a,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr g,
    f.eventually (ball_mem_nhds v (show 0 < ρ-‖v‖ by linarith))] with x hx hy
  refine ⟨hx.self_of_nhds.1,hx.self_of_nhds.2.continuousAt,?_⟩
  intro s hs he
  subst x
  have w : ‖Q (γ s)‖ < ρ := by
    have this : dist (Q (γ s)) v < ρ-‖v‖ := hy
    rw [dist_eq_norm] at this
    linarith [norm_le_norm_sub_add (Q (γ s)) v]
  obtain ⟨B,d,z⟩ := l.bounds _ w
  exact lift_speed W hd p d z hx.self_of_nhds.2 (q s hs).1
    (((q s hs).1.continuousAt.eventually hx).mono fun _ h₀ => h₀.1) (q s hs).2


end Blow
end
end LiYau.Horizontal
