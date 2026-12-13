import LiYau.LieBalancedChart
import LiYau.LieConjugationControl
import LiYau.LieGroupGradient
import LiYau.GroupGlobalDoubling

/-! # Doubling and all-time estimates on groups with bounded adjoint action -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm
variable [PreconnectedSpace X] (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h
namespace Hormander

theorem uniform_doubling (a : Balanced.UniformConjugation X) :
    let : MetricSpace X := h.generates.metric
    ∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c := by
  have b := h.generates.control
  obtain ⟨R,p,c,hc,Dbl⟩ := h.doubling μ
  intro
  have d : ControlDistance V := b
  let : IsIsometricSMul X X := d.isometric
  let : CompleteSpace X := complete_left X
  have m := (identify μ V).intrinsic (dirichlet μ V) d.metric
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _ m
  have i : BallIntersection X := fun x y _ _ => (dirichlet μ V).intrinsic_balls _ m x y
  have a₀ : Balanced.UniformConjugation X := a
  obtain ⟨f,s⟩ := local_cost I X
  obtain ⟨K,k,j,l⟩ := Balanced.neighborhood a₀ s f
  obtain ⟨B,e⟩ := Balanced.volume μ i a₀ k j l
  exact global_doubling e p hc Dbl

theorem bounded_ad_doubling {B : ℝ} (a : ∀ x : X, ‖Ad I x‖ ≤ B) :
    let : MetricSpace X := h.generates.metric
    ∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c := by
  apply h.uniform_doubling μ
  have b := h.generates.control
  let : MetricSpace X := h.generates.metric
  have d : ControlDistance V := b
  intro U o
  exact (d.uniform_family (S:=univ) (fun x _ => a x) o).mono (fun _ q y => q y (mem_univ _))

theorem bounded_ad_estimates {B : ℝ} (a : ∀ x : X, ‖Ad I x‖ ≤ B) :
    let : MetricSpace X := h.generates.metric
    ∃ A δ, 0 < A ∧ 1 ≤ δ ∧ Estimates μ V A 0 δ := by
  have b := h.generates.control
  obtain ⟨c,q,w⟩ := h.bounded_ad_doubling μ a
  intro
  have d : ControlDistance V := b
  exact ⟨_,_,localGroupA_pos q,localGroupDelta_one q,d.estimates_zero q w⟩

theorem bounded_ad_gradient {B : ℝ} (a : ∀ x : X, ‖Ad I x‖ ≤ B) :
    let : MetricSpace X := h.generates.metric
    ∃ C ≥ (1:ℝ), GradientEstimate μ V (fun _ => C) :=
  h.gradient_global μ (h.bounded_ad_doubling μ a)

end Hormander
end Horizontal
end
end LiYau
