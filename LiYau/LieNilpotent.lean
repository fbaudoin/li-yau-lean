import LiYau.LieLargeCover
import LiYau.GroupGlobalDoubling
import LiYau.LieGroupGradient

/-! # Global Li–Yau and H.-Q. Li estimates on connected nilpotent Lie groups -/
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

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
local notation "𝔤" => GroupLieAlgebra I X


variable [LieModule.IsNilpotent (GroupLieAlgebra I X) (GroupLieAlgebra I X)]

theorem nilpotent_doubling :
    let : MetricSpace X := h.generates.metric
    ∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c := by
  have g := h.generates
  have b := h.generates.control
  obtain ⟨R,p,c,hc,Dbl⟩ := h.doubling μ
  intro
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) a.metric)
  obtain ⟨N,nil⟩ := Large.tower_nil V
  obtain ⟨W⟩ := Large.weights V N
  obtain ⟨F,ρ,C,H⟩ := Large.atlas W nil g
  obtain ⟨B,e⟩ := H.volume a μ
  exact global_doubling e p hc Dbl

theorem nilpotent_estimates :
    let : MetricSpace X := h.generates.metric
    ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ := by
  have b := h.generates.control
  obtain ⟨c,q,w⟩ := h.nilpotent_doubling μ
  intro
  have a : ControlDistance V := b
  exact ⟨_,_,localGroupA_pos q,localGroupDelta_one q,a.estimates_zero q w⟩

theorem nilpotent_gradient :
    let : MetricSpace X := h.generates.metric
    ∃ C ≥ (1:ℝ), GradientEstimate μ V (fun _ => C) :=
  h.gradient_global μ (h.nilpotent_doubling μ)

end Hormander
end Horizontal
end
end LiYau
