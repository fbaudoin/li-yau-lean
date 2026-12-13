import LiYau.VectorFiniteStep

/-! # The uniform local estimate at step-three points of a bracket-generating manifold -/
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
local notation "J" => 𝓘(ℝ,E)
variable {ι : Type*} {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ,E) E} {x : X} {z : E}
open VectorField
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
set_option backward.isDefEq.respectTransparency false
open Bochner
variable {A : ι → X → ℝ}
variable [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]


variable [PreconnectedSpace X] [Nontrivial E]

theorem SmoothDensity.three_interior (h : SmoothDensity I μ ν)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (a : Accessible V) (m : ∀ y, BracketRank V y)
    (d : StepAtMost V x 3) :
    InteriorAt V A x := by
  obtain ⟨F,u,v⟩ := h.volume_chart x
  obtain ⟨e,Y,h',i,c⟩ := u.fields v V
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source i))
  let D := Module.finBasis ℝ E
  obtain ⟨W,_,_,w,f⟩ := h'.extension c a m D D.span_eq (half_pos p)
    (z:=e x) (by rwa [mul_div_cancel₀ _ two_ne_zero])
  exact h'.interior_of_extension c b isOpen_ball
    ((ball_subset_ball (half_le_self p.le)).trans s) i (mem_ball_self (half_pos p)) f w
      (StepAtMost.interior_three (f.finite_step (ball_mem_nhds _ (half_pos p)) (h'.finite_step c i d))
        (euclideanCorrection_smooth W))

end
end LiYau.VectorForm
