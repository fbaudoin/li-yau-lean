import LiYau.VectorLocalOscillation
import LiYau.TransportOverlap

/-! # A global L¹ Poincaré inequality from bracket generation on a compact manifold -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ,E) E}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {e : OpenPartialHomeomorph X E} {U W : Set E} {f : X → ℝ} {x : X}
local notation "J" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace X] [PreconnectedSpace X] [Nontrivial X]
  (s : SmoothDensity I μ ν)
include s

theorem SmoothDensity.global_l1 (b : ∀ x, BracketRank V x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, CMDiff ∞ f → ∃ a : ℝ,
      (∫ y, |f y - a| ∂μ) ≤ C * ∫ z, horizontalNorm V f z ∂μ := by
  let _ := s.nontrivial_model
  let _ := s.locallyFinite
  let _ := s.full
  let α := {f : X → ℝ // CMDiff ∞ f}
  let F : α → X → ℝ := fun f => f.val
  let D : α → ℝ := fun f => ∫ z, horizontalNorm V f.val z ∂μ
  have t (x : X) : ∃ U ∈ 𝓝 x, ∃ a, Transport.Bound μ F D a U := by
    obtain ⟨U,n,_,C,p,t⟩ := s.local_oscillation b x
    choose a j using fun f : α => t f.val f.property
    exact ⟨U,n,a,C,p,j⟩
  obtain ⟨C,p,h⟩ := Transport.glue_bounds (fun f => f.property.continuous) t
  exact ⟨C,p,fun f c => h ⟨f,c⟩⟩

end
end LiYau.VectorForm
