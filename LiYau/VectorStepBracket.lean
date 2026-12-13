import LiYau.VectorStepRotation

/-! # Measure preservation by brackets of divergence-free fields -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] [Fintype α] {V : ι → Field I X} {Z : α → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
set_option backward.isDefEq.respectTransparency false
local notation "Y" => horizontal
variable [FiniteDimensional ℝ E]
namespace Bochner

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [SecondCountableTopology X] [CompactSpace X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  (s : SmoothDensity I μ ν)
include s

theorem divergence_free_bracket {v w : Field I X} (a : Adjoint μ v 0) (b : Adjoint μ w 0) :
    Adjoint μ (lie v w) 0 := by
  let _ := s.locallyFinite
  refine ⟨continuous_const,fun f c _ => ?_⟩
  have p := a.2 _ (smooth w c) (HasCompactSupport.of_compactSpace _)
  have q := b.2 _ (smooth v c) (HasCompactSupport.of_compactSpace _)
  have u (v w : Field I X) : Integrable (Y v (Y w f)) μ :=
    (smooth v (smooth w c)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [s.action v w c]
  rw [integral_sub (u v w) (u w v),p,q]
  simp

end Bochner
end
end LiYau.VectorForm
