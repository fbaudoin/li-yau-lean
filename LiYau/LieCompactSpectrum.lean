import LiYau.LieEigenSpectrum

/-! # The first positive smooth eigenvalue is exactly the optimal gradient exponent -/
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


variable [CompactSpace X]


theorem compact_spectrum [Nontrivial X] :
    let : MetricSpace X := h.generates.metric
    let D := dirichlet μ V
    let d := (identify μ V).dominant D
    ∃ p, D.Kernel p ∧ (form μ V).positiveSpectrum = Eigen.smoothSpectrum V ∧
      ∃ r, IsLeast (Eigen.smoothSpectrum V) r ∧ IsGreatest (D.formRates d p) r ∧
        IsGreatest (smoothRates V μ p) r := by
  have b := h.generates.control
  obtain ⟨c,q,w⟩ := h.compact_doubling μ
  have g := h.compact_decay μ
  intro _ D d
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  have m := (identify μ V).intrinsic D a.metric
  let : μ.IsMulRightInvariant := right_of_doubling (D.intrinsic_ball_finite _ m 1) w
  obtain ⟨p,K,r,j,l⟩ := g
  have e := Eigen.spectrum K
  exact ⟨p,K,e,r,e ▸ j,l⟩

end Hormander
end Horizontal
end
end LiYau
