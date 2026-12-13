import LiYau.GroupPolynomialHaar
import LiYau.LieGroupGrowth
import LiYau.LieUnimodular

/-! # Elimination of the divergence correction under polynomial growth -/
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

theorem polynomial_haar :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 → μ.IsMulRightInvariant ∧
      (∀ v : GroupLieAlgebra I X, haarDiv μ v = 0) ∧
      ∀ f x, laplace μ V f x = ∑ i, horizontal (V i) (horizontal (V i) f) x := by
  have b := h.generates.control
  intro _ p
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) a.metric)
  let : μ.IsMulRightInvariant := p.unimodular
  exact ⟨inferInstance,div_zero μ,laplace_eq_sum μ V⟩

end Hormander
end Horizontal
end
end LiYau
