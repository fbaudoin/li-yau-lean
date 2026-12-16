import LiYau.CarnotDilation
import LiYau.Lie.IntegrateEquiv
import LiYau.Lie.GeneratedLY
import LiYau.Lie.GroupGradient

/-! # From a stratified Lie algebra to smooth dilations of the group -/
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

set_option backward.isDefEq.respectTransparency false
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

namespace Stratification
variable {s : ℕ} (G : Stratification V s) [SimplyConnectedSpace X]
include G


omit [I.Boundaryless] [SimplyConnectedSpace X] [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [Fintype ι] in
theorem hormander : Hormander V := G.generate

omit [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [Fintype ι] in
theorem dilation (r : ℝ) (p : 0 < r) :
    ∃ T : X ≃ₜ* X, ContMDiff I I ∞ T ∧ ContMDiff I I ∞ T.symm ∧
      Scales V T.toMulEquiv r ∧ ∀ i, mfderiv I I T 1 (G.basis i) =
        r^(i.1.val+1) • mulInvariantVectorField (G.basis i) (T 1) := by
  obtain ⟨T,m,n,j⟩ := Integration.integrate_equiv (G.linear p.ne') (G.preserves r)
  change ∀ v, mfderiv I I T 1 v = mulInvariantVectorField (G.dil r v) (T 1) at j
  refine ⟨T,m,n,?_,?_⟩
  · intro i
    have e := j (V i)
    rw [G.dil_first] at e
    unfold mulInvariantVectorField at *
    rw [map_smul] at e
    exact e
  intro i
  rw [j,G.dil_basis]
  unfold mulInvariantVectorField
  rw [map_smul]

omit [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [Fintype ι] in
theorem grading : ∃ D : Grading V G.Index, D.dimension = G.dimension := by
  obtain ⟨T,m,n,j,k⟩ := G.dilation 2 (by norm_num)
  exact ⟨⟨T,m,n,j,G.basis,fun i => i.1.val+1,k⟩,G.weight_sum⟩

end Stratification
end Horizontal
end
end LiYau
