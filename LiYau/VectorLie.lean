import LiYau.LieSmoothFlow
import LiYau.VectorCombination
import LiYau.LieDivergence
import LiYau.VectorClosedForm

/-! # Smooth variable coefficient systems in the global frame of a Lie group -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}


def invariant (w : GroupLieAlgebra I X) : Field I X :=
  ⟨mulInvariantVectorField w,Horizontal.Integration.field_smooth w⟩

variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X]

theorem invariant_adjoint (μ : Measure X) [μ.IsHaarMeasure] (w : GroupLieAlgebra I X) :
    ∃ A, Adjoint μ (invariant w) A := by
  obtain ⟨a,p⟩ := Horizontal.divergence μ w
  refine ⟨fun _ => a,continuous_const,fun f c k => ?_⟩
  rw [integral_const_mul]
  exact p f c k

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
theorem frame_adjoints (μ : Measure X) [μ.IsHaarMeasure] (W : ι → GroupLieAlgebra I X)
    {b : κ → ι → X → ℝ} (c : ∀ j i, CMDiff ∞ (b j i)) :
    HasAdjoints μ (fun j => combine (fun i => invariant (W i)) (b j) (c j)) := by
  choose A D using fun i => invariant_adjoint μ (W i)
  exact fun j => ⟨_,adjoint_combine D (c j)⟩

theorem frame_dirichlet (μ : Measure X) [μ.IsHaarMeasure] (W : ι → GroupLieAlgebra I X)
    {b : κ → ι → X → ℝ} (c : ∀ j i, CMDiff ∞ (b j i)) :
    (form μ (fun j => combine (fun i => invariant (W i)) (b j) (c j))).IsDirichlet :=
  dirichlet μ _ (frame_adjoints μ W c)

end VectorForm
end
end LiYau
