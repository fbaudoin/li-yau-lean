import LiYau.VectorStepBracket
import LiYau.VectorBracketGap

/-! # All-time compact Li–Yau and optimal spectral decay under rotations by first brackets -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {α : Type*} [Fintype α] {Z : α → Field I X} {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
set_option backward.isDefEq.respectTransparency false

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

variable [I.Boundaryless] [CompactSpace X] [Nontrivial X] [PreconnectedSpace X]
open FormData.IsDirichlet
open Bochner
theorem SmoothDensity.compact_bracket_rotations (b : ∀ x, StepTwo V x)
    (r : ∀ i j, Rotates V (lie (V i) (V j)))
    (u : ∀ i, Adjoint μ (V i) 0) :
    let A := s.correction V
    letI := s.locallyFinite
    letI := ((s.localFlows V).accessible (fun x => (b x).bracket)).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, SmoothKernel I p ∧ 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, (form μ W).positiveSpectrum = smoothSpectrum W A ∧
            IsLeast (smoothSpectrum W A) r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r := by
  let _ := s.nontrivial_model
  let _ := s.locallyFinite
  let _ := s.full
  exact s.compact_rotations (Z:=brackets V) b b (fun k => r k.1 k.2)
    (fun k => divergence_free_bracket s (u k.1) (u k.2))

end
end LiYau.VectorForm
