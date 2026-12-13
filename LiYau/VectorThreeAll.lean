import LiYau.VectorThreeInterior
import LiYau.VectorLocalBracket
import LiYau.VectorStepCompact

/-! # Local and compact Li–Yau theorems under the step-three condition alone -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]

variable [I.Boundaryless] [PreconnectedSpace X]

namespace SmoothDensity
variable [Nontrivial X] (h : SmoothDensity I μ ν)


open Bochner

theorem local_step_three (b : ∀ x, StepAtMost V x 3) :
    let A := h.correction V
    letI := ((h.localFlows V).accessible (fun x => (b x).bracket)).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ LocalInterior W A ∧ LocalEstimate W A ∧
      ∀ K : Set X, IsCompact K →
        ∃ r C, 0 < r ∧ 1 ≤ C ∧ Backward W A K r dgScale C ∧
          ∀ x ∈ K, ∀ R ≤ r, IsCompact (closedBall x R) := by
  let A := h.correction V
  have a := (h.localFlows V).accessible (fun x => (b x).bracket)
  have d := h.control (fun x => (b x).bracket)
  let _ := h.locallyFinite
  let _ := h.full
  let _ := h.nontrivial_model
  have l := a.interior (fun x => h.three_interior (h.correction_spec V) a (fun y => (b y).bracket) (b x))
  let _ := a.metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have z : LocalInterior W A := l
  exact ⟨d,z,z.local_ly,fun _ k => z.dg_local k⟩


theorem compact_step_three_all [CompactSpace X] (b : ∀ x, StepAtMost V x 3) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible (fun x => (b x).bracket)).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ LocalInterior W A ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, SmoothKernel I p ∧ 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, (form μ W).positiveSpectrum = smoothSpectrum W A ∧
            IsLeast (smoothSpectrum W A) r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r := by
  let _ := h.locallyFinite
  let _ := h.full
  have a := fun x => (b x).bracket
  obtain ⟨w,q,B,p,K,c⟩ := h.compact_smooth_kernel a
  have l := (h.local_step_three b).2.1
  let _ := ((h.localFlows V).accessible a).metric
  obtain ⟨⟨δ,M,j,k,u,_,f⟩,r,i,d⟩ := compact_estimates B K c w l
  obtain ⟨e,_⟩ := q.gap B K w
  rw [e] at i
  exact ⟨w,l,B,p,δ,M,c,j,k,q.estimates B K u (fun T _ => f T),r,e,i,d⟩

end SmoothDensity
end VectorForm
end
end LiYau
