import LiYau.VectorTailLY

/-! # Li–Yau and sharp positive-time gradient decay for a compact smooth bracket-generating system -/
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

theorem compact_positive_time [CompactSpace X]
    (b : ∀ x, BracketRank V x) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    ∃ B : ∀ i, Adjoint μ (W i) (A i),
      ∃ p, (dirichlet μ W (adjointsOf B)).Kernel p ∧ SmoothRows I p ∧
        (form μ W).positiveSpectrum = smoothSpectrum W A ∧
        ∃ r, IsLeast (smoothSpectrum W A) r ∧
          ∀ s > 0, IsGreatest {l | Delayed W A B p l s} r ∧
            ∃ M > 0, TailLY μ W A p s M := by
  let _ := h.locallyFinite
  let _ := h.full
  have a := h.global_l1 b
  obtain ⟨w,q,B,p,K,c⟩ := h.compact_kernel b
  let _ := ((h.localFlows V).accessible b).metric
  obtain ⟨e,_,r,i,_,_⟩ := q.gap B K w
  have l := i
  rw [← e] at l
  refine ⟨B,p,K,c,e,r,i,fun s j => ⟨⟨delayed B K q w l a j,?_⟩,tail_ly B K q w l j⟩⟩
  rintro t ⟨C,m,d⟩
  exact smooth_bound_after B K m ((eventually_ge_atTop s).mono fun u k => (d u k).1) i.1

end SmoothDensity
end VectorForm
end
end LiYau
