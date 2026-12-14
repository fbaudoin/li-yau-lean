import LiYau.LiePotentialEstimate

/-! # Positive weak solutions on all finite and infinite Lie group strips -/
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
variable {J : Set ℝ} {U W : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

def StripEstimate (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (a b δ : ℝ) : Prop :=
  ∃ p, (dirichlet μ V).Kernel p ∧ VectorForm.SmoothKernel I p ∧
    ∀ J : Set ℝ, IsOpen J → OrdConnected J → (∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ J) →
      (∀ t ∈ J, 0 < t) → ∀ u : ℝ → X → ℝ,
      (form μ V).Weak J univ u ∧ FormData.Positive μ (J ×ˢ univ) u ↔
        Measurable ((J ×ˢ univ).indicator (fun z : ℝ × X => u z.1 z.2)) ∧
          ∃! ν : Measure X, SmoothTrace μ V p a b δ J u ν

theorem StripEstimate.kernel {a b δ : ℝ} (e : StripEstimate μ V a b δ) :
    KernelEstimate μ V a b δ := by
  obtain ⟨p,K,_,i⟩ := e
  refine ⟨p,K,K.of_weak_LY _ ?_⟩
  intro T t u h
  obtain ⟨_,ν,q,_⟩ := (i _ isOpen_Ioo ordConnected_Ioo (Ioo_mem_nhdsGT t)
    (fun _ x => x.1) u).mp h
  exact ⟨_,q.2.2.1 T t Subset.rfl⟩

variable [PreconnectedSpace X] (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h
namespace Hormander

theorem strip_iff :
    let : MetricSpace X := h.generates.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      (KernelEstimate μ V a b δ ↔ StripEstimate μ V a b δ) := by
  have l := h.generates.control
  have g := h
  intro _ a b δ i j k
  refine ⟨?_,StripEstimate.kernel⟩
  rintro ⟨p,K,L⟩
  have w : Hormander V := g
  exact ⟨p,K,w.smooth_kernel K,fun _ o c r s _ => w.smooth_trace_iff l K i j k L o c r s⟩

theorem positive_strips :
    let : MetricSpace X := h.generates.metric
    ∃ a b δ, 0 < a ∧ 0 ≤ b ∧ 1 ≤ δ ∧ StripEstimate μ V a b δ := by
  have e := h.strip_iff μ
  have l := h.estimates μ
  intro
  obtain ⟨a,b,δ,i,j,k,l⟩ := l
  exact ⟨a,b,δ,i,j,k,(e a b δ i j (by linarith)).mp l.1⟩

theorem polynomial_strips :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ StripEstimate μ V a 0 δ := by
  have e := h.strip_iff μ
  have g := h.polynomial_iff μ
  intro
  rw [g.1]
  exact exists_congr fun a => exists_congr fun δ =>
    and_congr_right fun i => and_congr_right fun j => e a 0 δ i le_rfl (by linarith)

end Hormander
end Horizontal
end
end LiYau
