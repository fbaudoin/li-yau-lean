import LiYau.SymbolJetBound

/-! # Transfer of pointwise two-gradient estimates to positive weak solutions -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

variable [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} {τ : Measure X} {t M Λ δ T : ℝ}
  (K : h.Kernel p) {d : h.EnergyDominant} (m : h.Intrinsic d)
  (a : 0 < M) (l : 0 ≤ Λ) (z : 0 < δ) (L : h.HasLY d p M Λ δ)
open FormData.IsDirichlet.Kernel
include K m a l z L
variable [Nonempty X] [I.Boundaryless] {u : ℝ → X → ℝ} {Z : DiffusionSymbol I X}

omit [FiniteDimensional ℝ E] in
theorem weak_two (q : SmoothKernel I p)
    {w α β : ℝ → ℝ} (b : ∀ t > 0, 0 < w t)
    (r : ∀ t > 0, ∀ y x, let g := log ∘ p t y
      A.pair g g x + w t * Z.pair g g x ≤ α t * deriv (fun s => log (p s y x)) t + β t)
    (j : 0 < T) (v : D.PositiveWeak T u) :
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      h.SolutionLY d T M Λ δ u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t (w t) (α t) (β t) x := by
  obtain ⟨η,k,e⟩ := K.positive_strip h d m a l z L j v
  refine ⟨η,k,e,K.trace_LY h d m a l z L k,?_⟩
  intro t ht x
  have H := A.row_bound q ht.1 K.pos K.symm (b t ht.1).le (r t ht.1)
  exact potential_two K m a l z L (fun s hs y => (k.2.2.2.1 s hs y).1) q ht
    (b t ht.1) H x (k.2.2.2.1 t ht x).2
end DiffusionSymbol
end
end LiYau
