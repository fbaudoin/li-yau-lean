import LiYau.SymbolEffectiveCD

/-! # Both weak-solution estimates for the same trace in dimension one -/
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
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include j cd n y k

variable {u : ℝ → X → ℝ} {T : ℝ}

theorem line_weak [Nonempty X] (m : Module.finrank ℝ E = 1) (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    let b := dimensionFactor κ ρ
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T
        (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t ((2*ρ/3)*t)
        (BG.coeff b (-ρ₁) t) (BG.errorTerm b N (-ρ₁) t) x := by
  obtain ⟨b,mass⟩ := line_analytic s d q K j cd n y k m
  exact cd_weak s d q K mass j cd n y k b jT v

theorem line_weak_nonnegative [Nontrivial X] (m : Module.finrank ℝ E = 1) (r : 0 ≤ ρ₁) (jT : 0 < T)
    (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    let b := dimensionFactor κ ρ
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T (N*b^2/2) 0 b u U ∧
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T (N*(1+κ/ρ)/2) 0 1 u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t ((2*ρ/3)*t) b (N*b^2/(2*t)) x := by
  have := s.locallyFinite
  have := s.full
  obtain ⟨w,mass⟩ := line_analytic s d q K j cd n y k m
  obtain ⟨τ,b,h,F,Y⟩ := cd_weak_nonnegative s d q K mass j cd n y k w r jT v
  obtain ⟨η,e,_,L⟩ := bakry_weak s d q K (line_effective s d j cd n y k m r)
    (by positivity) le_rfl jT v
  rw [h η e] at L
  exact ⟨τ,b,h,F,L,Y⟩
end DiffusionSymbol
end
end LiYau
