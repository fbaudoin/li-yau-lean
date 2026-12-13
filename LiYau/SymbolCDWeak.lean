import LiYau.SymbolWeakTwo
import LiYau.SymbolNonnegative

/-! # Generalized CD, unique initial measures and two gradients for weak solutions -/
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
  (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
  (w : A.GradientBounds Z μ p)
include mass j cd n y k w
variable [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ}

/-- The unique heat-potential representative satisfies the form Li–Yau
inequality and the full signed-curvature estimate along gradient flows. -/
theorem cd_weak (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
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
  have := s.locallyFinite
  have := s.full
  obtain ⟨a,l,h⟩ := cd_li_yau s d q K mass j cd n y k w
  have e := A.isClosure s
  exact weak_two K (e.intrinsic s d) a (mul_nonneg a.le (le_max_left _ _))
    (zero_lt_one.trans_le l) ((pointwise_iff K e q.rows).mp h) q
    (fun t ht => by positivity) (fun _ i => kernel_two s d q K mass j cd n y w i) jT v
theorem cd_weak_nonnegative (r : 0 ≤ ρ₁) (jT : 0 < T)
    (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    let b := dimensionFactor κ ρ
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T (N*b^2/2) 0 b u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t ((2*ρ/3)*t) b (N*b^2/(2*t)) x := by
  have := s.locallyFinite
  have := s.full
  obtain ⟨a,l,h⟩ := nonnegative_ly s d q K mass j cd n y k w r
  have e := A.isClosure s
  exact weak_two K (e.intrinsic s d) a le_rfl (zero_lt_one.trans_le l)
    ((pointwise_iff K e q.rows).mp h) q (fun t ht => by positivity)
    (fun _ i => nonnegative_two s d q K mass j cd n y w r i) jT v

end DiffusionSymbol
end
end LiYau
