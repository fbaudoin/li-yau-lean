import LiYau.SymbolFourthShift

/-! # Conservation from integral gradient bounds -/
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

/-- Local-in-time fourth moments, with no bound at time zero. -/
def FourthData (A : DiffusionSymbol I X) (μ : Measure X) (p : ℝ → X → X → ℝ) :=
  ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → A.Fourth μ (evolve μ p f)

variable (F : A.FourthData μ p) (G : Z.FourthData μ p)
include j cd n y F G

theorem fourth_classical :
    A.ClassicalBG μ p (dimensionFactor κ ρ) N (max 0 (-ρ₁)) := by
  have := s.locallyFinite
  intro t i _ f c l b m u x
  have L : dimensionFactor κ ρ = 1+κ/(2*ρ/3) := by unfold dimensionFactor; field_simp
  have S := evolve_smooth (μ:=μ) q c.continuous l
  have V (t) (ht : 0 < t) (z) : 0 < evolve μ p f t z :=
    average_pos K ht c.continuous l b m z
  have E (t) (ht : 0 < t) := evolve_equation s K q c l ht
  have C := fourth_positive A s S V E j
    (Curvature.Calculus.lower_curvature cd (le_max_right 0 (-ρ₁))) n
    (by positivity : 0 < 2*ρ/3) L (by ring) d (F f c l) (G f c l) (finite_time s K c l) i x
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (Z.pair_nonneg _ _))).trans C

include k in
theorem fourth_conservative :
    ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1 := by
  have := s.locallyFinite
  have := s.full
  obtain ⟨a,l,h⟩ := bg_curvature s d q K k y n (fourth_classical s d q K j cd n y F G)
  have e := A.isClosure s
  intro t ht x
  exact K.conservative _ e.dominant (e.intrinsic s d) a
    (mul_nonneg a.le (le_max_left _ _)) (zero_lt_one.trans_le l)
    ((pointwise_iff K e q.rows).mp h) ht x

end DiffusionSymbol
end
end LiYau
