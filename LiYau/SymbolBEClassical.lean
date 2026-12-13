import LiYau.SymbolBE
import LiYau.SymbolCDSmooth

/-! # Conservation and the classical Li–Yau constants from ordinary CD -/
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
variable {ρ₁ : ℝ}
local notation "Z₀" => trivialSymbol I X
variable (h : A.BakryEmery s ρ₁ N) (n : 0 < N)
  (w : ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → ∀ a T : ℝ, 0 < a → a < T → ∃ M : ℝ,
    ∀ t ∈ Icc a T, ∀ x, A.pair (evolve μ p f t) (evolve μ p f t) x ≤ M)
include h n w

omit h n s d q K [CompleteSpace X] [I.Boundaryless] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem trivial_bounds : A.GradientBounds (Z₀) μ p := by
  intro f c l a T i j
  obtain ⟨M,j⟩ := w f c l a T i j
  refine ⟨max M 0,fun t ht x => ⟨(j t ht x).trans (le_max_left _ _),?_⟩⟩
  rw [trivial_pair]
  exact le_max_right _ _

theorem be_conservative :
    ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1 :=
  conservative_of_energy s d q K (trivial_commutes A s) (ordinary_cd s h) n
    one_pos le_rfl (trivial_bounds w) (trivial_energy μ p)

theorem be_kernel (r : 0 ≤ ρ₁) : A.PointwiseLY p (N/2) 0 1 := by
  have B := nonnegative_ly s d q K (be_conservative s d q K h n w) (trivial_commutes A s)
    (ordinary_cd s h) n one_pos le_rfl (trivial_bounds w) r
  simpa [dimensionFactor] using B.2.2

theorem be_smooth [Nonempty X] {u : ℝ → X → ℝ} {T t : ℝ} (r : 0 ≤ ρ₁)
    (c : Curvature.Smooth I (Ioo 0 T) u)
    (e : ∀ t ∈ Ioo 0 T, timeD u t = A.operator s (u t))
    (v : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x)
    (i : t ∈ Ioo 0 T) (x : X) :
    A.pair (log ∘ u t) (log ∘ u t) x ≤ deriv (fun s => log (u s x)) t + N/(2*t) := by
  have B := cd_smooth_nonnegative s d q K (be_conservative s d q K h n w)
    (trivial_commutes A s) (ordinary_cd s h) n one_pos le_rfl (trivial_bounds w) c e v r i x
  simpa [dimensionFactor,trivial_pair] using B
theorem be_weak [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ} (r : 0 ≤ ρ₁) (i : 0 < T)
    (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T (N/2) 0 1 u
        (fun t x => ∫ y, p t x y ∂τ) := by
  have := s.locallyFinite
  have := s.full
  obtain ⟨τ,b,e,l,_⟩ := cd_weak_nonnegative s d q K (be_conservative s d q K h n w)
    (trivial_commutes A s) (ordinary_cd s h) n one_pos le_rfl (trivial_bounds w) r i v
  exact ⟨τ,b,e,by simpa [dimensionFactor] using l⟩

end DiffusionSymbol
end
end LiYau
