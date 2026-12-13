import LiYau.SymbolBEClassical
import LiYau.SymbolInteriorGradient

/-! # Bakry–Émery Li–Yau on a complete smooth symbol space

The analytic data are a smooth positive density and a smooth positive kernel
representing the form heat flow. Conservation and gradient boundedness are
conclusions of the argument.
-/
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
include h n

theorem heat_gradient (f : X → ℝ) (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (a T : ℝ) (i : 0 < a) (_ : a < T) :
    ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x, A.pair (evolve μ p f t) (evolve μ p f t) x ≤ M := by
  have := s.locallyFinite
  obtain ⟨B,v⟩ := data_bound s K c k
  exact A.interior_gradient s h n (evolve_smooth q c.continuous k)
    (fun _ j => evolve_equation s K q c k j) d (fun t j x => (v t j x).1)
    (finite_horizontal s K q c k) a T i

theorem bakry_conservative :
    ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1 :=
  be_conservative s d q K h n (heat_gradient s d q K h n)

theorem bakry_kernel (r : 0 ≤ ρ₁) : A.PointwiseLY p (N/2) 0 1 :=
  be_kernel s d q K h n (heat_gradient s d q K h n) r

theorem bakry_signed :
    A.PointwiseLY p (BG.A 1 N) (BG.A 1 N * max 0 (-ρ₁)) (BG.delta 1) := by
  have H := cd_li_yau s d q K (bakry_conservative s d q K h n)
    (trivial_commutes A s) (ordinary_cd s h) n one_pos le_rfl
    (trivial_bounds (heat_gradient s d q K h n))
  simpa [dimensionFactor] using H.2.2

variable [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ}

theorem bakry_smooth {t : ℝ} (r : 0 ≤ ρ₁)
    (c : Curvature.Smooth I (Ioo 0 T) u)
    (e : ∀ t ∈ Ioo 0 T, timeD u t = A.operator s (u t))
    (v : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x)
    (i : t ∈ Ioo 0 T) (x : X) :
    A.pair (log ∘ u t) (log ∘ u t) x ≤ deriv (fun s => log (u s x)) t + N/(2*t) :=
  be_smooth s d q K h n (heat_gradient s d q K h n) r c e v i x

theorem bakry_weak (r : 0 ≤ ρ₁) (i : 0 < T)
    (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T (N/2) 0 1 u
        (fun t x => ∫ y, p t x y ∂τ) :=
  be_weak s d q K h n (heat_gradient s d q K h n) r i v
end DiffusionSymbol
end
end LiYau
