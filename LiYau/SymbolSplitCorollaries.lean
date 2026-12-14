import LiYau.SymbolCommonRange
import LiYau.SymbolSplitAnalytic
import LiYau.SymbolShellGrowth
import LiYau.SymbolCDWeak

/-! # Generalized CD with bounded overlap on a dense set -/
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

theorem transverse_analytic (t : A.Transverse Z) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  split_analytic s d q K j cd n y k t.bounded le_rfl

theorem dominated_analytic {C : ℝ} (l : 0 ≤ C)
    (h : ∀ (x : X) (g : X → ℝ), CMDiff ∞ g → Z.pair g g x ≤ C * A.pair g g x) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  split_analytic s d q K j cd n y k (overlap_of_domination h) l

theorem common_analytic {C : ℝ} (l : 0 ≤ C) (h : A.CommonBound Z C) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  split_analytic s d q K j cd n y k (h.bounded l) l

variable {Λ : ℝ} (h : A.BoundedOverlap Z Λ) (l : 0 ≤ Λ)
include h l

theorem split_height : A.HasHeight s :=
  (analytic_iff_height s d q K j cd n y k).mp (split_analytic s d q K j cd n y k h l)

/-- A second commuting auxiliary symbol for the same horizontal operator
inherits both heat properties even if its own overlap is unbounded. -/
theorem split_transfer {Z' : DiffusionSymbol I X} {R' ρ' κ' N' : ℝ}
    (j' : (A.calculus s Z').Commutes) (cd' : (A.calculus s Z').CD (-R') ρ' κ' N')
    (n' : 0 < N') (y' : 0 < ρ') (k' : 0 ≤ κ') :
    A.GradientBounds Z' μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  (analytic_iff_height s d q K j' cd' n' y' k').mpr (split_height s d q K j cd n y k h l)

theorem split_li_yau :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  obtain ⟨b,mass⟩ := split_analytic s d q K j cd n y k h l
  exact cd_li_yau s d q K mass j cd n y k b

theorem split_poincare {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let b := dimensionFactor κ ρ
    let C := ballConstant (BG.A b N) (BG.delta b) (thetaA (BG.A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(BG.A b N * max 0 (-ρ₁)) * r)) *
        ∫ x in ball o r, √(A.pair f f x) ∂μ := by
  obtain ⟨b,mass⟩ := split_analytic s d q K j cd n y k h l
  exact cd_poincare s d q K mass j cd n y k b hr c

theorem split_uniform (v : 0 ≤ ρ₁) {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let b := dimensionFactor κ ρ
    let C := ballConstant (BG.A b N) (BG.delta b) (thetaA (BG.A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * ∫ x in ball o r, √(A.pair f f x) ∂μ := by
  obtain ⟨b,mass⟩ := split_analytic s d q K j cd n y k h l
  exact cd_uniform s d q K mass j cd n y k b v hr c

variable [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ}

theorem split_weak (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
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
  obtain ⟨b,mass⟩ := split_analytic s d q K j cd n y k h l
  exact cd_weak s d q K mass j cd n y k b jT v

theorem split_weak_nonnegative (r : 0 ≤ ρ₁) (jT : 0 < T)
    (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    let b := dimensionFactor κ ρ
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T (N*b^2/2) 0 b u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t ((2*ρ/3)*t) b (N*b^2/(2*t)) x := by
  obtain ⟨b,mass⟩ := split_analytic s d q K j cd n y k h l
  exact cd_weak_nonnegative s d q K mass j cd n y k b r jT v

end DiffusionSymbol
end
end LiYau
