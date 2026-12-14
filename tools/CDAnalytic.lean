import LiYau.SymbolExhaustion
import LiYau.SymbolProportional

/-! # Generalized curvature-dimension with geometric assumptions at infinity

Run `lake env lean tools/CDAnalytic.lean` after building LiYau.
These examples supply the analytic hypotheses to the two manuscript
corollaries and the full weak-solution estimate.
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
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)

/- The spatial criterion supplies both heat assumptions with arbitrary coupling. -/
include j cd n y k in
example {C : ℝ} (u : 0 ≤ C) (h : CMDiff ∞ f)
    (g : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (w : ∀ x, 0 ≤ f x ∧ -(C*f x) ≤ A.operator s f x ∧ A.pair f f x ≤ C*(f x)^2) :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  obtain ⟨b,mass⟩ := exhaustion_analytic s d q K j cd n y k u h g w
  exact cd_li_yau s d q K mass j cd n y k b

include n y in
example (H : (A.calculus s Z).CD (-ρ₁) ρ 0 N) :
    A.FourthData μ p ∧ Z.FourthData μ p :=
  uncoupled_both_fourth s d q K n y H

variable {D : Set X} (compact : IsCompact D) {C : ℝ} (pC : 0 ≤ C)
  (z : ∀ x ∉ D, ∀ f g : X → ℝ, Z.pair f g x = C * A.pair f g x)
include compact pC z j cd n y k

example {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let b := dimensionFactor κ ρ
    let C := ballConstant (BG.A b N) (BG.delta b) (thetaA (BG.A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(BG.A b N * max 0 (-ρ₁)) * r)) *
        ∫ x in ball o r, √(A.pair f f x) ∂μ :=
  by
    obtain ⟨w,mass⟩ := proportional_analytic s d q K j cd n y k compact pC z
    exact cd_poincare s d q K mass j cd n y k w hr c

variable [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ}

/-- The unique heat-potential representative satisfies the form Li–Yau
inequality and the full signed-curvature estimate along gradient flows. -/
example (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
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
  obtain ⟨w,mass⟩ := proportional_analytic s d q K j cd n y k compact pC z
  exact cd_weak s d q K mass j cd n y k w jT v

omit compact pC z in
example (bumps : ∃ B, A.Bumps s B) (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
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
  obtain ⟨w,mass⟩ := (analytic_iff_bumps s d q K j cd n y k).mpr bumps
  exact cd_weak s d q K mass j cd n y k w jT v

omit compact pC z in
example [CompactSpace X] :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  proportional_analytic s d q K j cd n y k isCompact_univ (le_refl 0)
    (fun x hx => (hx (mem_univ x)).elim)

end DiffusionSymbol
end
end LiYau
