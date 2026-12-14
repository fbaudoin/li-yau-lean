import LiYau.SymbolEffectiveCD

/-! # Ball inequalities with the effective dimension in dimension one -/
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

variable [Nontrivial X] (m : Module.finrank ℝ E = 1)
include m

theorem line_poincare {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let M := N*(1+κ/ρ)
    let C := ballConstant (BG.A 1 M) (BG.delta 1) (thetaA (BG.A 1 M))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(BG.A 1 M * max 0 (-ρ₁)) * r)) *
        ∫ x in ball o r, √(A.pair f f x) ∂μ :=
by
  have H := line_lower s d j cd n y k m
  have P : 0 < N*(1+κ/ρ) := by positivity
  have L := cd_poincare s d q K (bakry_conservative s d q K H P)
    (trivial_commutes A s) (ordinary_cd s H) P one_pos le_rfl
    (trivial_bounds (heat_gradient s d q K H P)) hr c
  have E : max 0 (-(min ρ₁ 0)) = max 0 (-ρ₁) := by
    rcases le_total ρ₁ 0 with l|l
    · rw [min_eq_left l]
    rw [min_eq_right l,neg_zero,max_self,max_eq_left (neg_nonpos.mpr l)]
  simp only [E] at L
  simpa [dimensionFactor] using L

theorem line_uniform (v : 0 ≤ ρ₁) {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let M := N*(1+κ/ρ)
    let C := ballConstant (BG.A 1 M) (BG.delta 1) (thetaA (BG.A 1 M))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * ∫ x in ball o r, √(A.pair f f x) ∂μ :=
by
  have H := line_poincare s d q K j cd n y k m hr c
  simpa [max_eq_left (neg_nonpos.mpr v)] using H
end DiffusionSymbol
end
end LiYau
