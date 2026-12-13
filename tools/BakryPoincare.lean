import LiYau

/-! # Same-ball L¹ Poincaré from ordinary curvature-dimension bounds

Run `lake env lean tools/BakryPoincare.lean` after building LiYau.
Use the zero auxiliary symbol to apply the two-gradient theorem. The factor
depending on the radius disappears for a nonnegative curvature lower bound.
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
variable {f : X → ℝ} {A : DiffusionSymbol I X}
variable [MeasurableSpace X] {μ : Measure X}
variable [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {N : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {ρ₁ : ℝ}
variable (h : A.BakryEmery s ρ₁ N) (n : 0 < N)
include h n

example {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let C := ballConstant (BG.A 1 N) (BG.delta 1) (thetaA (BG.A 1 N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(BG.A 1 N * max 0 (-ρ₁)) * r)) *
        ∫ x in ball o r, √(A.pair f f x) ∂μ := by
  have H := cd_poincare s d q K (bakry_conservative s d q K h n)
    (trivial_commutes A s) (ordinary_cd s h) n one_pos le_rfl
    (trivial_bounds (heat_gradient s d q K h n)) hr c
  simpa [dimensionFactor] using H

example (v : 0 ≤ ρ₁) {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let C := ballConstant (BG.A 1 N) (BG.delta 1) (thetaA (BG.A 1 N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * ∫ x in ball o r, √(A.pair f f x) ∂μ := by
  have H := cd_uniform s d q K (bakry_conservative s d q K h n)
    (trivial_commutes A s) (ordinary_cd s h) n one_pos le_rfl
    (trivial_bounds (heat_gradient s d q K h n)) v hr c
  simpa [dimensionFactor] using H

end DiffusionSymbol
end
end LiYau
