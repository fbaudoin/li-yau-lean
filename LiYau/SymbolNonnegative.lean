import LiYau.SymbolKernelTwo

/-! # The uninflated dimension factor in nonnegative curvature -/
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

omit k in
theorem nonnegative_two (v : 0 ≤ ρ₁) {t : ℝ} (i : 0 < t) (o x : X) :
    let g := log ∘ p t o
    let r := dimensionFactor κ ρ
    A.pair g g x + (2*ρ/3)*t * Z.pair g g x ≤
      r * deriv (fun s => log (p s o x)) t + N*r^2/(2*t) := by
  have B := kernel_two s d q K mass j (ρ₁:=0)
    (Curvature.Calculus.lower_curvature cd (neg_le_neg v)) n y w i o x
  simpa only [BG.coeff,BG.errorTerm,neg_zero,mul_zero,zero_mul,zero_div,zero_add,
    add_zero,zero_pow (by decide : 2 ≠ 0)] using B

theorem nonnegative_ly (v : 0 ≤ ρ₁) :
    let r := dimensionFactor κ ρ
    0 < N*r^2/2 ∧ 1 ≤ r ∧ A.PointwiseLY p (N*r^2/2) 0 r := by
  have b := dimensionFactor_ge k y
  have l := zero_lt_one.trans_le b
  refine ⟨by positivity,b,?_⟩
  intro t i o x
  have h := nonnegative_two s d q K mass j cd n y w v i o x
  rw [add_zero,div_div]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (Z.pair_nonneg _ _))).trans h
end DiffusionSymbol
end
end LiYau
