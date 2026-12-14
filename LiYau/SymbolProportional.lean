import LiYau.SymbolExteriorAnalytic

/-! # Generalized curvature-dimension for symbols proportional outside a compact set -/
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

variable {D : Set X} (compact : IsCompact D) {C : ℝ} (pC : 0 ≤ C)
  (z : ∀ x ∉ D, ∀ f g : X → ℝ, Z.pair f g x = C * A.pair f g x)
include compact pC z cd n

omit n d q K [CompleteSpace X] in
theorem proportional_bakry (x : X) (hx : x ∉ D) :
    A.BakryAt s ((ρ₁-κ+ρ*C)/(1+C)) (N*(1+C)) x := by
  intro f c
  have P : 0 < 1+C := by positivity
  have B := cd f c x 1 one_pos
  have E : Z.pair f f =ᶠ[𝓝 x] C • A.pair f f := by
    filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact z y hy f f
  have H := A.op_congr (g:=C • A.pair f f) s (Z.pair_reg c c) (contMDiff_const.mul (A.pair_reg c c)) E
  rw [A.op_scale s C (A.pair_reg c c),Pi.smul_apply,smul_eq_mul] at H
  simp only [Curvature.Calculus.iter,calculus,neg_neg,div_one,one_mul,H,z x hx] at B
  apply le_of_mul_le_mul_left _ P
  rw [mul_add, div_mul_eq_div_div, mul_div_cancel₀ _ P.ne',← mul_assoc,mul_div_cancel₀ _ P.ne']
  linarith only [B]

include j y k
theorem proportional_analytic :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  have h := proportional_bakry s cd compact pC z
  have b := exterior_bounds s d q K (by positivity : 0 < N*(1+C)) compact h
    (C:=C) (Z:=Z) (fun u _ x hx => (z x hx u u).le)
  exact ⟨b.1,conservative_of_energy s d q K j cd n y k b.1 b.2⟩

theorem proportional_li_yau :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  obtain ⟨w,mass⟩ := proportional_analytic s d q K j cd n y k compact pC z
  exact cd_li_yau s d q K mass j cd n y k w

end DiffusionSymbol
end
end LiYau
