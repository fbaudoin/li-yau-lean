import LiYau.SymbolRankOne
import LiYau.SymbolBakry

/-! # Generalized CD in one dimension at arbitrary coupling -/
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

omit j y k n d q K [CompleteSpace X] in
theorem proportional_bakry_family {C v : ℝ} (l : 0 ≤ C) (p : 0 < v)
    (z : ∀ x, ∀ f g : X → ℝ, Z.pair f g x = C*A.pair f g x) :
    A.BakryEmery s ((ρ₁-κ/v+ρ*C)/(1+v*C)) (N*(1+v*C)) := by
  intro f c x
  have P : 0 < 1+v*C := by positivity
  have B := cd f c x v p
  have E : Z.pair f f = C • A.pair f f := funext (fun x => z x f f)
  simp only [Curvature.Calculus.iter,calculus,neg_neg,E,A.op_scale s _ (A.pair_reg c c),
    Pi.smul_apply,smul_eq_mul,z] at B
  apply le_of_mul_le_mul_left _ P
  rw [mul_add, div_mul_eq_div_div, mul_div_cancel₀ _ P.ne',← mul_assoc,mul_div_cancel₀ _ P.ne']
  linarith only [B]

omit y k n q K [CompleteSpace X] in
theorem line_bakry [Nontrivial X] (m : Module.finrank ℝ E = 1) :
    ∃ C ≥ 0, ∀ v > 0, A.BakryEmery s ((ρ₁-κ/v+ρ*C)/(1+v*C)) (N*(1+v*C)) := by
  obtain ⟨C,l,z⟩ := line_constant d s j m
  exact ⟨C,l,fun v p => proportional_bakry_family s cd l p z⟩

theorem line_analytic (m : Module.finrank ℝ E = 1) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  rcases subsingleton_or_nontrivial X with i|i
  · exact scalar_analytic s d q K j cd n y k (a:=fun _ => 0)
      isCompact_univ continuousOn_const (fun x hx => (hx (mem_univ x)).elim)
  obtain ⟨C,l,z⟩ := line_constant d s j m
  exact proportional_analytic s d q K j cd n y k isCompact_empty l (fun x _ => z x)

theorem line_li_yau (m : Module.finrank ℝ E = 1) :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  obtain ⟨b,mass⟩ := line_analytic s d q K j cd n y k m
  exact cd_li_yau s d q K mass j cd n y k b

omit y k in
theorem line_bakry_kernel [Nontrivial X] (m : Module.finrank ℝ E = 1) :
    ∃ C ≥ 0, ∀ v > 0, 0 ≤ ρ₁-κ/v+ρ*C →
      A.PointwiseLY p (N*(1+v*C)/2) 0 1 := by
  obtain ⟨C,l,h⟩ := line_bakry s d j cd m
  exact ⟨C,l,fun v p e => bakry_kernel s d q K (h v p) (by positivity)
    (div_nonneg e (by positivity))⟩
end DiffusionSymbol
end
end LiYau
