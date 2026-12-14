import LiYau.SymbolSquareGraph

/-! # Deducing the heat hypotheses from a spatial operator estimate -/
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

omit d [CompleteSpace X] in
theorem fourth_of_graph (g : A.SquareGraph Z s) : Z.FourthData μ p := by
  have := s.locallyFinite
  intro f c l a T i _
  obtain ⟨B,h⟩ := evolve_graph s q K c l
  obtain ⟨M,m⟩ := g B
  refine ⟨M + 2*B^2*M,fun t ht => ?_⟩
  let u := evolve μ p f t
  have j := i.trans_le ht.1
  have C : CMDiff ∞ u := (evolve_smooth q c.continuous l).slice j
  obtain ⟨b,e,r⟩ := h t j
  obtain ⟨p₁,p₂⟩ := m u C b e r u (by simp)
  obtain ⟨q₁,q₂⟩ := m u C b e r (u*u) (by simp)
  have bound (x : X) : (Z.pair u u x)^2 ≤
      (Z.operator s (u*u) x)^2 + 2*B^2*(Z.operator s u x)^2 := by
    have H : (u x)^2 ≤ B^2 := sq_le_sq.mpr ((b.1 x).trans (le_abs_self _))
    rw [Z.op_product s C C]
    nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg (Z.operator s u x)),
      sq_nonneg (2*u x * Z.operator s u x + Z.pair u u x),
      sq_nonneg (u x * Z.operator s u x + Z.pair u u x)]
  have U := q₁.add (p₁.const_mul (2*B^2))
  have J : Integrable (fun x => (Z.pair u u x)^2) μ :=
    U.mono' ((Z.pair_reg C C).continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact bound x)
  refine ⟨J,(integral_mono J U bound).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add q₁ (p₁.const_mul _),integral_const_mul]
  exact add_le_add q₂ (mul_le_mul_of_nonneg_left p₂ (by positivity))

include j cd n y k in
theorem graph_analytic (a : A.SquareGraph A s) (z : A.SquareGraph Z s) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  have F := fourth_of_graph s q K a
  have G := fourth_of_graph s q K z
  exact ⟨fourth_gradients s d q K j cd n y F G,fourth_conservative s d q K j cd n y k F G⟩

end DiffusionSymbol
end
end LiYau
