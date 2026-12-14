import LiYau.SymbolVerticalSigned

/-! # Equivalent forms of the analytic hypotheses -/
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

omit K d s [CompleteSpace X] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem fourth_of_energy (V : Z.VerticalEnergy μ p) (L : IsLocallyFiniteMeasure μ)
    (w : ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → ∀ a T : ℝ, 0 < a → a < T →
      ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x, Z.pair (evolve μ p f t) (evolve μ p f t) x ≤ M) :
    Z.FourthData μ p := by
  intro f c l a T i r
  obtain ⟨M,w⟩ := w f c l a T i r
  obtain ⟨B,h⟩ := V f c l a T i r
  refine ⟨|M| * B,fun t ht => ?_⟩
  let u := evolve μ p f t
  have S : CMDiff ∞ u := (evolve_smooth q c.continuous l).slice (i.trans_le ht.1)
  have D (x) : (Z.pair u u x)^2 ≤ |M| * Z.pair u u x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((w t ht x).trans (le_abs_self _)) (Z.pair_nonneg _ _)
  have L := (h t ht).1.const_mul |M|
  have H : Integrable (fun x => (Z.pair u u x)^2) μ :=
    L.mono' ((Z.pair_reg S S).continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact D x)
  refine ⟨H,(integral_mono H L D).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h t ht).2 (abs_nonneg _)

include j cd n y k

/-- Under generalized CD, the two standing heat assumptions together are
equivalent to integrated fourth moments for compactly supported smooth data. -/
theorem analytic_iff_fourth :
    (A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)) ↔
      A.FourthData μ p ∧ Z.FourthData μ p := by
  have := s.locallyFinite
  constructor
  · rintro ⟨w,mass⟩
    constructor
    · apply fourth_of_energy q (fun f c l => finite_horizontal s K q c l) s.locallyFinite
      intro f c l a T i r
      obtain ⟨M,h⟩ := w f c l a T i r
      exact ⟨M,fun t ht x => (h t ht x).1⟩
    · apply fourth_of_energy q (vertical_of_bounds s d q K j cd n y k mass w) s.locallyFinite
      intro f c l a T i r
      obtain ⟨M,h⟩ := w f c l a T i r
      exact ⟨M,fun t ht x => (h t ht x).2⟩
  rintro ⟨F,G⟩
  exact ⟨fourth_gradients s d q K j cd n y F G,fourth_conservative s d q K j cd n y k F G⟩

theorem mass_iff_vertical (w : A.GradientBounds Z μ p) :
    (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) ↔ Z.VerticalEnergy μ p :=
  ⟨fun m => vertical_of_bounds s d q K j cd n y k m w,conservative_of_energy s d q K j cd n y k w⟩

end DiffusionSymbol
end
end LiYau
