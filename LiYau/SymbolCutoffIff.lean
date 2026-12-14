import LiYau.SymbolLYCut

/-! # A spatial characterization of the two analytic assumptions -/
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
theorem analytic_iff_cutoffs :
    (A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)) ↔
      A.LaplaceCutoffs s := by
  refine ⟨?_,cutoff_analytic s d q K j cd n y k⟩
  rintro ⟨w,mass⟩
  obtain ⟨a,b,L⟩ := cd_li_yau s d q K mass j cd n y k w
  exact ly_cutoffs s d q K a (mul_nonneg a.le (le_max_left _ _)) (zero_lt_one.trans_le b) L

theorem fourth_iff_cutoffs :
    (A.FourthData μ p ∧ Z.FourthData μ p) ↔ A.LaplaceCutoffs s :=
  (analytic_iff_fourth s d q K j cd n y k).symm.trans (analytic_iff_cutoffs s d q K j cd n y k)

theorem analytic_iff_ly :
    (A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)) ↔
      ∃ M Λ δ : ℝ, 0 < M ∧ 0 ≤ Λ ∧ 0 < δ ∧ A.PointwiseLY p M Λ δ := by
  constructor
  · rintro ⟨w,mass⟩
    obtain ⟨a,b,L⟩ := cd_li_yau s d q K mass j cd n y k w
    exact ⟨_,_,_,a,mul_nonneg a.le (le_max_left _ _),zero_lt_one.trans_le b,L⟩
  rintro ⟨_,_,_,a,b,c,L⟩
  exact cutoff_analytic s d q K j cd n y k (ly_cutoffs s d q K a b c L)

omit j cd n y k in
theorem bakry_cutoffs {r : ℝ} (h : A.BakryEmery s r N) (u : 0 < N) : A.LaplaceCutoffs s := by
  have b := BG.delta_one (le_refl (1:ℝ))
  have a := mul_pos (zero_lt_one.trans_le b) (BG.cost_pos (le_refl (1:ℝ)) u)
  exact ly_cutoffs s d q K a (mul_nonneg a.le (le_max_left _ _)) (zero_lt_one.trans_le b)
    (bakry_signed s d q K h u)

omit j in
/-- Ordinary curvature control of the horizontal operator suffices for arbitrary
coupling and auxiliary symbol satisfying the stated generalized CD inequality. -/
theorem analytic_of_bakry {r D : ℝ} (h : A.BakryEmery s r D) (u : 0 < D) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  ⟨cutoff_gradients s q K cd n y k (bakry_cutoffs s d q K h u),bakry_conservative s d q K h u⟩

omit j cd k in
theorem uncoupled_analytic (H : (A.calculus s Z).CD (-ρ₁) ρ 0 N) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  analytic_of_bakry s d q K H n y le_rfl (uncoupled_bakry s H y) n

omit j cd k in
theorem uncoupled_both_fourth (H : (A.calculus s Z).CD (-ρ₁) ρ 0 N) :
    A.FourthData μ p ∧ Z.FourthData μ p := by
  have := s.locallyFinite
  refine ⟨uncoupled_fourth s d q K H n y,?_⟩
  have L := bakry_cutoffs s d q K (uncoupled_bakry s H y) n
  apply fourth_of_energy q (vertical_cutoffs s q K H n le_rfl y L) s.locallyFinite
  intro f c l a T i r
  obtain ⟨M,w⟩ := (uncoupled_analytic s d q K n y H).1 f c l a T i r
  exact ⟨M,fun t ht x => (w t ht x).2⟩
end DiffusionSymbol
end
end LiYau
