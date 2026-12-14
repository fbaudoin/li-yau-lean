import LiYau.SymbolAnalyticIff
import LiYau.SymbolExteriorGradient

/-! # Heat estimates from geometric control at infinity -/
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

variable {D : Set X} (compact : IsCompact D) {R₀ C : ℝ}
  (h : ∀ x ∉ D, A.BakryAt s R₀ N x)
  (z : ∀ u : X → ℝ, CMDiff ∞ u → ∀ x ∉ D, Z.pair u u x ≤ C * A.pair u u x)
include compact h z n

theorem exterior_bounds : A.GradientBounds Z μ p ∧ Z.VerticalEnergy μ p := by
  have := s.locallyFinite
  have B (f : X → ℝ) (c : CMDiff ∞ f) (l : HasCompactSupport f)
      (a T : ℝ) (i : 0 < a) :
      ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x,
        A.pair (evolve μ p f t) (evolve μ p f t) x ≤ M ∧
        Z.pair (evolve μ p f t) (evolve μ p f t) x ≤ M := by
    obtain ⟨B,v⟩ := data_bound s K c l
    have H := evolve_smooth (μ:=μ) q c.continuous l
    obtain ⟨M,m⟩ := A.exterior_gradient s h n H
      (fun _ j => evolve_equation s K q c l j) d (fun t j x => (v t j x).1)
      (finite_horizontal s K q c l) compact a T i
    let u := evolve μ p f
    have V : ContinuousOn (fun r : ℝ × X => Z.pair (u r.1) (u r.1) r.2) (Icc a T ×ˢ D) :=
      fun r hr => (Z.pair_smooth isOpen_Ioi H _ (i.trans_le hr.1.1) _).continuousAt.continuousWithinAt
    obtain ⟨J,g⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn V
    refine ⟨max M (max J (|C| * M)),fun t ht x => ⟨(m t ht x).trans (le_max_left _ _),?_⟩⟩
    apply le_trans _ (le_max_right _ _)
    by_cases w : x ∈ D
    · exact ((le_abs_self _).trans (g (t,x) ⟨ht,w⟩)).trans (le_max_left _ _)
    exact ((z _ (H.slice (i.trans_le ht.1)) x w).trans (mul_le_mul (le_abs_self _)
      (m t ht x) (A.pair_nonneg _ _) (abs_nonneg _))).trans (le_max_right _ _)
  refine ⟨fun f c l a T i _ => B f c l a T i,?_⟩
  intro f c l a T i r
  obtain ⟨M,m⟩ := B f c l a T i
  obtain ⟨L,hL⟩ := finite_horizontal s K q c l a T i r
  let χ := D.indicator (fun _ => |M|)
  have Y : Integrable χ μ :=
    (integrable_indicator_iff compact.measurableSet).mpr (integrableOn_const compact.measure_lt_top.ne)
  refine ⟨(∫ x, χ x ∂μ) + |C| * L,fun t ht => ?_⟩
  let u := evolve μ p f t
  have H : CMDiff ∞ u := (evolve_smooth q c.continuous l).slice (i.trans_le ht.1)
  have W (x) : Z.pair u u x ≤ χ x + |C| * A.pair u u x := by
    by_cases w : x ∈ D
    · rw [show χ x = |M| from indicator_of_mem w _]
      exact ((m t ht x).2.trans (le_abs_self _)).trans
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (A.pair_nonneg _ _)))
    rw [show χ x = 0 from indicator_of_notMem w _,zero_add]
    exact (z _ H x w).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (A.pair_nonneg _ _))
  have U := Y.add ((hL t ht).1.const_mul |C|)
  have F : Integrable (Z.pair u u) μ :=
    U.mono' (Z.pair_reg H H).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (Z.pair_nonneg _ _)];exact W x)
  refine ⟨F,(integral_mono F U W).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add Y ((hL t ht).1.const_mul _),integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hL t ht).2 (abs_nonneg _))

include j cd y k in
theorem exterior_analytic :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  obtain ⟨w,v⟩ := exterior_bounds s d q K n compact h z
  exact ⟨w,conservative_of_energy s d q K j cd n y k w v⟩

end DiffusionSymbol
end
end LiYau
