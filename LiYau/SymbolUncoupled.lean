import LiYau.SymbolGraphAnalytic

/-! # The zero-coupling limit of generalized curvature-dimension -/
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
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ 0 N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)

include cd y
omit d q K [CompleteSpace X] in
theorem uncoupled_bakry : A.BakryEmery s ρ₁ N := by
  intro f c x
  let D := A.calculus s Z
  have B : (D.L f x)^2/N + ρ₁ * D.G f f x + ρ * D.Z f f x ≤ D.iter D.G f x := by
    have H : Continuous (fun r : ℝ => D.iter D.G f x + r * D.iter D.Z f x) := by fun_prop
    have l := H.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    rw [zero_mul,add_zero] at l
    apply ge_of_tendsto l
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [zero_div,sub_zero,neg_neg] using cd f c x r hr
  exact (le_add_of_nonneg_right (mul_nonneg y.le (Z.pair_nonneg f x))).trans B

include n
theorem uncoupled_conservative :
    ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1 :=
  bakry_conservative s d q K (uncoupled_bakry s cd y) n

theorem uncoupled_gradient (f : X → ℝ) (c : CMDiff ∞ f) (l : HasCompactSupport f)
    (a T : ℝ) (i : 0 < a) (r : a < T) :
    ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x, A.pair (evolve μ p f t) (evolve μ p f t) x ≤ M :=
  heat_gradient s d q K (uncoupled_bakry s cd y) n f c l a T i r

theorem uncoupled_fourth : A.FourthData μ p := by
  intro f c l a T i r
  have := s.locallyFinite
  obtain ⟨M,w⟩ := uncoupled_gradient s d q K cd n y f c l a T i r
  obtain ⟨B,h⟩ := finite_horizontal s K q c l a T i r
  refine ⟨|M| * B,fun t ht => ?_⟩
  let u := evolve μ p f t
  have S : CMDiff ∞ u := (evolve_smooth q c.continuous l).slice (i.trans_le ht.1)
  have D (x) : (A.pair u u x)^2 ≤ |M| * A.pair u u x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((w t ht x).trans (le_abs_self _)) (A.pair_nonneg _ _)
  have L := (h t ht).1.const_mul |M|
  have H : Integrable (fun x => (A.pair u u x)^2) μ :=
    L.mono' ((A.pair_reg S S).continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact D x)
  refine ⟨H,(integral_mono H L D).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h t ht).2 (abs_nonneg _)

theorem uncoupled_kernel (r : 0 ≤ ρ₁) : A.PointwiseLY p (N/2) 0 1 :=
  bakry_kernel s d q K (uncoupled_bakry s cd y) n r

end DiffusionSymbol
end
end LiYau
