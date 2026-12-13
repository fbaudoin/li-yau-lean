import LiYau.VectorDelayedLog

/-! # Positive-time Li–Yau with unit logarithmic time coefficient -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
variable {T : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
local notation "L" => Ioo (0:ℝ) T
include B K

omit [I.Boundaryless] [CompactSpace X] in
theorem orbit_pair (h : (D₁).Orbit (Ioo 0 T) u v) (a : s ∈ L) (b : t ∈ L) (d : s < t) (x : X) :
    K.version v t x = ∫ y, p (t-s) x y * v s y ∂μ := by
  rw [K.version_pair h a b b.1 (half_strip _ b).2 d x,K.pair_eq (sub_pos.mpr d) _ EventuallyEq.rfl]

theorem orbit_log [Nontrivial X] (q : WeakRegular μ V) (w : SubunitDistance V)
    (l : IsLeast (form μ V).positiveSpectrum r) (j : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ T > 0, ∀ u, (form μ V).PositiveWeak T u →
      ∀ v, (D₁).Orbit (Ioo 0 T) u v →
      ∀ t ∈ Ioo 0 T, s ≤ t → ∀ x, LogBound V (K.version v) t x 1 M := by
  have a : 0 < s/4 := by positivity
  obtain ⟨C,c,i⟩ := delayed_relative B K q w l a
  let M := C * exp (r*(s/4)) + 1
  have m : 0 < M := by unfold M; positivity
  have p := l.1.1
  refine ⟨(M^2 + M)/r,by positivity,fun T h u b v e t z j₁ x => ?_⟩
  have d : s/4 < t := by linarith
  have n : s/4 ∈ Ioo 0 T := ⟨a,d.trans z.2⟩
  have pos : ∀ {t}, t ∈ Ioo 0 T → ∀ y, 0 < K.version v t y := K.version_pos e isOpen_Ioo half_strip b.2
  have y : ∀ᵐ y ∂μ, 0 ≤ v (s/4) y := by
    filter_upwards [K.version_ae e a n (half_strip _ n).2] with y hy
    rw [hy]
    exact (pos n y).le
  obtain ⟨D,g,f⟩ := i (t-s/4) (by linarith) (v (s/4)) y x
  have r₁ := g.comp_sub_const t (s/4)
  have r₂ : HasDerivAt (fun z => K.version v z x) D t := by
    apply r₁.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds z,lt_mem_nhds d] with u hu hv
    exact orbit_pair B K e n hu hv x
  have r₃ := (q.orbit_caloric B K h b e).joint (show (t,x) ∈ Ioo 0 T ×ˢ (univ : Set X)
    from ⟨z,mem_univ _⟩)
  rw [LogBound,log_energy V r₃.space (pos z x),(r₂.log (pos z x).ne').deriv,one_mul]
  apply log_cost (pos z x) (Real.sqrt_nonneg _) _ z.1 p m.le
  rw [← funext (orbit_pair B K e n z d),← orbit_pair B K e n z d x] at f
  refine f.trans (mul_le_mul_of_nonneg_right ?_ (pos z x).le)
  rw [show -(r*(t-s/4)) = r*(s/4) + -(r*t) by ring,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

end
end LiYau.VectorForm
