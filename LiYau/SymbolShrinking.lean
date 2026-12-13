import LiYau.SymbolEvolve
import LiYau.VectorBump

/-! # Smooth densities shrinking to a point and convergence of weighted averages -/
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
variable [MeasurableSpace X] {μ : Measure X} [BorelSpace X]
  [IsFiniteMeasureOnCompacts μ] {o : X} {f : ℕ → X → ℝ}

structure Shrinking (I : ModelWithCorners ℝ E H) (μ : Measure X) (o : X) (f : ℕ → X → ℝ) : Prop where
  smooth : ∀ n, CMDiff ∞ (f n)
  compact : ∀ n, HasCompactSupport (f n)
  nonneg : ∀ n x, 0 ≤ f n x
  mass : ∀ n, (∫ x, f n x ∂μ) = 1
  small : ∀ U ∈ 𝓝 o, ∀ᶠ n in atTop, tsupport (f n) ⊆ U

theorem shrinking [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (o : X) :
    ∃ f, Shrinking I μ o f := by
  obtain ⟨ε,_,a,l⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  choose g c k v b e using fun n =>
    bump I isCompact_singleton isOpen_ball (singleton_subset_iff.mpr (mem_ball_self (x:=o) (a n)))
  have m (n) : 0 < ∫ x, g n x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (b n x).1)
      ((c n).continuous.integrable_of_hasCompactSupport (k n))).mpr
    apply (isOpen_ne_fun (c n).continuous (continuous_const (y:=(0:ℝ)))).measure_pos μ
    exact ⟨o,by simp [show g n o = 1 from (e n o (mem_singleton _)).self_of_nhds]⟩
  refine ⟨fun n x => (∫ x, g n x ∂μ)⁻¹ * g n x,fun n => contMDiff_const.mul (c n),
    fun n => (k n).mul_left,fun n x => mul_nonneg (inv_nonneg.mpr (m n).le) (b n x).1,
    fun n => by rw [integral_const_mul,inv_mul_cancel₀ (m n).ne'],?_⟩
  intro U h
  obtain ⟨r,j,u⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [(tendsto_nhdsWithin_iff.mp l).1.eventually (gt_mem_nhds j)] with n hn
  apply Subset.trans _ ((v n).trans ((ball_subset_ball hn.le).trans u))
  exact closure_mono fun x hx => right_ne_zero_of_mul hx
omit [IsManifold I ∞ X] in
theorem Shrinking.average (a : Shrinking I μ o f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : X → F} (c : Continuous g) :
    Tendsto (fun n => ∫ z, f n z • g z ∂μ) atTop (𝓝 (g o)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  filter_upwards [a.small _ (c.continuousAt.preimage_mem_nhds (ball_mem_nhds (g o) (half_pos h)))]
    with n hn
  have j := (a.smooth n).continuous.integrable_of_hasCompactSupport (μ:=μ) (a.compact n)
  have l : Integrable (fun z => f n z • g z) μ := ((a.smooth n).continuous.smul c).integrable_of_hasCompactSupport
    (μ:=μ) ((a.compact n).smul_right)
  rw [dist_eq_norm,← show (∫ z, f n z • g o ∂μ) = g o by
    rw [integral_smul_const,a.mass,one_smul],← integral_sub l (j.smul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (j.mul_const (ε/2)) ?_) ?_
  · filter_upwards with z
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (a.nonneg _ _)]
    by_cases b : f n z = 0
    · simp [b]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact
      (mem_ball.mp (hn (subset_tsupport _ b))).le) (a.nonneg _ _)
  rw [integral_mul_const,a.mass,one_mul]
  exact half_lt_self h

end DiffusionSymbol
end
end LiYau
