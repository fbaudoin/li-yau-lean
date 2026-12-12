import LiYau.IntervalGreenTest

/-! # Weak testing of the Green potential against the Neumann generator -/

open MeasureTheory Set Metric Filter Topology Function
namespace LiYau.Interval

variable {x w : X} {s T θ M : ℝ} {f g : X → ℝ} {U : Set X}

lemma green_row_bound (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) :
    (∫ y in ball x s, greenKernel (ball x s) w y) ≤ T/(1-θ) := by
  apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg hT.le (sub_nonneg.mpr hθ.le))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (potential_row hT hθ h hw)
    (ae_of_all _ (green_nonneg _ _)),green_mass hT hθ h hw]
  exact lifetime_bound hT hθ h hw

lemma potential_bound (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (b : ∀ y ∈ ball x s, |g y| ≤ M) (hw : w ∈ ball x s) :
    |potential (ball x s) g w| ≤ T/(1-θ)*M := by
  unfold potential
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((potential_row hT hθ h hw).mul_const M) ?_)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (green_row_bound hT hθ h hw)
      ((abs_nonneg _).trans (b w hw))
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [abs_mul,abs_of_nonneg (green_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (b y hy) (green_nonneg _ _ _)

lemma potential_outside (hw : w ∉ U) : potential U g w = 0 := by
  have e (y : X) : greenKernel U w y = 0 := by
    unfold greenKernel
    simp [killed_zero _ (show ¬ linked U w y from fun i => hw i.1)]
  simp [potential,e]

theorem potential_memLp (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (m : Measurable g) (b : ∀ y ∈ ball x s, |g y| ≤ M) :
    MemLp (potential (ball x s) g) 2 volume := by
  apply MemLp.of_bound (potential_meas _ m).aestronglyMeasurable |T/(1-θ)*M|
  apply ae_of_all
  intro w
  rw [Real.norm_eq_abs]
  by_cases hw : w ∈ ball x s
  · exact (potential_bound hT hθ h b hw).trans (le_abs_self _)
  rw [potential_outside hw,abs_zero]
  exact abs_nonneg _

lemma green_prod_integrable (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ) :
    Integrable (uncurry (greenKernel (ball x s)))
      ((volume.restrict (ball x s)).prod (volume.restrict (ball x s))) := by
  apply (integrable_prod_iff (green_meas _).aestronglyMeasurable).mpr
  constructor
  · exact (ae_restrict_mem measurableSet_ball).mono fun _ i => potential_row hT hθ h i
  apply (integrable_const (T/(1-θ))).mono'
    (green_meas _).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  change ‖∫ y in ball x s, ‖greenKernel (ball x s) w y‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (green_nonneg _ _ _)]
  exact green_row_bound hT hθ h hw

theorem potential_symm (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (m : Measurable g) (b : ∀ y ∈ ball x s, |g y| ≤ M) (cf : Continuous f) :
    (∫ w in ball x s, potential (ball x s) g w * f w) =
      ∫ y in ball x s, g y * potential (ball x s) f y := by
  let U := ball x s
  obtain ⟨N,hN⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have i : Integrable (uncurry fun w y => greenKernel U w y * g y * f w)
      ((volume.restrict U).prod (volume.restrict U)) := by
    refine ((green_prod_integrable hT hθ h).mul_bdd
      (m.comp measurable_snd).aestronglyMeasurable (c := M) ?_).mul_bdd
      (cf.measurable.comp measurable_fst).aestronglyMeasurable
      (c := N) (ae_of_all _ fun p => hN p.1 trivial)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with z hz
    exact b _ hz.2
  unfold potential
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap i]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by dsimp; rw [green_symm U w y]; ring

/-- Distributional equation against tests with continuous Neumann generator. -/
def Tested (U : Set X) (v b : X → ℝ) : Prop :=
  ∀ f g : X → ℝ, Continuous f → Continuous g → generator f g → tsupport f ⊆ U →
    (∫ x, v x * g x) + (∫ x, b x * f x) = 0

theorem potential_tested (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (m : Measurable g) (b : ∀ y ∈ ball x s, |g y| ≤ M) :
    Tested (ball x s) (potential (ball x s) g) ((ball x s).indicator g) := by
  intro u v cu cv p hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x s)
    (f := fun w => potential (ball x s) g w * v w)
    (fun _ hw => by rw [potential_outside hw,zero_mul]),potential_symm hT hθ h m b cv]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x s)
    (f := fun w => (ball x s).indicator g w * u w)
    (fun _ hw => by rw [indicator_of_notMem hw,zero_mul]),← neg_eq_iff_add_eq_zero,← integral_neg]
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  dsimp only; rw [indicator_of_mem hw,potential_generator hT hθ h hw hs p cu cv,mul_neg,neg_neg]

end LiYau.Interval
