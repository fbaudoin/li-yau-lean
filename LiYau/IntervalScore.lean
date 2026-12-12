import LiYau.IntervalRevKernel
import LiYau.MainForms

/-! # Gaussian gradient bounds for the Neumann interval -/

open MeasureTheory Set Metric

namespace LiYau.Interval

noncomputable def scoreKernel : ScoreKernel X :=
  { entropyKernel with
    davies_gaffney := by
      intro E S hE hS _ _ t ht D hD hsep c hc
      apply davies_gaffney_avg hE hS ht hD hsep
      intro w hw
      change c * (volume E).toReal ≤ ∫ z in E, kernel t z w
      rw [mul_comm,← smul_eq_mul,← Measure.real_def,← setIntegral_const]
      have h : Continuous (fun z => kernel t z w) := by
        simpa only [show (fun z => kernel t z w) = kernel t w from
          funext fun z => kernel_symm t z w] using kernel_slice ht w
      apply integral_mono_ae (integrable_const _)
        (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      exact (ae_restrict_mem hE).mono fun z hz => hc z hz w hw }

noncomputable def gradientConstant := CBmain (1/2) 1 (thetaA (1/2))

/-- Theorem B(a) for the continuous derivative of each kernel column,
including at both reflecting endpoints. -/
theorem gaussian_gradient {t : ℝ} (ht : 0 < t) (y x : X) :
    |rowFlux t y x| ≤ gradientConstant /
      (Real.sqrt t * (volume (ball y (Real.sqrt t))).toReal) *
      Real.exp (-(dist x y ^ 2 / (gradientConstant * t))) := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hθ,h4,hA⟩ := thetaA_spec ha
  have H := scoreKernel.gradient_gaussian_main ha zero_lt_one hθ h4 hA (le_refl 0) li_yau ht y
  let g := fun z : X => gradientConstant /
      (Real.sqrt t * (volume (ball y (Real.sqrt t))).toReal) *
      Real.exp (-(dist z y ^ 2 / (gradientConstant * t)))
  let f := fun z : X => |rowFlux t y z|
  have cf : Continuous f := ((continuous_flux ht).comp
    (f := fun z : X => (z,y)) (by fun_prop)).abs
  have cg : Continuous g := by unfold g; fun_prop
  have e : (fun z => min (f z) (g z)) =ᵐ[volume] f := by
    change ∀ᵐ z ∂volume, Real.sqrt (gamma (fun w => kernel t w y) z) ≤
      gradientConstant / (Real.sqrt t * (volume (ball y (Real.sqrt t))).toReal) *
      Real.exp (gradientConstant * 0 * t - dist z y ^ 2 / (gradientConstant * t)) at H
    filter_upwards [H,column_slope ht y] with z h hz
    rw [gamma,hz,Real.sqrt_sq_eq_abs,mul_zero,zero_mul,zero_sub] at h
    exact min_eq_left h
  have eq := (Continuous.ae_eq_iff_eq volume (cf.inf cg) cf).mp e
  exact min_eq_left_iff.mp (congrFun eq x)

/-- One constant works simultaneously for the pointwise Gaussian bound
and for Theorem B(b) on every element of the form domain. -/
theorem theoremB_common :
    1 ≤ gradientConstant ∧
    (∀ t > 0, ∀ y x : X, |rowFlux t y x| ≤ gradientConstant /
      (Real.sqrt t * (volume (ball y (Real.sqrt t))).toReal) *
      Real.exp (-(dist x y ^ 2 / (gradientConstant * t)))) ∧
    ∀ t > 0, ∀ f : X → ℝ, localForm univ f →
      ∀ᵐ x ∂volume, ENNReal.ofReal (Real.sqrt (gamma (heat t f) x)) ≤
        ENNReal.ofReal gradientConstant * ∫⁻ y, ENNReal.ofReal (kernel t x y) *
          ENNReal.ofReal (Real.sqrt (gamma f y)) := by
  refine ⟨one_le_CBmain _ _ _,fun _ => gaussian_gradient,?_⟩
  intro t ht f hf
  filter_upwards [theoremB hf ht] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) bot_le)

end LiYau.Interval
