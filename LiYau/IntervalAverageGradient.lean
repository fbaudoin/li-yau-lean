import LiYau.IntervalAverage
import LiYau.IntervalSlope

/-! # Gradient bounds for time averages, allowing time-dependent null sets -/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace LiYau.Interval

variable {f : X → ℝ} {K s : ℝ}

theorem lip_of_gamma (hc : Continuous f) (hf : localForm univ f)
    (hg : ∀ᵐ x ∂volume, gamma f x ≤ K) :
    LipschitzWith (Real.sqrt K).toNNReal f := by
  obtain ⟨a,ha⟩ := localForm_lift hf
  obtain ⟨p,hp,e,d⟩ := representative a
  have eq := (Continuous.ae_eq_iff_eq volume (acContinuous hp) hc).mp
    (EventuallyEq.trans (EventuallyEq.symm e) ha)
  have bd : ∀ᵐ (x : X) ∂volume, ‖deriv p x‖ ≤ ((Real.sqrt K).toNNReal:ℝ) := by
    filter_upwards [hg,d,slopeD_form ha] with x h j k
    rw [j,← k,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt h).trans (Real.le_coe_toNNReal _)
  rw [← eq]
  intro x y
  have h := ac_lip (x := x) (r := dist y x + 1) hp (ae_restrict_of_ae bd)
  exact h (mem_ball_self (by positivity)) (mem_ball.mpr (by linarith))

lemma heat_interval_integrable (hf : Integrable f volume) (hs : 0 < s) (x : X) :
    IntervalIntegrable (fun r => heat r f x) volume s (2*s) := by
  have c : ContinuousOn (fun r => heatJet 0 f r x) (Icc s (2*s)) :=
    (heatJet_cont 0 hf).comp (f := fun r => (r,x)) (by fun_prop)
      fun _ h => ⟨hs.trans_le h.1,trivial⟩
  simpa only [heatJet,timeSeries_zero,heat] using c.intervalIntegrable_of_Icc
    (by linarith : s ≤ 2*s)

theorem heatAverage_lip (hf : Integrable f volume) (hs : 0 < s) {k : ℝ≥0}
    (h : ∀ r ∈ Icc s (2*s), LipschitzWith k (heat r f)) :
    LipschitzWith k (heatAverage s f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have le : s ≤ 2*s := by linarith
  rw [dist_eq_norm,heatAverage,heatAverage,← mul_sub,← intervalIntegral.integral_sub
    (heat_interval_integrable hf hs x) (heat_interval_integrable hf hs y),
    norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/s)]
  have b : ∀ r ∈ uIoc s (2*s), ‖heat r f x - heat r f y‖ ≤ (k:ℝ) * dist x y := by
    rw [uIoc_of_le le]
    intro r hr
    rw [← dist_eq_norm]
    exact (h r (Ioc_subset_Icc_self hr)).dist_le_mul x y
  apply le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const b) (by positivity : 0 ≤ 1/s))
  rw [show 2*s-s = s by ring,abs_of_pos hs]
  exact le_of_eq (by field_simp)

theorem grad_avg (hf : Integrable f volume) (hs : 0 < s)
    (h : ∀ r ∈ Icc s (2*s), ∀ᵐ x ∂volume, gamma (heat r f) x ≤ K) :
    ∀ᵐ x ∂volume, gamma (heatAverage s f) x ≤ K := by
  have hK : 0 ≤ K := by
    obtain ⟨x,hx⟩ := (h s ⟨le_rfl,by linarith⟩).exists
    exact (sq_nonneg _).trans hx
  have hl : LipschitzWith (Real.sqrt K).toNNReal (heatAverage s f) := by
    apply heatAverage_lip hf hs
    intro r hr
    have p := hs.trans_le hr.1
    obtain ⟨a,_,e,_⟩ := heat_poisson p hf
    exact lip_of_gamma (heat_continuous p hf) (localForm_iff.mpr ⟨a,e⟩) (h r hr)
  simpa only [Measure.restrict_univ,Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Real.sq_sqrt hK] using (local_lipschitz isOpen_univ hl.lipschitzOnWith).2

end LiYau.Interval
