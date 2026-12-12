import LiYau.IntervalLiYau

/-! # Optimality of the interval Li–Yau coefficient -/

open Real MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {A Λ δ : ℝ}

/-- The diagonal Gaussian term grows like the inverse square root of time.
No fixed nonnegative time correction can decrease the required log coefficient. -/
theorem coefficient_lower (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (h : heatKernelSpace.LY A Λ δ) : δ / 2 ≤ A := by
  by_contra! hA
  have hd : 0 < 1 / 2 - A / δ := sub_pos.mpr ((div_lt_iff₀ hδ).mpr (by linarith))
  let C := log (kernel 1 0 0) + Λ / δ + log 2 + log π / 2
  obtain ⟨r,hr⟩ := exists_gt (max 0 (C / (1 / 2 - A / δ)))
  have hr0 := (le_max_left _ _).trans_lt hr
  have hC := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hr)
  let s := exp (-r)
  have hs : 0 < s := exp_pos _
  have hs1 : s < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hr0)
  have hu := (heatKernelSpace.LY_iff_kernel_harnack hδ).mp h 0 0 0 s 1 hs hs1
  change log (kernel s 0 0) ≤ log (kernel 1 0 0) + harnackGap A Λ δ s 1 (dist (0:X) 0) at hu
  have hl := kernel_gaussian_lower hs 0 0
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero] at hl
  have hl' := Real.log_le_log (by positivity) hl
  have he : log s = -r := log_exp _
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) (by positivity),
    log_sqrt (by positivity),log_mul pi_pos.ne' hs.ne',he] at hl'
  rw [harnackGap,dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero,
    one_div,log_inv,he,neg_neg] at hu
  have hcorr : Λ * (1-s) / δ ≤ Λ / δ :=
    div_le_div_of_nonneg_right (by nlinarith) hδ.le
  unfold C at hC
  linarith

/-- Exact parameter range under the sign conventions of Definition def:LY. -/
theorem li_yau_iff (hΛ : 0 ≤ Λ) (hδ : 1 ≤ δ) :
    heatKernelSpace.LY A Λ δ ↔ δ / 2 ≤ A := by
  refine ⟨coefficient_lower hΛ (zero_lt_one.trans_le hδ),?_⟩
  intro hA t ht x
  obtain ⟨hf,he⟩ := li_yau t ht x
  refine ⟨hf,?_⟩
  filter_upwards [he] with y hy
  have hn := heatKernelSpace.Γ_nonneg (heatKernelSpace.logp x t) y
  have h1 := mul_le_mul_of_nonneg_right hδ hn
  have h2 := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hδ)
  have h3 := div_le_div_of_nonneg_right hA ht.le
  rw [show δ / 2 / t = δ * (1/2/t) by ring] at h3
  linarith

end LiYau.Interval
