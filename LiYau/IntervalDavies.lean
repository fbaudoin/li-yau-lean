import LiYau.IntervalDaviesEnergy

/-! # The Davies–Gaffney inequality for the reflecting interval -/

open MeasureTheory Set Filter Topology Real Metric

namespace LiYau.Interval

variable {f φ : X → ℝ} {t D : ℝ} {E S : Set X}

/-- At the initial time the weight is one wherever the data are nonzero.
The excess weighted energy is controlled by the L² error of the heat flow. -/
theorem weighted_initial (l : ℝ) (h : LipschitzWith 1 φ) (hf : MemLp f 2 volume)
    (hz : ∀ᵐ x ∂volume, f x ≠ 0 → φ x = 0) (ht : 0 < t) :
    exp (-(2*l^2)*t) * (∫ x, weightExp l φ x * heat t f x ^ 2) ≤ ∫ x, f x ^ 2 := by
  have hw := weight_cont l h.continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hi := hf.integrable (by norm_num)
  have he := (heat_strong hf).2.const_mul C
  have H := ((tendsto_const_nhds (x := ∫ x, f x ^ 2)).add he)
  rw [mul_zero,add_zero] at H
  apply ge_of_tendsto H
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r hr hrt
  change 0 < r at hr
  apply (weighted_antitone l h hi hr ht (le_of_lt hrt)).trans
  have hn : 0 ≤ ∫ x, weightExp l φ x * heat r f x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (exp_pos _).le (sq_nonneg _)
  apply (mul_le_of_le_one_left hn (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) hr.le))).trans
  apply le_trans _ (add_le_add_left (heat_contraction hr hf) _)
  rw [← integral_const_mul,← integral_add (heat_memLp hr hi).integrable_sq
    (((heat_strong hf).1 r hr).const_mul C)]
  have hw' := (hw.mul ((heat_continuous hr hi).pow 2)).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  apply integral_mono_ae hw' ((heat_memLp hr hi).integrable_sq.add (((heat_strong hf).1 r hr).const_mul C))
  filter_upwards [hz] with x hx
  have hc := (le_abs_self _).trans (hC x (mem_univ _))
  have hc' : 0 ≤ C := (norm_nonneg _).trans (hC x (mem_univ _))
  change weightExp l φ x * heat r f x ^ 2 ≤ heat r f x ^ 2 + C * (heat r f x - f x)^2
  by_cases e : f x = 0
  · rw [e,sub_zero]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [weightExp,hx e,mul_zero,exp_zero,one_mul]
  exact le_add_of_nonneg_right (by positivity)

/-- The off-diagonal squared L² norm has exponent −D²/(2t). -/
theorem davies_l2 (hf : MemLp f 2 volume)
    (hs : ∀ᵐ x ∂volume, x ∉ E → f x = 0) (hS : MeasurableSet S)
    (hD : 0 ≤ D) (hsep : ∀ z ∈ E, ∀ w ∈ S, D ≤ dist z w) (ht : 0 < t) :
    (∫ x in S, heat t f x ^ 2) ≤ exp (-D^2 / (2*t)) * ∫ x, f x ^ 2 := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have e : heat t f = 0 := by
      funext x
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with y hy
      simp [hy (notMem_empty _)]
    rw [e]
    simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
    exact mul_nonneg (exp_pos _).le (integral_nonneg fun x => sq_nonneg _)
  let l := D / (2*t)
  let φ := fun x => infDist x E
  have hl : 0 ≤ l := by unfold l; positivity
  have h : LipschitzWith 1 φ := lipschitz_infDist_pt E
  have hz : ∀ᵐ x ∂volume, f x ≠ 0 → φ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => infDist_zero_of_mem (by by_contra e; exact hn (hx e))
  have hi := hf.integrable (by norm_num)
  have hw := ((weight_cont l h.continuous).mul
    ((heat_continuous ht hi).pow 2)).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
  have H : exp (2*l*D) * (∫ x in S, heat t f x ^ 2) ≤
      ∫ x, weightExp l φ x * heat t f x ^ 2 := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono_ae ((heat_memLp ht hi).integrable_sq.integrableOn.const_mul _)
      hw.integrableOn ?_) (setIntegral_le_integral hw
        (ae_of_all _ fun x => mul_nonneg (exp_pos _).le (sq_nonneg _)))
    filter_upwards [ae_restrict_mem hS] with x hx
    have d : D ≤ φ x := (le_infDist hE).mpr fun y hy => by rw [dist_comm]; exact hsep y hy x hx
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left d
      (by positivity : 0 ≤ 2*l))) (sq_nonneg _)
  have B := (mul_le_mul_of_nonneg_left H (exp_pos (-(2*l^2)*t)).le).trans
    (weighted_initial l h hf hz ht)
  rw [← mul_assoc,← exp_add,show -(2*l^2)*t + 2*l*D = -(-D^2/(2*t)) by
    unfold l; field_simp; ring,exp_neg] at B
  exact (inv_mul_le_iff₀ (exp_pos _)).mp B

end LiYau.Interval
