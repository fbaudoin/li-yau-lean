import LiYau.IntervalGeometry

/-! # A uniform near-diagonal lower bound at all scales -/

open MeasureTheory Set Metric Real
namespace LiYau.Interval

noncomputable def nearConstant := exp (-4) / (2 * √π)

lemma nearConstant_pos : 0 < nearConstant := by
  unfold nearConstant
  positivity

lemma ball_length_lower (z : X) {s : ℝ} (hs : 0 < s) :
    min s 1 ≤ (volume (ball z s)).toReal := by
  have b : min s 1 ≤ min ((z:ℝ)+s) 1 - max ((z:ℝ)-s) 0 := by
    simp only [min_def,max_def]
    split_ifs <;> linarith [z.property.1,z.property.2]
  rw [volume_ball,ENNReal.toReal_ofReal (le_trans (by positivity) b)]
  exact b

lemma kernel_large_lower {t : ℝ} (ht : 1 ≤ t) (z w : X) : nearConstant ≤ kernel t z w := by
  have l (y : X) : nearConstant ≤ kernel 1 y w := by
    apply le_trans _ (kernel_uniform_lower zero_lt_one y w)
    simp only [mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact exp_le_exp.mpr (by norm_num)
  rcases ht.eq_or_lt with e|h
  · rw [← e]
    exact l z
  have hp := sub_pos.mpr h
  calc
    nearConstant = ∫ y, kernel (t-1) z y * nearConstant := by
      rw [integral_mul_const,kernel_mass hp,one_mul]
    _ ≤ ∫ y, kernel (t-1) z y * kernel 1 y w :=
      integral_mono (((kernel_slice hp z).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _)
        (((kernel_slice hp z).mul (kernel_column zero_lt_one w)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun y => mul_le_mul_of_nonneg_left (l y) (kernel_pos hp z y).le)
    _ = _ := by rw [kernel_semigroup hp zero_lt_one,sub_add_cancel]

theorem near_diagonal {s : ℝ} (hs : 0 < s) (z w : X) (h : dist z w ≤ 4*s) :
    nearConstant / (volume (ball z s)).toReal ≤ kernel (s^2) z w := by
  refine (div_le_div_of_nonneg_left nearConstant_pos.le (by positivity)
    (ball_length_lower z hs)).trans ?_
  rcases le_total 1 s with l|l
  · rw [min_eq_right l,div_one]
    exact kernel_large_lower (one_le_pow₀ l) z w
  rw [min_eq_left l]
  apply le_trans _ (kernel_gaussian_lower (pow_pos hs 2) z w)
  rw [nearConstant,div_div,Real.sqrt_mul pi_pos.le,Real.sqrt_sq hs.le]
  have d : |(z:ℝ)-w| ≤ 4*s := by rwa [Subtype.dist_eq,Real.dist_eq] at h
  have b : -4 ≤ -((z:ℝ)-w)^2 / (4*s^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_le_sq.mpr (d.trans (le_abs_self _))]
  convert div_le_div_of_nonneg_right (exp_le_exp.mpr b)
    (by positivity : 0 ≤ 2 * (√π * s)) using 1
  ring

end LiYau.Interval
