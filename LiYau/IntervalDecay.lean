import LiYau.IntervalIntertwine

/-! # Gradient contraction and exponential decay on the Neumann interval -/

open Real MeasureTheory Set Filter
namespace LiYau.Interval

variable {t : ℝ} {f : X → ℝ}

lemma decay_tail (n : ℕ) (ht : 1 ≤ t) :
    decay (n+1) t ≤ exp (-π^2 * t) * exp (-1) ^ n := by
  rw [decay,← exp_natCast_mul,← exp_add,exp_le_exp]
  have h : π^2 + n ≤ rate (n+1) := by
    simp only [rate,freq,Nat.cast_add,Nat.cast_one,mul_pow]
    have hn : (0:ℝ) ≤ n := by positivity
    have hp : 1 ≤ π ^ 2 := by nlinarith [pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (n:ℝ)^2 + 2*n by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ t),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ))]

noncomputable def tailConstant := ∑' n : ℕ, 2 * exp (-1)^n

lemma sine_large (ht : 1 ≤ t) (x y : X) :
    |sineRow t x y| ≤ exp (-π^2 * t) * tailConstant := by
  have hs := sine_summable (zero_lt_one.trans_le ht) x y
  have hn := ((summable_nat_add_iff 1).mpr hs).norm
  have hz : sineTerm 0 t x y = 0 := by simp [sineTerm,freq]
  rw [sineRow,hs.tsum_eq_zero_add,hz,zero_add,← Real.norm_eq_abs,tailConstant,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun n => ?_)
    ((majorant zero_lt_one).mul_left _))
  apply (sineTerm_bound (n+1) t x y).trans
  exact (mul_le_mul_of_nonneg_left (decay_tail n ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

noncomputable def decayConstant := max (exp (π^2)) (tailConstant / nearConstant)

lemma decayConstant_pos : 0 < decayConstant := (exp_pos _).trans_le (le_max_left _ _)

theorem sine_exponential (ht : 0 < t) (x y : X) :
    |sineRow t x y| ≤ decayConstant * exp (-π^2 * t) * kernel t x y := by
  rcases le_total t 1 with h|h
  · have l : 1 ≤ decayConstant * exp (-π^2 * t) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
      rw [← exp_add,one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg π)]
    exact (sine_domination ht x y).trans (le_mul_of_one_le_left (kernel_pos ht x y).le l)
  have l : tailConstant ≤ decayConstant * nearConstant :=
    (div_le_iff₀ nearConstant_pos).mp (le_max_right _ _)
  apply (sine_large h x y).trans
  rw [mul_comm decayConstant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_left (kernel_large_lower h x y)
    decayConstant_pos.le)) (exp_pos _).le

lemma slope_memLp (hf : localForm univ f) : MemLp (slopeD f) 2 volume := by
  obtain ⟨a,ha⟩ := localForm_lift hf
  exact (Lp.memLp (grad a)).ae_eq (slopeD_form ha).symm

lemma heat_abs_slope_integrable (ht : 0 < t) (hf : localForm univ f) (x : X) :
    Integrable (fun y => kernel t x y * |slopeD f y|) volume :=
  ((kernel_slice ht x).memLp_of_hasCompactSupport (p := 2)
    (HasCompactSupport.of_compactSpace _)).integrable_mul (slope_memLp hf).norm

theorem gradient_of_domination (ht : 0 < t) (hf : localForm univ f) {C : ℝ}
    (h : ∀ x y : X, |sineRow t x y| ≤ C * kernel t x y) :
    ∀ᵐ x ∂volume, |slopeD (heat t f) x| ≤ C * heat t (fun y => |slopeD f y|) x := by
  filter_upwards [heat_intertwine ht hf] with x e
  rw [e,heat,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((heat_abs_slope_integrable ht hf x).const_mul C)
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x y) (abs_nonneg _)

/-- Bakry–Émery with coefficient one for all form data and all positive times. -/
theorem gradient_contraction (ht : 0 < t) (hf : localForm univ f) :
    ∀ᵐ x ∂volume, |slopeD (heat t f) x| ≤ heat t (fun y => |slopeD f y|) x := by
  simpa only [one_mul] using gradient_of_domination ht hf (C := 1)
    (fun x y => by simpa using sine_domination ht x y)

/-- The prefactor is uniform in time and in the initial form element. -/
theorem gradient_decay (ht : 0 < t) (hf : localForm univ f) :
    ∀ᵐ x ∂volume, |slopeD (heat t f) x| ≤
      decayConstant * exp (-π^2 * t) * heat t (fun y => |slopeD f y|) x :=
  gradient_of_domination ht hf (sine_exponential ht)

end LiYau.Interval
