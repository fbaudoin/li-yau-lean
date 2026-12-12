import LiYau.IntervalNearDiagonal

/-! # The sine kernel paired with the Neumann heat kernel -/

open Real MeasureTheory Set
namespace LiYau.Interval
noncomputable section

def sineTerm (n : ℕ) (t : ℝ) (x : X) (z : ℝ) :=
  weight n * (decay n t * sin (freq n * x)) * sin (freq n * z)

def sineRow (t : ℝ) (x : X) (z : ℝ) := ∑' n, sineTerm n t x z

variable {t : ℝ}

lemma sineTerm_bound (n : ℕ) (t : ℝ) (x : X) (z : ℝ) :
    ‖sineTerm n t x z‖ ≤ 2 * decay n t := by
  have hw : |weight n| ≤ 2 := by unfold weight; split <;> norm_num
  have h : 0 < decay n t := exp_pos _
  rw [sineTerm,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos h]
  apply (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
  exact mul_le_mul hw (mul_le_of_le_one_right h.le (abs_sin_le_one _)) (by positivity) (by norm_num)

lemma sine_summable (ht : 0 < t) (x : X) (z : ℝ) :
    Summable (fun n => sineTerm n t x z) :=
  (majorant ht).of_norm_bounded fun n => (sineTerm_bound n t x z).trans
    (mul_le_mul_of_nonneg_left (decay_bound n ht le_rfl) (by norm_num))

lemma sine_boundary (t : ℝ) (x : X) : sineRow t x 0 = 0 ∧ sineRow t x 1 = 0 := by
  simp [sineRow,sineTerm,freq,Real.sin_nat_mul_pi]

theorem sine_images (ht : 0 < t) (x y : X) :
    sineRow t x y = imageSum t (x-y) - imageSum t (x+y) := by
  let f := fun n : ℤ => harmonic t (x-y) n - harmonic t (x+y) n
  have hsub := harmonic_summable ht (x-y)
  have hadd := harmonic_summable ht (x+y)
  have hf : Summable f := hsub.sub hadd
  have hs : (∑' n, f n) = 2 * (imageSum t (x-y) - imageSum t (x+y)) := by
    unfold f
    rw [hsub.tsum_sub hadd,gaussian_identity ht,gaussian_identity ht,mul_sub]
  have he (n : ℤ) : f (-n) = f n := by
    simp only [f,harmonic,Int.cast_neg,neg_mul,neg_sq,cos_neg]
  have h0 : f 0 = 0 := by norm_num [f,harmonic]
  have h1 (n : ℕ) : f (↑n + 1) = sineTerm (n+1) t x y := by
    simp only [f,harmonic,Int.cast_add,Int.cast_natCast,Int.cast_one,sineTerm,weight,
      Nat.succ_ne_zero,ite_false,decay,rate,freq,Nat.cast_add,Nat.cast_one,
      mul_sub,mul_add,cos_sub,cos_add]
    ring_nf
  have hp := (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hn : Summable (fun n : ℕ => f (-(↑n + 1))) := by
    simpa only [he,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  rw [tsum_of_nat_of_neg_add_one hp hn,hp.tsum_eq_zero_add] at hs
  simp only [he,Nat.cast_add,Nat.cast_one,Nat.cast_zero,h0,h1] at hs
  have hz : sineTerm 0 t x y = 0 := by simp [sineTerm,freq]
  rw [sineRow,(sine_summable ht x y).tsum_eq_zero_add,hz]
  linarith

theorem sine_domination (ht : 0 < t) (x y : X) :
    |sineRow t x y| ≤ kernel t x y := by
  rw [sine_images ht,kernel_images ht,abs_le]
  constructor <;> linarith [image_pos ht (x-y),image_pos ht (x+y)]

end
end LiYau.Interval
