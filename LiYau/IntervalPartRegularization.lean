import LiYau.IntervalPartStrong

/-! # Positive-time smoothing and the weak part evolution -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

namespace SubHeat
variable {q : ℝ → MatrixKernel} (h : SubHeat q) {t s : ℝ}

lemma loss_norm (hs : 0 ≤ s) (u : H) :
    h.loss (s+s) u = ‖u‖^2 - ‖h.op s u‖^2 := by
  rw [loss,h.op_add hs hs,h.op_symm hs,real_inner_self_eq_norm_sq]

lemma loss_half_step (hs : 0 ≤ s) (u : H) :
    h.loss (s+s) (h.op s u) ≤ h.loss (s+s) u := by
  have b := sq_nonneg ‖h.op s (h.op s u) - u‖
  rw [norm_sub_sq_real,h.op_symm hs,real_inner_self_eq_norm_sq] at b
  rw [h.loss_norm hs,h.loss_norm hs]
  linarith

lemma loss_grid (hs : 0 ≤ s) (u : H) (n : ℕ) :
    (n+1:ℝ) * h.loss (s+s) (h.op (n*s) u) ≤ ‖u‖^2 - ‖h.op s (h.op (n*s) u)‖^2 := by
  induction n with
  | zero => simp [h.loss_norm hs]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul (n:ℝ) 1 s,one_mul,add_comm ((n:ℝ)*s) s,h.op_add hs (by positivity)]
    have b := mul_le_mul_of_nonneg_left (h.loss_half_step hs (h.op (n*s) u))
      (show 0 ≤ (n:ℝ)+1 by positivity)
    rw [add_mul ((n:ℝ)+1),one_mul]
    apply (add_le_add b le_rfl).trans
    rw [h.loss_norm hs (h.op s _)]
    linarith

/-- Summing decreasing differences up to the last grid point before 2t
gives the energy estimate without any spectral calculus. -/
theorem smoothing (ht : 0 < t) (u : H) :
    h.BoundedLoss (h.op t u) (‖u‖^2/(2*t)) := by
  intro r hr
  let s := r/2
  have hs : 0 < s := half_pos hr
  let n := ⌊t/s⌋₊
  have hn : n*s ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity : 0 ≤ t/s))
  have kn : t ≤ (n+1:ℝ)*s := ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (t/s))).le
  let v := h.op (t-n*s) u
  have e : h.op (n*s) v = h.op t u := by
    unfold v
    rw [← h.op_add (by positivity) (sub_nonneg.mpr hn),add_sub_cancel]
  have b := h.loss_grid hs.le v n
  rw [e,show s+s = r from add_halves _] at b
  have d : (n+1:ℝ) * h.loss r (h.op t u) ≤ ‖u‖^2 :=
    b.trans ((sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _)
      (h.op_norm _ _) 2))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have l := mul_le_mul_of_nonneg_right kn (h.loss_nonneg r (h.op t u))
  unfold s at l
  nlinarith [mul_le_mul_of_nonneg_right d hr.le]

end SubHeat

theorem part_regularization {U : Set X} (ho : IsOpen U) {t : ℝ} (ht : 0 < t) (u : H) :
    ∃ a : F, form.j a = (part_subHeat ho).op t u ∧ ZeroTrace U a ∧
      form.energy a a ≤ ‖u‖^2/(2*t) :=
  (part_loss_iff ho).mp ((part_subHeat ho).smoothing ht u)

end LiYau.Interval
