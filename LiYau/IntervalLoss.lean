import LiYau.IntervalSubOperator

/-! # Quadratic differences of a symmetric contraction semigroup -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

lemma dyadic_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => t / 2^n) atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),Eventually.of_forall fun n =>
      show 0 < t / 2^n by positivity⟩

namespace SubHeat
variable {q : ℝ → MatrixKernel} (h : SubHeat q) {t : ℝ}

noncomputable def loss (h : SubHeat q) (t : ℝ) (u : H) :=
  ‖u‖^2 - inner ℝ (h.op t u) u

lemma loss_continuous (t : ℝ) : Continuous (h.loss t) :=
  (continuous_norm.pow 2).sub ((h.op t).continuous.inner continuous_id)

lemma loss_nonneg (t : ℝ) (u : H) : 0 ≤ h.loss t u := by
  apply sub_nonneg.mpr
  rw [sq]
  exact (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) (h.op t u) u).trans
    (mul_le_mul_of_nonneg_right (h.op_norm t u) (norm_nonneg _)))

lemma op_diff (t : ℝ) (u : H) : ‖h.op t u - u‖^2 ≤ 2 * h.loss t u := by
  unfold loss
  rw [norm_sub_sq_real]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h.op_norm t u) 2]

lemma op_positive (ht : 0 ≤ t) (u : H) : 0 ≤ inner ℝ (h.op t u) u := by
  rw [← add_halves t,h.op_add (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)),h.op_symm (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)),
    real_inner_self_eq_norm_sq]
  positivity

lemma loss_double (ht : 0 ≤ t) (u : H) : h.loss (t+t) u ≤ 2 * h.loss t u := by
  unfold loss
  rw [h.op_add ht ht,h.op_symm ht,real_inner_self_eq_norm_sq]
  have e := sq_nonneg ‖h.op t u - u‖
  rw [norm_sub_sq_real] at e
  linarith

lemma loss_dyadic (ht : 0 < t) (u : H) (n : ℕ) :
    h.loss t u / t ≤ h.loss (t/2^n) u / (t/2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    have e : t/2^n = t/2^(n+1) + t/2^(n+1) := by rw [pow_succ]; ring
    let a := t/2^(n+1)
    have ha : 0 < a := by unfold a; positivity
    rw [e]
    change h.loss (a+a) u / (a+a) ≤ h.loss a u / a
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_right (h.loss_double ha.le u) ha.le]

lemma loss_step (ht : 0 ≤ t) (u : H) :
    h.loss t (h.op t u) ≤ h.loss t u := by
  have b := h.op_positive ht (u - h.op t u)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    h.op_symm ht (h.op t u) u,real_inner_self_eq_norm_sq] at b
  have c := sq_nonneg ‖h.op t u - u‖
  rw [norm_sub_sq_real] at c
  unfold loss
  linarith

lemma loss_regularized (ht : 0 < t) (n : ℕ) (u : H) :
    h.loss (t/2^n) (h.op t u) ≤ h.loss (t/2^n) u := by
  induction n generalizing t u with
  | zero => simpa using h.loss_step ht.le u
  | succ n ih =>
    have e : t/2^(n+1) = t/2/2^n := by rw [pow_succ]; ring
    have p := half_pos ht
    have a : h.op t u = h.op (t/2) (h.op (t/2) u) := by rw [← h.op_add p.le p.le,add_halves]
    rw [e,a]
    exact (ih p _).trans (ih p u)

def BoundedLoss (h : SubHeat q) (u : H) (C : ℝ) : Prop :=
  ∀ t > 0, h.loss t u ≤ t*C

lemma bounded_of_limit (u : H) {C : ℝ}
    (l : Tendsto (fun t => h.loss t u / t) (𝓝[>] 0) (𝓝 C)) : h.BoundedLoss u C := by
  intro t ht
  rw [mul_comm,← div_le_iff₀ ht]
  exact ge_of_tendsto' (l.comp (dyadic_limit ht)) (h.loss_dyadic ht u)

lemma BoundedLoss.strong {h : SubHeat q} {u : H} {C : ℝ} (b : h.BoundedLoss u C) :
    Tendsto (fun t => h.op t u) (𝓝[>] 0) (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun t : ℝ => √(2 * (t*C))) (𝓝[>] 0) (𝓝 0) :=
    by simpa using ((show Continuous (fun t : ℝ => √(2 * (t*C))) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ l
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← sqrt_sq (norm_nonneg _)]
  exact sqrt_le_sqrt ((h.op_diff t u).trans (mul_le_mul_of_nonneg_left (b t ht) (by norm_num)))

end SubHeat
end LiYau.Interval
