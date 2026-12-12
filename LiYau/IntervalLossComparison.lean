import LiYau.IntervalLoss

/-! # Comparing signed quadratic differences with the reflecting semigroup -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

theorem neumann_subHeat : SubHeat kernel :=
  ⟨kernel_good,kernel_symm,fun _ _ _ => le_rfl,fun hs ht x y => (kernel_semigroup hs ht x y).symm⟩

lemma neumann_op {t : ℝ} (ht : 0 < t) (u : H) : neumann_subHeat.op t u = P t u :=
  Lp.ext ((neumann_subHeat.op_ae ht u).trans (P_ae ht u).symm)

lemma H_pair (u v : H) : inner ℝ u v = ∫ x, u x * v x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

lemma int_pair (u v : H) : Integrable (fun x => u x * v x) volume :=
  (Lp.memLp u).integrable_mul (Lp.memLp v)

namespace SubHeat
variable {q : ℝ → MatrixKernel} (h : SubHeat q) {t : ℝ}

lemma op_modulus (ht : 0 < t) (u : H) :
    ∀ᵐ x ∂volume, |h.op t u x| ≤ h.op t |u| x := by
  filter_upwards [h.op_ae ht u,h.op_ae ht |u|] with x e d
  rw [e,d,act_congr (Lp.coeFn_abs u),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((h.good ht).applied (intH u).abs x)
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((h.good ht).nonneg _ _)]

lemma loss_abs (ht : 0 < t) (u : H) : h.loss t |u| ≤ h.loss t u := by
  have k : ‖|u|‖^2 = ‖u‖^2 := by
    rw [norm_sq,norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_abs u] with x ex
    rw [ex,sq_abs]
  rw [loss,loss,k,H_pair,H_pair]
  apply sub_le_sub_left
  apply integral_mono_ae (int_pair _ _) (int_pair _ _)
  filter_upwards [h.op_modulus ht u,Lp.coeFn_abs u] with x l e
  rw [e]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right l (abs_nonneg _)

lemma op_error (ht : 0 < t) (u : H) :
    ∀ᵐ x ∂volume, |P t u x - h.op t u x| ≤ P t |u| x - h.op t |u| x := by
  filter_upwards [P_ae ht u,h.op_ae ht u,P_ae ht |u|,h.op_ae ht |u|] with x a b c d
  rw [a,b,c,d]
  change |act (kernel t) u x - _| ≤ act (kernel t) ⇑(|u| : H) x - _
  rw [act_congr (Lp.coeFn_abs u),act_congr (Lp.coeFn_abs u)]
  unfold act
  rw [← integral_sub (row_integrable ht (intH u) x) ((h.good ht).applied (intH u) x),
    ← integral_sub (row_integrable ht (intH u).abs x) ((h.good ht).applied (intH u).abs x),
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((row_integrable ht (intH u).abs x).sub
    ((h.good ht).applied (intH u).abs x))
  exact ae_of_all _ fun y => by
    simp only [Pi.sub_apply,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (h.le ht x y)),le_refl]

lemma loss_error (ht : 0 < t) (u : H) :
    |h.loss t u - neumann_subHeat.loss t u| ≤
      h.loss t |u| - neumann_subHeat.loss t |u| := by
  unfold loss
  rw [neumann_op ht,neumann_op ht,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,
    ← inner_sub_left,← inner_sub_left,H_pair,H_pair,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (int_pair _ _)
  filter_upwards [h.op_error ht u,Lp.coeFn_abs u,Lp.coeFn_sub (P t u) (h.op t u),
    Lp.coeFn_sub (P t |u|) (h.op t |u|)] with x b e d l
  rw [Real.norm_eq_abs,d,l,e,Pi.sub_apply,Pi.sub_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

lemma neumann_loss_le (ht : 0 < t) (u : H) :
    ‖u‖^2 - inner ℝ (P t u) u ≤ 2 * h.loss t u := by
  have b := (neg_le_abs _).trans (h.loss_error ht u)
  have d := h.loss_abs ht u
  have n := neumann_subHeat.loss_nonneg t |u|
  rw [← neumann_op ht]
  change neumann_subHeat.loss t u ≤ _
  linarith

lemma BoundedLoss.form {h : SubHeat q} {u : H} {C : ℝ} (b : h.BoundedLoss u C) :
    ∃ a : F, Interval.form.j a = u ∧ Interval.form.energy a a ≤ 2*C := by
  apply form_of_heat_loss u (dyadic_limit zero_lt_one)
  intro n
  exact (h.neumann_loss_le (by positivity) u).trans
    ((mul_le_mul_of_nonneg_left (b _ (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

lemma BoundedLoss.regularized {h : SubHeat q} {u : H} {C : ℝ} (b : h.BoundedLoss u C)
    (ht : 0 < t) :
    ∃ a : F, Interval.form.j a = h.op t u ∧ Interval.form.energy a a ≤ 2*C := by
  apply form_of_heat_loss _ (dyadic_limit ht)
  intro n
  apply (h.neumann_loss_le (by positivity) _).trans
  apply (mul_le_mul_of_nonneg_left ((h.loss_regularized ht n u).trans
    (b _ (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end SubHeat
end LiYau.Interval
