import LiYau.IntervalSubHeat

/-! # The symmetric L² contraction induced by a dominated subsemigroup -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

lemma intH (u : H) : Integrable u volume := (Lp.memLp u).integrable (by norm_num)

lemma act_congr {f g : X → ℝ} (e : f =ᵐ[volume] g) (A : MatrixKernel) :
    act A f = act A g :=
  funext fun x => integral_congr_ae (e.mono fun y h => congrArg (A x y * ·) h)

namespace SubHeat
noncomputable section

variable {q : ℝ → MatrixKernel} (h : SubHeat q) {t s : ℝ}
include h

lemma act_abs (ht : 0 < t) (u : H) (x : X) :
    |act (q t) u x| ≤ heat t (fun y => |u y|) x := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (row_integrable ht (intH u).abs x)
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((h.good ht).nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (h.le ht x y) (abs_nonneg _)

lemma act_mem (ht : 0 < t) (u : H) : MemLp (act (q t) u) 2 volume :=
  (heat_memLp ht (intH u).abs).mono'
    ((h.good ht).act_integrable (intH u)).aestronglyMeasurable (ae_of_all _ (h.act_abs ht u))

def lift (h : SubHeat q) (ht : 0 < t) (u : H) := (h.act_mem ht u).toLp _

lemma lift_ae (ht : 0 < t) (u : H) : ⇑(h.lift ht u) =ᵐ[volume] act (q t) u :=
  (h.act_mem ht u).coeFn_toLp

def linear (h : SubHeat q) (ht : 0 < t) : H →ₗ[ℝ] H where
  toFun := h.lift ht
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [h.lift_ae ht (u+v),h.lift_ae ht u,h.lift_ae ht v,
      Lp.coeFn_add (h.lift ht u) (h.lift ht v)] with x e a b d
    rw [e,d,Pi.add_apply,a,b,act_congr (Lp.coeFn_add u v)]
    exact (h.good ht).act_add (intH u) (intH v) x
  map_smul' := by
    intro c u
    apply Lp.ext
    change ⇑(h.lift ht (c • u)) =ᵐ[volume] ⇑(c • h.lift ht u)
    filter_upwards [h.lift_ae ht (c • u),h.lift_ae ht u,Lp.coeFn_smul c (h.lift ht u)]
      with x e a b
    rw [e,b,Pi.smul_apply,smul_eq_mul,a,act_congr (Lp.coeFn_smul c u)]
    exact act_scale _ _ _ _

lemma linear_bound (ht : 0 < t) (u : H) : ‖h.linear ht u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq,norm_sq]
  have b := heat_contraction ht (f := fun y => |u y|) (Lp.memLp u).abs
  simp only [sq_abs] at b
  apply le_trans _ b
  apply integral_mono_ae (Lp.memLp (h.linear ht u)).integrable_sq (heat_memLp ht (intH u).abs).integrable_sq
  filter_upwards [h.lift_ae ht u] with x e
  change h.lift ht u x ^ 2 ≤ _
  rw [e]
  exact sq_le_sq.mpr ((h.act_abs ht u x).trans (le_abs_self _))

def op (h : SubHeat q) (t : ℝ) : H →L[ℝ] H :=
  if ht : 0 < t then (h.linear ht).mkContinuous 1 (h.linear_bound ht)
  else ContinuousLinearMap.id ℝ H

@[simp] lemma op_zero (u : H) : h.op 0 u = u := by simp [op]

lemma op_ae (ht : 0 < t) (u : H) : ⇑(h.op t u) =ᵐ[volume] act (q t) u := by
  rw [op,dite_eq_left ht]
  exact h.lift_ae ht u

lemma op_norm (t : ℝ) (u : H) : ‖h.op t u‖ ≤ ‖u‖ := by
  unfold op
  split
  · rename_i ht
    exact (h.linear_bound ht u).trans_eq (one_mul _)
  exact le_rfl

lemma op_add (hs : 0 ≤ s) (ht : 0 ≤ t) (u : H) :
    h.op (s+t) u = h.op s (h.op t u) := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have e : q (s+t) = conv (q s) (q t) := funext fun x => funext (h.compose hs ht x)
  apply Lp.ext
  filter_upwards [h.op_ae (add_pos hs ht) u,h.op_ae hs (h.op t u)] with x a b
  rw [a,b,e,act_congr (h.op_ae ht u),(h.good hs).act_comp (h.good ht) (intH u)]

lemma op_symm (ht : 0 ≤ t) (u v : H) : inner ℝ (h.op t u) v = inner ℝ u (h.op t v) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have i : Integrable (Function.uncurry fun x y => q t x y * (v x * u y)) (volume.prod volume) :=
    ((intH v).mul_prod (intH u)).bdd_mul (h.good ht).meas.aestronglyMeasurable
      (ae_of_all _ fun p => (h.good ht).norm_le p.1 p.2)
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) ((integral_integral_swap i).trans (integral_congr_ae ?_))
  · filter_upwards [h.op_ae ht u] with x e
    rw [Real.inner_apply,e,act,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp; ring)
  filter_upwards [h.op_ae ht v] with y e
  rw [Real.inner_apply,e,act,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; rw [h.symm t y x]; ring)

end
end SubHeat
end LiYau.Interval
