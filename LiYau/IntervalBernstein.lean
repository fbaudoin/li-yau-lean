import LiYau.IntervalBarrier

/-! # Maximum principle for a local differential Harnack bound -/

open Set Filter Topology Metric

namespace LiYau.Interval

lemma dist_sq (x y : X) : dist x y ^ 2 = ((x:ℝ) - y)^2 := by
  change dist (x:ℝ) (y:ℝ) ^ 2 = _
  rw [Real.dist_eq,sq_abs]

variable {r R t₀ s : ℝ} {c : X} {F G T A : ℝ → X → ℝ}

structure Evolution (J : Set ℝ) (B : Set X) (F G T A : ℝ → X → ℝ) : Prop where
  cont : ContinuousOn (fun q : ℝ × X => F q.1 q.2) (J ×ˢ B)
  dt : ∀ t ∈ J, ∀ x ∈ B, HasDerivAt (fun l => F l x) (T t x) t
  dx : ∀ t ∈ J, ∀ x ∈ B, Dx (F t) (G t x) x
  dxx : ∀ t ∈ J, ∀ x ∈ B, Dx (G t)
    (T t x - 2*A t x*G t x + (F t x + A t x^2)^2/2) x
  boundary : ∀ t ∈ J, ∀ x ∈ B, (x:ℝ) = 0 ∨ (x:ℝ) = 1 → G t x = 0

lemma Evolution.spatial_test (h : Evolution (Icc t₀ s) (closedBall c R) F G T A)
    (hc : (c:ℝ) ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc t₀ s)
    {x : X} (hx : x ∈ ball c R) (hf : 0 < F t x) (hh : 0 < cap c R x)
    (hm : ∀ y ∈ ball c R, cap c R y ^ 2 * F t y ≤ cap c R x ^ 2 * F t x) :
    capRate (cap c R x) (x-c) (F t x) (G t x) = 0 ∧
    capSecond (cap c R x) (x-c) (F t x) (G t x)
      (T t x - 2*A t x*G t x + (F t x + A t x^2)^2/2) ≤ 0 := by
  have H := ball_subset_closedBall hx
  refine space_max (g := fun y => capRate (cap c R y) (y-c) (F t y) (G t y))
    isOpen_ball hx hm (fun y hy => cap_dx _ _ (h.dx t ht y (ball_subset_closedBall hy)))
    (cap_dxx _ _ (h.dx t ht x H) (h.dxx t ht x H)) ?_ ?_
  · intro e
    rw [capRate,h.boundary t ht x H (.inl e),mul_zero,zero_sub,e,zero_sub,mul_neg,neg_mul,
      neg_neg]
    have := hc.1
    positivity
  · intro e
    rw [capRate,h.boundary t ht x H (.inr e),mul_zero,zero_sub,e]
    exact neg_neg_of_pos (by have := sub_pos.mpr hc.2; positivity)

/-- The cutoff centre lies strictly between the physical endpoints.
Thus a positive maximum cannot occur at a reflecting endpoint. -/
theorem Evolution.maximum (h : Evolution (Icc t₀ s) (closedBall c R) F G T A)
    (hc : (c:ℝ) ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hr : R^2 ≤ 4*r^2)
    (hs : s - t₀ ≤ 4*r^2) {l : ℝ} (hl : l ∈ Icc t₀ s) {y : X} (hy : y ∈ closedBall c R) :
    (l-t₀) * (cap c R y ^ 2 * F l y) ≤ 1440*r^4 := by
  let K := Icc t₀ s ×ˢ closedBall c R
  let P := fun q : ℝ × X => (q.1-t₀) * (cap c R q.2 ^ 2 * F q.1 q.2)
  have cp : ContinuousOn P K := by
    unfold P cap
    have H : Continuous (fun q : ℝ × X => (R^2 - ((q.2:ℝ)-(c:ℝ))^2)^2) := by fun_prop
    exact (continuous_fst.sub continuous_const).continuousOn.mul (H.continuousOn.mul h.cont)
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hm⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall c R)).exists_isMaxOn
      (show K.Nonempty from ⟨(l,y),hl,hy⟩) cp
  apply (hm (show (l,y) ∈ K from ⟨hl,hy⟩)).trans
  by_cases hp : P (t,x) ≤ 0
  · exact hp.trans (by positivity)
  have hp' : 0 < (t-t₀) * (cap c R x ^ 2 * F t x) := lt_of_not_ge hp
  have ht' : 0 < t-t₀ := lt_of_le_of_ne (sub_nonneg.mpr ht.1) (by
    intro he
    rw [← he,zero_mul] at hp'
    exact lt_irrefl _ hp')
  have hf' := pos_of_mul_pos_right hp' ht'.le
  have hf := pos_of_mul_pos_right hf' (sq_nonneg _)
  have hd := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hx) 2
  rw [dist_sq] at hd
  have hh : 0 < cap c R x := lt_of_le_of_ne (sub_nonneg.mpr hd) (by
    intro he
    rw [← he] at hf'
    simp at hf')
  have hx' : x ∈ ball c R := by
    rw [mem_ball]
    unfold cap at hh
    rw [← dist_sq] at hh
    nlinarith
  have hsp (z) (hz : z ∈ ball c R) : cap c R z ^ 2 * F t z ≤ cap c R x ^ 2 * F t x := by
    apply le_of_mul_le_mul_left _ ht'
    have HH := hm (show (t,z) ∈ K from ⟨ht,ball_subset_closedBall hz⟩)
    exact HH
  obtain ⟨hm1,hm2⟩ := h.spatial_test hc ht hx' hf hh hsp
  have hm3 : 0 ≤ F t x + (t-t₀)*T t x := by
    have H := ((hasDerivAt_id' t).sub_const t₀).mul (h.dt t ht x hx)
    rw [one_mul] at H
    apply time_max (sub_pos.mp ht') ht.2 H
    intro z hz
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    have H' := hm (show (z,x) ∈ K from ⟨hz,hx⟩)
    change (z-t₀) * (cap c R x ^ 2 * F z x) ≤ (t-t₀) * (cap c R x ^ 2 * F t x) at H'
    simp only [Pi.mul_apply]
    linarith
  exact barrier_algebra ht' hh hf (by linarith [ht.2])
    (by unfold cap; linarith [sq_nonneg ((x:ℝ)-c)]) (hd.trans hr) hm3 hm1 hm2

end LiYau.Interval
