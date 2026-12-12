import LiYau.IntervalLine

/-! # Scale-independent parabolic Harnack inequality on the reflecting interval -/

open Set Filter Topology Metric

namespace LiYau.Interval

lemma line_cost {r Δ d a b L : ℝ} (hr : 0 < r) (ht : r^2 ≤ Δ) (ht' : Δ ≤ 3*r^2)
    (hd : d^2 ≤ 4*r^2) (h : a^2 - 2*b ≤ 1440/r^2)
    (he : b + a*(d/Δ) = L/Δ) : -2162 ≤ L := by
  have H := (sq_pos_of_pos hr).trans_le ht
  have h1 : 1440/r^2 * Δ ≤ 4320 := by
    calc
      _ ≤ 1440/r^2 * (3*r^2) := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = 4320 := by field_simp; norm_num
  have h2 : (d/Δ)^2 * Δ ≤ 4 := by
    rw [div_pow,sq,div_mul_eq_mul_div]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left ht
      (by norm_num : (0:ℝ) ≤ 4))) H.le]
  have h3 := (div_eq_iff H.ne').mp he.symm
  have h4 := mul_le_mul_of_nonneg_right h H.le
  have h5 := mul_nonneg (sq_nonneg (a + d/Δ)) H.le
  linarith only [h1,h2,h3,h4,h5]

variable {I : Set ℝ} {V : Set X} {u v w p q : ℝ → X → ℝ}
  {s r a b : ℝ} {z x y : X}

theorem HeatJet.harnack (h : HeatJet I V u v w p q) (hi : IsOpen I) (ho : IsOpen V)
    (hr : 0 < r) (ht : Icc (s-4*r^2) s ⊆ I) (hv : closedBall z (2*r) ⊆ V)
    (hu : ∀ t ∈ Icc (s-4*r^2) s, ∀ x ∈ closedBall z (2*r), 0 < u t x)
    (ha : a ∈ Icc (s-3*r^2) (s-2*r^2)) (hx : x ∈ closedBall z r)
    (hb : b ∈ Icc (s-r^2) s) (hy : y ∈ closedBall z r) :
    u a x ≤ Real.exp 2162 * u b y := by
  have hΔ : r^2 ≤ b-a := by linarith [ha.2,hb.1]
  have hab := sub_pos.mp ((sq_pos_of_pos hr).trans_le hΔ)
  obtain ⟨γ,hc,ex,ey,hγ,hγ'⟩ := interval_line hab hx hy
  have hI : Icc a b ⊆ Icc (s-4*r^2) s :=
    Icc_subset_Icc (by linarith [ha.1,sq_nonneg r]) hb.2
  have hB (t) (ht' : t ∈ Icc a b) : γ t ∈ closedBall z (2*r) :=
    closedBall_subset_closedBall (by linarith : r ≤ 2*r) (hγ t ht')
  have hp (t) (ht' : t ∈ Icc a b) := hu t (hI ht') _ (hB t ht')
  let m := ((y:ℝ)-x)/(b-a)
  let f := fun t => Real.log (u t (γ t))
  let g := fun t => (v t (γ t) + p t (γ t)*m) / u t (γ t)
  have hf : ContinuousOn f (Icc a b) :=
    (h.base.cont.comp (f := fun t => (t,γ t)) (by fun_prop)
      (fun t ht' => ⟨ht (hI ht'),hv (hB t ht')⟩)).log (fun t ht' => (hp t ht').ne')
  have hg (t) (ht' : t ∈ Ioo a b) : HasDerivAt f (g t) t := by
    have H := Ioo_subset_Icc_self ht'
    exact (h.line_deriv hi ho (ht (hI H)) (hv (hB t H)) hc.continuousAt
      (hγ' t ht')).log (hp t H).ne'
  obtain ⟨t,th,e⟩ := exists_hasDerivAt_eq_slope f g hab hf hg
  have hd : ((y:ℝ)-x)^2 ≤ 4*r^2 := by
    rw [← dist_sq]
    have H : dist y x ≤ 2*r := by
      linarith [dist_triangle y z x,dist_comm z x,mem_closedBall.mp hx,mem_closedBall.mp hy]
    nlinarith [pow_le_pow_left₀ dist_nonneg H 2]
  have hly := h.local_li_yau hr ht hv hu (t := t) ⟨ha.1.trans th.1.le,th.2.le.trans hb.2⟩
    (hγ t (Ioo_subset_Icc_self th))
  have H : -2162 ≤ f b - f a := line_cost hr hΔ (by linarith [ha.1,hb.2]) hd hly (by
    rw [← e]
    unfold g m
    ring)
  have ha' := hp a (left_mem_Icc.mpr hab.le)
  have hb' := hp b (right_mem_Icc.mpr hab.le)
  unfold f at H
  rw [ex,ey] at H
  rw [ex] at ha'
  rw [ey] at hb'
  have He := Real.exp_le_exp.mpr
    (show Real.log (u a x) ≤ 2162 + Real.log (u b y) by linarith)
  rwa [Real.exp_add,Real.exp_log ha',Real.exp_log hb'] at He

theorem positive_harnack (hr : 0 < r)
    (h : LocalSol (Icc (s-4*r^2) s ×ˢ closedBall z (2*r)) u v)
    (hu : ∀ t ∈ Icc (s-4*r^2) s, ∀ x ∈ closedBall z (2*r), 0 < u t x)
    (ha : a ∈ Icc (s-3*r^2) (s-2*r^2)) (hx : x ∈ closedBall z r)
    (hb : b ∈ Icc (s-r^2) s) (hy : y ∈ closedBall z r) :
    u a x ≤ Real.exp 2162 * u b y := by
  obtain ⟨I,U,hi,ho,hk,hreg⟩ := h
  have ht : Icc (s-4*r^2) s ⊆ I := fun t h =>
    (hk (show (t,z) ∈ _ from ⟨h,mem_closedBall_self (by positivity)⟩)).1
  have hs : closedBall z (2*r) ⊆ U := fun x h =>
    (hk (show (s,x) ∈ _ from ⟨⟨by linarith [sq_nonneg r],le_rfl⟩,h⟩)).2
  obtain ⟨V,hv,hv',hs'⟩ := enlarge (isCompact_closedBall _ _) ho hs
  obtain ⟨w,p,q,hj⟩ := hreg.classical hi ho hv hs'
  exact hj.harnack hi hv hr ht hv' hu ha hx hb hy

/-- The comparison holds for all radii, also when the outer ball is the
whole interval. Adding a positive constant removes any nonvanishing condition. -/
theorem regular_phi (R : ℝ) : localClass.PHI R (Real.exp 2162) := by
  intro s z r hr _ u v h hp q hq q' hq'
  have H (ε : ℝ) (he : 0 < ε) :
      u q.1 q.2 + ε ≤ Real.exp 2162 * (u q'.1 q'.2 + ε) := by
    have hh := localClass.sol_affine h 1 ε
    simp only [one_mul] at hh
    exact positive_harnack hr hh
      (fun t ht x hx => add_pos_of_nonneg_of_pos (hp (t,x) ⟨ht,hx⟩) he)
      hq.1 (ball_subset_closedBall hq.2) hq'.1 (ball_subset_closedBall hq'.2)
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have e := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add h0) (tendsto_const_nhds.mul (tendsto_const_nhds.add h0))
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, u q.1 q.2 + ε ≤ Real.exp 2162 * (u q'.1 q'.2 + ε) from
      Eventually.mono self_mem_nhdsWithin H)
  simpa only [add_zero] using e

end LiYau.Interval
