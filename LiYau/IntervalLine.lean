import LiYau.IntervalLocalLY

/-! # Differentiation along space-time lines -/

open Set Filter Topology Metric

namespace LiYau.Interval

variable {I : Set ℝ} {V : Set X} {u v w p q : ℝ → X → ℝ} {t : ℝ}

/-- The mean value point can occur on either side of the base time. -/
lemma time_slope {s : ℝ} {f g : ℝ → ℝ} (hne : s ≠ t)
    (hd : ∀ l ∈ uIcc t s, HasDerivAt f (g l) l) :
    ∃ l ∈ uIcc t s, g l = (f s - f t)/(s-t) := by
  have hc : ContinuousOn f (uIcc t s) := fun l hl => (hd l hl).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with h|h
  · rw [uIcc_comm,uIcc_of_le h.le] at *
    obtain ⟨l,hl,e⟩ := exists_hasDerivAt_eq_slope f g h hc
      (fun l hl => hd l (Ioo_subset_Icc_self hl))
    exact ⟨l,Ioo_subset_Icc_self hl,e.trans (by rw [← neg_div_neg_eq,neg_sub,neg_sub])⟩
  rw [uIcc_of_le h.le] at *
  obtain ⟨l,hl,e⟩ := exists_hasDerivAt_eq_slope f g h hc
    (fun l hl => hd l (Ioo_subset_Icc_self hl))
  exact ⟨l,Ioo_subset_Icc_self hl,e⟩

lemma HeatJet.line_deriv (h : HeatJet I V u v w p q) (hi : IsOpen I) (hv : IsOpen V)
    {γ : ℝ → X} {m : ℝ} (ht : t ∈ I) (hx : γ t ∈ V)
    (hc : ContinuousAt γ t) (hd : HasDerivAt (fun s => (γ s:ℝ)) m t) :
    HasDerivAt (fun s => u s (γ s)) (v t (γ t) + p t (γ t)*m) t := by
  have hsp : HasDerivAt (fun s => u t (γ s)) (p t (γ t)*m) t := by
    have H := HasDerivWithinAt.comp_hasDerivAt (h := fun s => (γ s:ℝ)) (h₂ := extI (u t))
      (t := Icc (0:ℝ) 1) t (h.base.dx t ht (γ t) hx) hd
      (Eventually.of_forall fun s => (γ s).property)
    simpa only [Function.comp_def,extI_val] using H
  have htend : Tendsto (fun s => (u s (γ s) - u t (γ s))/(s-t))
      (𝓝[≠] t) (𝓝 (v t (γ t))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have H := (hi.prod hv).mem_nhds (show (t,γ t) ∈ I ×ˢ V from ⟨ht,hx⟩)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
      (inter_mem H ((h.next.cont.continuousAt H).preimage_mem_nhds (ball_mem_nhds _ hε)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hr),
      mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (ball_mem_nhds _ hr))] with s hst h1 h2
    have H' (l) (hl : l ∈ uIcc t s) : (l,γ s) ∈ ball (t,γ t) r := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt ((convex_ball t r).ordConnected.uIcc_subset (mem_ball_self hr) h1 hl) h2
    obtain ⟨l,hl,e⟩ := time_slope (f := fun l => u l (γ s)) (g := fun l => v l (γ s))
      (show s ≠ t from hst) (fun l hl =>
        h.base.dt l (hs (H' l hl)).1.1 _ (hs (H' l hl)).1.2)
    rw [← e]
    exact (hs (H' l hl)).2
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (htend.add hsp.tendsto_slope).congr'
  filter_upwards with s
  rw [slope_def_field,slope_def_field,← add_div]
  ring

lemma interval_line {a b : ℝ} (hab : a < b) {z x y : X} {r : ℝ}
    (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    ∃ γ : ℝ → X, Continuous γ ∧ γ a = x ∧ γ b = y ∧
      (∀ t ∈ Icc a b, γ t ∈ closedBall z r) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (fun s => (γ s:ℝ)) (((y:ℝ)-x)/(b-a)) t := by
  let m := ((y:ℝ)-x)/(b-a)
  let l := fun s => (x:ℝ) + (s-a)*m
  have ha : l a = x := by simp [l]
  have hb : l b = y := by unfold l m; field_simp; ring
  have hl (t) (ht : t ∈ Icc a b) : l t ∈ uIcc (x:ℝ) (y:ℝ) := by
    rcases le_total 0 m with hm|hm
    · have h : Monotone l := fun s t h =>
        add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub h (le_refl a)) hm) _
      rw [← ha,← hb]
      exact Icc_subset_uIcc ⟨h ht.1,h ht.2⟩
    · have h : Antitone l := fun s t h =>
        add_le_add_right (mul_le_mul_of_nonpos_right (sub_le_sub h (le_refl a)) hm) _
      rw [← ha,← hb,uIcc_comm]
      exact Icc_subset_uIcc ⟨h ht.2,h ht.1⟩
  let γ := fun t => projIcc 0 1 zero_le_one (l t)
  have he (t) (ht : t ∈ Icc a b) : (γ t:ℝ) = l t := by
    have H := ordConnected_Icc.uIcc_subset x.property y.property (hl t ht)
    unfold γ
    rw [projIcc_of_mem _ H]
  refine ⟨γ,continuous_projIcc.comp (by unfold l; fun_prop),
    Subtype.ext ((he a (left_mem_Icc.mpr hab.le)).trans ha),
    Subtype.ext ((he b (right_mem_Icc.mpr hab.le)).trans hb),?_,?_⟩
  · intro t ht
    change (γ t:ℝ) ∈ closedBall (z:ℝ) r
    rw [he t ht]
    exact (convex_closedBall (z:ℝ) r).ordConnected.uIcc_subset hx hy (hl t ht)
  · intro t ht
    have H : HasDerivAt l m t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).sub_const a).mul_const m).const_add (x:ℝ)
    exact H.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem ht).mono
      fun t ht => he t (Ioo_subset_Icc_self ht))

end LiYau.Interval
