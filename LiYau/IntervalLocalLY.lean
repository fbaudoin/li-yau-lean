import LiYau.IntervalBernstein

/-! # Local Li–Yau estimate on the Neumann interval -/

open Set Filter Topology Metric

namespace LiYau.Interval

variable {I J : Set ℝ} {V B : Set X} {u v w p q : ℝ → X → ℝ}
  {s r : ℝ} {z : X}

theorem HeatJet.evolution (h : HeatJet I V u v w p q)
    (hj : J ⊆ I) (hb : B ⊆ V) (hu : ∀ t ∈ J, ∀ x ∈ B, 0 < u t x) :
    Evolution J B
      (fun t x => quantity (p t x / u t x) (v t x / u t x))
      (fun t x => spaceRate (p t x / u t x) (v t x / u t x) (q t x / u t x))
      (fun t x => timeRate (p t x / u t x) (v t x / u t x) (q t x / u t x) (w t x / u t x))
      (fun t x => p t x / u t x) := by
  refine ⟨?_,fun t ht x hx => h.quantity_dt (hj ht) (hb hx) (hu t ht x hx).ne',
    fun t ht x hx => h.quantity_dx (hj ht) (hb hx) (hu t ht x hx).ne',
    fun t ht x hx => h.quantity_dxx (hj ht) (hb hx) (hu t ht x hx).ne',?_⟩
  · have hs := prod_mono hj hb
    have H := h.base.cont.mono hs
    have hn : ∀ y ∈ J ×ˢ B, u y.1 y.2 ≠ 0 := fun y hy => (hu y.1 hy.1 y.2 hy.2).ne'
    exact (((h.cp.mono hs).div H hn).pow 2).sub
      (continuousOn_const.mul ((h.next.cont.mono hs).div H hn))
  intro t ht x hx e
  rcases e with e|e
  · obtain rfl : x = 0 := Subtype.ext e
    simp [spaceRate,h.base.left t (hj ht) (hb hx),h.next.left t (hj ht) (hb hx)]
  · obtain rfl : x = 1 := Subtype.ext e
    simp [spaceRate,h.base.right t (hj ht) (hb hx),h.next.right t (hj ht) (hb hx)]

lemma interior_centre (z : X) (hr : 0 < r) :
    ∃ c : X, (c:ℝ) ∈ Ioo (0:ℝ) 1 ∧ closedBall c (7*r/4) ⊆ closedBall z (2*r) ∧
      ∀ x ∈ closedBall z r, x ∈ closedBall c (7*r/4) ∧ r^2 ≤ cap c (7*r/4) x := by
  have h : (z:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact z.property
  obtain ⟨a,ha,hd⟩ := Metric.mem_closure_iff.mp h (r/4) (by positivity)
  let c : X := ⟨a,Ioo_subset_Icc_self ha⟩
  have hd' : dist z c < r/4 := hd
  refine ⟨c,ha,?_,?_⟩
  · intro x hx
    rw [mem_closedBall]
    linarith [dist_triangle x c z,dist_comm c z,mem_closedBall.mp hx]
  intro x hx
  have H : dist x c ≤ 5*r/4 := by linarith [dist_triangle x z c,mem_closedBall.mp hx]
  refine ⟨mem_closedBall.mpr (by linarith),?_⟩
  unfold cap
  rw [← dist_sq]
  nlinarith [pow_le_pow_left₀ dist_nonneg H 2]

/-- Every space-time point in the inner cylinder, including physical
endpoints, satisfies the differential Harnack bound with parameter two. -/
theorem HeatJet.local_li_yau (h : HeatJet I V u v w p q)
    (hr : 0 < r) (ht : Icc (s-4*r^2) s ⊆ I) (hv : closedBall z (2*r) ⊆ V)
    (hu : ∀ t ∈ Icc (s-4*r^2) s, ∀ x ∈ closedBall z (2*r), 0 < u t x)
    {t : ℝ} (ht' : t ∈ Icc (s-3*r^2) s) {x : X} (hx : x ∈ closedBall z r) :
    (p t x / u t x)^2 - 2 * (v t x / u t x) ≤ 1440 / r^2 := by
  obtain ⟨c,hc,hs,H⟩ := interior_centre z hr
  obtain ⟨he,hcap⟩ := H x hx
  have hτ : r^2 ≤ t - (s-4*r^2) := by linarith [ht'.1]
  have ht'' : t ∈ Icc (s-4*r^2) s := ⟨by linarith [sq_nonneg r],ht'.2⟩
  have hE := h.evolution ht (hs.trans hv) fun l hl y hy => hu l hl y (hs hy)
  have hm := hE.maximum hc (by positivity) (r := r) (by nlinarith [sq_nonneg r])
    (by linarith) ht'' he
  let D := quantity (p t x / u t x) (v t x / u t x)
  change D ≤ _
  by_cases hn : D ≤ 0
  · exact hn.trans (by positivity)
  have H1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg r) hcap 2) (le_of_not_ge hn)
  have H2 := mul_le_mul hτ H1 (by exact mul_nonneg (sq_nonneg _) (le_of_not_ge hn))
    ((sq_nonneg r).trans hτ)
  have H3 : r^2 * ((r^2)^2 * D) ≤ 1440*r^4 := H2.trans hm
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < r^4 by positivity)
  linarith

end LiYau.Interval
