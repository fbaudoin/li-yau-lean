import LiYau.IntervalStability

/-! # Spatial differentiation of uniform limits on relative interval balls -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

noncomputable def spatialDeriv (f : X → ℝ) (x : X) :=
  derivWithin (extI f) (Icc (0:ℝ) 1) x

variable {V : Set X} {x z : X} {r a : ℝ} {f g : X → ℝ}

lemma Dx.value (h : Dx f a x) : spatialDeriv f x = a :=
  HasDerivWithinAt.derivWithin h (uniqueDiffOn_Icc zero_lt_one _ x.property)

lemma Dx.congr (h : Dx f a x) (ho : IsOpen V) (hx : x ∈ V) (he : EqOn g f V) : Dx g a x := by
  apply HasDerivWithinAt.congr_of_eventuallyEq h
  · have H := (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt (x := (x:ℝ))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (H.preimage_mem_nhds (ho.mem_nhds
      (by rw [projIcc_of_mem _ x.property]; exact hx)))] with y hy
    exact he hy
  · rw [extI_val,extI_val,he hx]

lemma spatial_mvt {C : ℝ} (hd : ∀ y ∈ ball z r, Dx f (g y) y)
    (hb : ∀ y ∈ ball z r, ‖g y‖ ≤ C) (hx : x ∈ ball z r) {y : X} (hy : y ∈ ball z r) :
    ‖f y - f x‖ ≤ C * dist y x := by
  let S := Icc (0:ℝ) 1 ∩ ball (z:ℝ) r
  have H (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt (extI f) (extI g t) S t := by
    let u : X := ⟨t,ht.1⟩
    change HasDerivWithinAt (extI f) (extI g u) S u
    rw [extI_val]
    exact HasDerivWithinAt.mono (hd u ht.2) inter_subset_left
  have hB (t : ℝ) (ht : t ∈ S) : ‖extI g t‖ ≤ C := by
    let u : X := ⟨t,ht.1⟩
    change ‖extI g u‖ ≤ C
    rw [extI_val]
    exact hb u ht.2
  have h := ((convex_Icc _ _).inter (convex_ball (z:ℝ) r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    H hB (show (x:ℝ) ∈ S from ⟨x.property,hx⟩) (show (y:ℝ) ∈ S from ⟨y.property,hy⟩)
  rw [extI_val,extI_val,← dist_eq_norm] at h
  exact h

lemma dx_local_form (ho : IsOpen V) (hd : ∀ x ∈ V, Dx f (g x) x)
    (hc : ContinuousOn g V) : localForm V f := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hx) ((hc.continuousAt (ho.mem_nhds hx)).norm.eventually
      (gt_mem_nhds (show ‖g x‖ < ‖g x‖+1 by linarith))))
  have H : LipschitzOnWith (‖g x‖+1).toNNReal f (ball x r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_eq_norm]
    exact spatial_mvt (fun w hw => hd w (hs hw).1)
      (fun w hw => (hs hw).2.le.trans (Real.le_coe_toNNReal _)) hz hy
  exact (local_lipschitz isOpen_ball H).1 (mem_ball_self hr)

theorem dx_limit {F G : ℕ → X → ℝ} (ho : IsOpen V)
    (hf : ∀ x ∈ V, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hg : TendstoUniformlyOn G g atTop V) (hc : ContinuousOn g V)
    (hd : ∀ᶠ n in atTop, ∀ x ∈ V, Dx (F n) (G n x) x) (hx : x ∈ V) :
    Dx f (g x) x := by
  apply HasDerivWithinAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx)
    ((hc.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (x:ℝ) hr)] with t ht ht'
  let y : X := ⟨t,ht⟩
  have hy : y ∈ ball x r := ht'
  change ‖extI f y - extI f x - ((y:ℝ)-x) • g x‖ ≤ ε * ‖(y:ℝ)-x‖
  rw [extI_val,extI_val,smul_eq_mul,← dist_eq_norm]
  apply le_of_tendsto (((hf y (hs hy).1).sub (hf x hx)).sub_const (((y:ℝ)-x)*g x)).norm
  filter_upwards [hd,Metric.tendstoUniformlyOn_iff.mp hg _ (half_pos hε)] with n hn hn'
  have H (w : X) (hw : w ∈ ball x r) :
      Dx (fun z => F n z - g x * ((z:ℝ)-x)) (G n w - g x) w := by
    simpa only [mul_one] using (hn w (hs hw).1).sub ((Dx.coord x w).const_mul (g x))
  have hb (w : X) (hw : w ∈ ball x r) : ‖G n w - g x‖ ≤ ε := by
    rw [← dist_eq_norm]
    linarith [dist_triangle (G n w) (g w) (g x),dist_comm (g w) (G n w),
      hn' w (hs hw).1,show dist (g w) (g x) < ε/2 from (hs hw).2]
  have h := spatial_mvt (g := fun w => G n w - g x) H hb (mem_ball_self hr) hy
  rw [sub_self,mul_zero,sub_zero,sub_right_comm,mul_comm (g x)] at h
  exact h

end LiYau.Interval
