import LiYau.IntervalClassical

/-! # The local Neumann Li–Yau estimate at every interior time -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

private lemma extend_bound {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} [μ.IsOpenPosMeasure] {U : Set Y} {f : Y → ℝ} {C : ℝ}
    (ho : IsOpen U) (hc : ContinuousOn f U) (he : ∀ᵐ y ∂μ.restrict U, f y ≤ C) :
    ∀ y ∈ U, f y ≤ C := by
  have H : (fun y => min (f y) C) =ᵐ[μ.restrict U] f := he.mono fun _ hy => min_eq_left hy
  exact fun y hy => min_eq_left_iff.mp (Measure.eqOn_of_ae_eq H (hc.inf continuousOn_const)
    hc (by rw [ho.interior_eq]; exact subset_closure) hy)

private lemma extend_rectangle {J : Set ℝ} {V : Set X} {f : ℝ × X → ℝ} {C : ℝ}
    (hj : IsOpen J) (hv : IsOpen V) (hc : ContinuousOn f (J ×ˢ V))
    (he : ∀ᵐ t ∂(volume : Measure ℝ).restrict J, ∀ᵐ x ∂volume.restrict V, f (t,x) ≤ C) :
    ∀ q ∈ J ×ˢ V, f q ≤ C := by
  have H : ∀ᵐ t ∂(volume : Measure ℝ).restrict J, ∀ x ∈ V, f (t,x) ≤ C := by
    filter_upwards [he,ae_restrict_mem hj.measurableSet] with t e ht
    exact extend_bound hv (hc.comp (f := fun x => (t,x)) (by fun_prop)
      (fun x hx => ⟨ht,hx⟩)) e
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  exact extend_bound hj (hc.comp (f := fun t => (t,x)) (by fun_prop)
    (fun t ht => ⟨ht,hx⟩)) (H.mono fun _ h => h x hx) t ht

/-- All points of the inner open cylinder satisfy the estimate for the
classical derivative. For the form density it holds spatially almost
everywhere at each time. The same positive version works in both statements. -/
theorem local_weak_every_time {s R : ℝ} {o : X} {u : ℝ → X → ℝ}
    (hR : 0 < R) (hu : form.Cylinder s o R u) :
    ∃ v w : ℝ → X → ℝ,
      form.Weak (Ioo (s-R^2) s) (ball o R) v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (ocyl s o R),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s o R) ∧
      (∀ q ∈ ocyl s o R, 0 < v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (ocyl s o R) ∧
      (∀ q ∈ ocyl s o R, HasDerivAt (fun t => v t q.2) (w q.1 q.2) q.1) ∧
      ClassicalOn (ocyl s o R) v w ∧
      (∀ q ∈ ocyl s o (R/4),
        (spatialFlux v q / v q.1 q.2)^2 - 2 * (w q.1 q.2 / v q.1 q.2) ≤ 5760/R^2) ∧
      ∀ t ∈ Ioo (s-R^2/16) s, ∀ᵐ x ∂volume.restrict (ball o (R/4)),
        gamma (fun y => Real.log (v t y)) x - 2 * (w t x / v t x) ≤ 5760/R^2 := by
  obtain ⟨v,w,g,hv,he,hc,hp,hw,hd,_,hg,_,hly⟩ := local_weak_li_yau hR hu
  let J := Ioo (s-(R/4)^2) s
  let V := ball o (R/4)
  have hj : J ⊆ Ioo (s-R^2) s := Ioo_subset_Ioo (by nlinarith) le_rfl
  have hx : V ⊆ ball o R := ball_subset_ball (by linarith)
  have hcl := weak_classical (v := fun t x => w (t,x)) isOpen_Ioo isOpen_ball hv hc hd
  let F := fun q : ℝ × X => (spatialFlux v q / v q.1 q.2)^2 - 2 * (w q / v q.1 q.2)
  have hn := fun q hq => (hp q hq).ne'
  have H : ContinuousOn F (ocyl s o R) :=
    ((hcl.cont.div hc hn).pow 2).sub (continuousOn_const.mul (hw.div hc hn))
  have hpt : ∀ q ∈ J ×ˢ V, F q ≤ 5760/R^2 := by
    apply extend_rectangle isOpen_Ioo isOpen_ball (H.mono (Set.prod_mono hj hx))
    unfold ocyl at hly
    rw [← Measure.prod_restrict] at hly
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (s-R^2) s),
      ∀ᵐ x ∂volume.restrict (ball o R), g (t,x) = gamma (fun y => Real.log (v t y)) x at hg
    filter_upwards [Measure.ae_ae_of_ae_prod hly,ae_restrict_of_ae_restrict_of_subset hj hg,
      ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)] with t h1 h2 ht
    filter_upwards [h1,ae_restrict_of_ae_restrict_of_subset hx h2,
      ae_restrict_of_ae_restrict_of_subset hx (hcl.log_energy isOpen_ball hc hp (hj ht))]
      with x h3 h4 h5
    rw [h4,h5] at h3
    exact h3
  refine ⟨v,fun t x => w (t,x),hv,he,hc,hp,hw,hd,hcl,hpt,?_⟩
  intro t ht
  have ht' : t ∈ J := ⟨by linarith [ht.1],ht.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hx
    (hcl.log_energy isOpen_ball hc hp (hj ht')),ae_restrict_mem measurableSet_ball] with x e ex
  rw [e]
  exact hpt (t,x) ⟨ht',ex⟩

end LiYau.Interval
