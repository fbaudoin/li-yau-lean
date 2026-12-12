import LiYau.IntervalSlices

/-! # Smoothing and positivity of interval heat steps -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {a s t T : ℝ} {u v : ℝ → X → ℝ}

lemma heat_joint (f : H) (ha : a < t) (x : X) :
    ContinuousAt (fun q : ℝ × X => heat (q.1-a) f q.2) (t,x) := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have ht := sub_pos.mpr ha
  have hw : ∀ᶠ q : ℝ × X in 𝓝 (t,x), (t-a)/2 < q.1-a :=
    ((continuous_fst.sub continuous_const).continuousAt).eventually
      (lt_mem_nhds (half_lt_self ht))
  change ContinuousAt (fun q : ℝ × X => ∫ z, kernel (q.1-a) q.2 z * f z) (t,x)
  refine continuousAt_of_dominated (F := fun (q : ℝ × X) (z : X) => kernel (q.1-a) q.2 z * f z)
    (hw.mono fun q h => (row_integrable ((half_pos ht).trans h) hi q.2).aestronglyMeasurable)
    ?_ (hi.norm.const_mul (∑' n, timeBound 0 ((t-a)/2) n)) ?_
  · filter_upwards [hw] with q h
    apply ae_of_all
    intro z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [timeSeries_zero] using timeSeries_bound 0 (half_pos ht) h.le q.2 z
  apply ae_of_all
  intro z
  have hc := kernel_continuous.continuousAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (t-a,x,z) ∈ Ioi 0 ×ˢ univ from ⟨ht,mem_univ _⟩))
  have hmap : ContinuousAt (fun q : ℝ × X => (q.1-a,q.2,z)) (t,x) := by fun_prop
  have he := hc.comp (f := fun q : ℝ × X => (q.1-a,q.2,z)) hmap
  simp only [Function.comp_def] at he
  exact he.mul continuousAt_const

lemma heat_positive {f : X → ℝ} (hi : Integrable f volume) (hf : ∀ᵐ z ∂volume, 0 < f z) (ht : 0 < t) (x : X) :
    0 < heat t f x := by
  have hi := row_integrable ht hi x
  have hp := hf.mono fun z hz => mul_pos (kernel_pos ht x z) hz
  have hs : Function.support (fun z => kernel t x z * f z) =ᵐ[volume] univ := by
    filter_upwards [hp] with z hz
    exact ⟨fun _ => mem_univ _,fun _ => hz.ne'⟩
  rw [heat,integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi,
    measure_congr hs]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

/-- The operator semigroup law upgraded to equality at every spatial point. -/
lemma heat_restart (f : H) (hs : 0 ≤ s) (ht : 0 < t) :
    heat t (P s f) = heat (t+s) f := by
  have h := P_ae (add_pos_of_pos_of_nonneg ht hs) f
  rw [P_add ht.le hs,ContinuousLinearMap.comp_apply] at h
  exact (Continuous.ae_eq_iff_eq volume
    (heat_continuous ht ((Lp.memLp _).integrable (by norm_num)))
    (heat_continuous (add_pos_of_pos_of_nonneg ht hs)
      ((Lp.memLp _).integrable (by norm_num)))).mp ((P_ae ht _).symm.trans h)

lemma earlier_time {p : ℝ → Prop} (ht : 0 < t)
    (h : ∀ᵐ r ∂volume, r ∈ Ioo 0 t → p r) : ∃ r ∈ Ioo 0 t, p r := by
  have : NeZero ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    ⟨mt Measure.restrict_eq_zero.mp
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr ht)).ne'⟩
  exact ((ae_restrict_mem measurableSet_Ioo).and
    ((ae_restrict_iff' measurableSet_Ioo).mpr h)).exists

lemma strip_ae (hw : form.Weak (Ioo 0 T) univ u)
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ))
    (he : ∀ᵐ r ∂volume, r ∈ Ioo 0 T → u r =ᵐ[volume] v r) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod volume).restrict (Ioo 0 T ×ˢ (univ : Set X)),
      u q.1 q.2 = v q.1 q.2 := by
  classical
  let D := Ioo 0 T ×ˢ (univ : Set X)
  have hm : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hv : Measurable (D.indicator (fun q => v q.1 q.2)) := by
    rw [show D.indicator (fun q => v q.1 q.2) = D.piecewise (fun q => v q.1 q.2) (fun _ => (0:ℝ)) by
      funext q; by_cases h : q ∈ D <;> simp [h]]
    exact hc.measurable_piecewise continuousOn_const hm
  have h : D.indicator (fun q => u q.1 q.2) =ᵐ[(volume : Measure ℝ).prod volume]
      D.indicator (fun q => v q.1 q.2) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hw.1 hv)).mpr
    filter_upwards [he] with r hr
    by_cases h : r ∈ Ioo 0 T
    · filter_upwards [hr h] with z hz
      simp [D,h,hz]
    exact ae_of_all _ fun z => by simp [D,h]
  rw [ae_restrict_iff' hm]
  filter_upwards [h] with q hq hmem
  simpa only [indicator_of_mem hmem] using hq

end LiYau.Interval
