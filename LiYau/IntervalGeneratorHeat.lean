import LiYau.IntervalGenerator

/-! # Heat evolution of data in the Neumann generator domain -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {f g : X → ℝ} {t T : ℝ}

lemma heat_joint_positive (hf : Integrable f volume) :
    ContinuousOn (fun q : ℝ × X => heat q.1 f q.2) (Ioi 0 ×ˢ univ) := by
  simpa only [heatJet,timeSeries_zero,heat] using heatJet_cont 0 hf

lemma heat_time_cont (hf : Integrable f volume) (x : X) :
    ContinuousOn (fun t => heat t f x) (Ioi 0) :=
  (heat_joint_positive hf).comp (f := fun t => (t,x)) (by fun_prop) fun _ h => ⟨h,trivial⟩

/-- Integrability up to zero follows from positivity and preservation of mass. -/
theorem heat_time_ae (hf : Integrable f volume) (ht : 0 < T) :
    ∀ᵐ x ∂volume, IntervalIntegrable (fun s => heat s f x) volume 0 T := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have m : AEStronglyMeasurable (fun q : ℝ × X => heat q.1 f q.2)
      (μ.prod volume) := by
    have e : μ.prod (volume : Measure X) =
        (volume.prod volume).restrict (Ioc 0 T ×ˢ (univ : Set X)) := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [e]
    exact ((heat_joint_positive hf).mono (prod_mono_left Ioc_subset_Ioi_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have i : Integrable (fun q : ℝ × X => heat q.1 f q.2) (μ.prod volume) := by
    apply (integrable_prod_iff m).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
        with s hs
      exact (heat_continuous hs.1 hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    apply (integrable_const (μ := μ) (∫ y, |f y|)).mono'
      m.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
      with s hs
    change ‖∫ x, ‖heat s f x‖‖ ≤ ∫ y, |f y|
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
      ← heat_integral hs.1 hf.abs]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((heat_continuous hs.1 hf.abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    apply ae_of_all
    intro x
    apply le_trans (norm_integral_le_integral_norm _)
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun y => by
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos hs.1 x y)]))
  exact i.prod_left_ae.mono fun _ h => (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr h

lemma generator.heat_deriv (p : generator f g) (ht : 0 < t) (x : X) :
    HasDerivAt (fun r => heat r f x) (heat t g x) t := by
  obtain ⟨a,b,ha,hb,hp⟩ := p
  obtain ⟨w,hw⟩ := kernel_lift ht x
  have e : heat t g x = -∫ y, cross (kernel t x) f y := by
    rw [← (cross_energy hw ha).2,energy_eq,real_inner_comm,← energy_eq,
      ← eq_neg_of_add_eq_zero_left (hp w)]
    apply integral_congr_ae
    filter_upwards [hw,hb] with y i j
    rw [i,j,mul_comm]
  rw [e]
  exact ibp_form ha x ht

theorem generator.heat_map (p : generator f g) (ht : 0 < t) :
    generator (Interval.heat t f) (Interval.heat t g) := by
  have i := p.memLp.1.integrable (by norm_num)
  obtain ⟨a,b,ha,hb,hp⟩ := heat_poisson ht i
  refine ⟨a,b,ha,?_,hp⟩
  apply hb.trans
  apply ae_of_all
  intro x
  have d : HasDerivAt (fun r => Interval.heat r f x) (heatJet 1 f t x) t := by
    simpa only [heatJet,timeSeries_zero,Interval.heat] using timeSeries_integral_deriv 0 ht x i
  exact d.unique (p.heat_deriv ht x)


theorem generator.ftc (p : generator f g) (ht : 0 < T) :
    ∀ᵐ x ∂volume, f x = heat T f x - ∫ r in (0:ℝ)..T, heat r g x := by
  have i := p.memLp.1.integrable (by norm_num)
  have j := p.memLp.2.integrable (by norm_num)
  have l : localForm univ f := by
    obtain ⟨a,_,ha,_⟩ := p
    exact localForm_iff.mpr ⟨a,ha⟩
  obtain ⟨s,hs,ls,es⟩ := heat_subsequence l
  filter_upwards [heat_time_ae j ht,es] with x ix ex
  have c := intervalIntegral.continuousOn_primitive_interval
    (f := fun r => heat r g x) (μ := volume) (a := 0) (b := T) (by
      rw [uIcc_of_le ht.le,integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp ix)
  rw [uIcc_of_le ht.le] at c
  have l0 : Tendsto (fun n => ∫ r in (0:ℝ)..s n, heat r g x) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (c (0:ℝ) ⟨le_rfl,ht.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ls,(ls.eventually (gt_mem_nhds ht)).mono
        fun n hn => ⟨(hs n).le,(show s n < T from hn).le⟩⟩)
  apply tendsto_nhds_unique ex
  apply Tendsto.congr' _ ((tendsto_const_nhds (x := heat T f x)).sub
    ((tendsto_const_nhds (x := ∫ r in (0:ℝ)..T, heat r g x)).sub l0) |>.mono_right
      (by simp))
  filter_upwards [ls.eventually (gt_mem_nhds ht)] with n hn
  have le : s n ≤ T := (show s n < T from hn).le
  have a : IntervalIntegrable (fun r => heat r g x) volume 0 (s n) :=
    ix.mono_set (by rw [uIcc_of_le ht.le,uIcc_of_le (hs n).le]; exact Icc_subset_Icc_right le)
  have b : IntervalIntegrable (fun r => heat r g x) volume (s n) T :=
    ix.mono_set (by rw [uIcc_of_le ht.le,uIcc_of_le le]; exact Icc_subset_Icc_left (hs n).le)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le
    ((heat_time_cont i x).mono fun _ h => (hs n).trans_le h.1)
    (fun r hr => p.heat_deriv ((hs n).trans hr.1) x) b
  rw [← intervalIntegral.integral_add_adjacent_intervals a b,e]
  ring

end LiYau.Interval
