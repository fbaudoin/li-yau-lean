import LiYau.IntervalSmoothing

/-! # The continuous semigroup representative of an integrated weak solution -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {T : ℝ} {u : ℝ → X → ℝ}

/-- No positivity or a priori continuity is used for the evolution law. -/
theorem weak_evolution (hw : form.Weak (Ioo 0 T) univ u) :
    ∃ v : ℝ → X → ℝ,
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ᵐ r ∂volume, r ∈ Ioo 0 T → u r =ᵐ[volume] v r) ∧
      ∀ s t : ℝ, 0 < s → 0 < t → s+t < T → ∀ x, v (s+t) x = heat t (v s) x := by
  obtain ⟨S,g,_,hS,hg,hP⟩ := weak_slices hw
  have early : ∀ t ∈ Ioo 0 T, ∃ r ∈ S, r < t := by
    intro t ht
    obtain ⟨r,hr,hr'⟩ := earlier_time (p := fun r => r ∈ S) ht.1
      (hS.mono fun _ h h' => h ⟨h'.1,h'.2.trans ht.2⟩)
    exact ⟨r,hr',hr.2⟩
  have step : ∀ r ∈ S, ∀ s ∈ S, ∀ t, r ≤ s → s < t →
      heat (t-s) (g s) = heat (t-r) (g r) := by
    intro r hr s hs t hrs hst
    rcases hrs.eq_or_lt with rfl | hrs
    · rfl
    rw [hP r hr s hs hrs,heat_restart _ (sub_nonneg.mpr hrs.le) (sub_pos.mpr hst),
      sub_add_sub_cancel]
  have aux := early
  choose! a ha ht using aux
  let v := fun t => heat (t-a t) (g (a t))
  have fromSlice : ∀ t ∈ Ioo 0 T, ∀ r ∈ S, r < t → v t = heat (t-r) (g r) := by
    intro t h r hr hrt
    rcases le_total r (a t) with hle | hle
    · exact step r hr _ (ha t h) t hle (ht t h)
    exact (step _ (ha t h) r hr t hle hrt).symm
  refine ⟨v,?_,?_,?_⟩
  · rintro ⟨t,x⟩ ⟨h,_⟩
    obtain ⟨r,hr,hrt⟩ := early t h
    apply ContinuousWithinAt.congr_of_eventuallyEq (heat_joint (g r) hrt x).continuousWithinAt
      _ (congrFun (fromSlice t h r hr hrt) x)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hrt))] with q hq hq'
    exact congrFun (fromSlice q.1 hq.1 r hr hq') q.2
  · filter_upwards [hS] with t h ht'
    obtain ⟨r,hr,hrt⟩ := early t ht'
    rw [fromSlice t ht' r hr hrt]
    refine (hg t (h ht')).symm.trans ?_
    rw [hP r hr t (h ht') hrt]
    exact P_ae (sub_pos.mpr hrt) _
  · intro s t hs ht' hst x
    obtain ⟨r,hr,hrs⟩ := early s ⟨hs,by linarith⟩
    rw [fromSlice (s+t) ⟨add_pos hs ht',hst⟩ r hr (by linarith),
      fromSlice s ⟨hs,by linarith⟩ r hr hrs,show s+t-r = t+(s-r) by ring,
      ← heat_restart _ (sub_nonneg.mpr hrs.le) ht']
    apply integral_congr_ae
    filter_upwards [P_ae (sub_pos.mpr hrs) (g r)] with z hz
    rw [hz]

end LiYau.Interval
