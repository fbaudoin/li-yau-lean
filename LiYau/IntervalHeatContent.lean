import LiYau.IntervalVKernel

/-! # Initial heat content of measurable subsets of the interval -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

theorem inner_tendsto {E : Set X} (hE : MeasurableSet E) :
    Tendsto (fun s => ∫ x in E, ∫ z in E, kernel s z x) (𝓝[>] 0)
      (𝓝 ((volume : Measure X) E).toReal) := by
  let f := E.indicator (fun _ => (1:ℝ))
  have hf : MemLp f 2 volume := (memLp_const (1:ℝ)).indicator hE.nullMeasurableSet
  let u := hf.toLp f
  let L : H →L[ℝ] ℝ := innerSL ℝ u
  have eq (w : H) : L w = ∫ x in E, w x := by
    change inner ℝ u w = _
    rw [L2.inner_def,← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change u x = f x at hx
    rw [hx]
    by_cases h : x ∈ E <;> simp [f,h,RCLike.inner_apply]
  have e : L u = ((volume : Measure X) E).toReal := by
    rw [eq]
    have h : ∀ᵐ x ∂volume.restrict E, u x = 1 := by
      filter_upwards [ae_restrict_of_ae hf.coeFn_toLp,ae_restrict_mem hE] with x hx he
      exact hx.trans (indicator_of_mem he _)
    rw [integral_congr_ae h]
    simp [Measure.real]
  rw [← e]
  apply (L.continuous.continuousAt.tendsto.comp (P_strong u)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change L (P s u) = _
  rw [eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (heat_toLp_ae hf hs)] with x hx
  exact hx.trans (heat_indicator hE s x)

end LiYau.Interval
