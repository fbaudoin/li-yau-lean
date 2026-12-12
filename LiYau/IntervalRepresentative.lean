import LiYau.IntervalWeakRegular
import LiYau.IntervalBorel
import LiYau.IntervalGevrey

/-! # Regular representatives from the integrated equation -/

open MeasureTheory Set Filter Topology Metric
namespace LiYau.Interval

variable {I : Set ℝ} {U : Set X} {u v : ℝ → X → ℝ}

lemma weak_congr_continuous (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
      u q.1 q.2 = v q.1 q.2) : form.Weak I U v := by
  classical
  have H := (hi.prod ho).measurableSet
  apply hw.congr _ ((ae_restrict_iff' H).mp he)
  convert hc.measurable_piecewise (continuousOn_const (c := (0:ℝ))) H using 1
  ext q
  by_cases h : q ∈ I ×ˢ U <;> simp [Set.piecewise,h]

/-- Every nonnegative weak solution has one regular representative, with
Borel slices and classical spatial derivatives at all time orders. -/
theorem regular_version (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hp : ∀ᵐ q ∂(volume : Measure ℝ).prod (volume : Measure X),
      q ∈ I ×ˢ U → 0 ≤ u q.1 q.2) :
    ∃ v : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
        u q.1 q.2 = v q.1 q.2) ∧
      (∀ q ∈ I ×ˢ U, 0 ≤ v q.1 q.2) ∧
      form.RegularOn I U v (timeSlice 1 v) ∧
      borelClass.Sol (I ×ˢ U) v (zeroExtend I U (timeSlice 1 v)) ∧
      ∀ k, ClassicalOn (I ×ˢ U) (timeSlice k v) (timeSlice (k+1) v) := by
  obtain ⟨f,_,he,hp,_,hc,_⟩ := gevrey_version hi ho hw hp
  have hf : ContinuousOn (fun q : ℝ × X => f q.1 q.2) (I ×ˢ U) := by
    simpa only [iteratedDeriv_zero] using hc 0
  let v := zeroExtend I U f
  have e : EqOn (fun q : ℝ × X => v q.1 q.2) (fun q => f q.1 q.2) (I ×ˢ U) :=
    fun q hq => zeroExtend_eq _ hq.1 _ hq.2
  have Hv := hf.congr e
  have eq : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
      u q.1 q.2 = v q.1 q.2 := by
    filter_upwards [he,ae_restrict_mem (hi.prod ho).measurableSet] with q d hq
    exact d.trans (e hq).symm
  have hr := weak_regular hi ho (weak_congr_continuous hi ho hw Hv eq) Hv
  have E : zeroExtend I U v = v := by
    ext t x
    by_cases h : (t,x) ∈ I ×ˢ U <;> simp [v,zeroExtend,h]
  have hs := accepts_extension hi ho hr Subset.rfl
  rw [E] at hs
  exact ⟨v,eq,fun q hq => (hp q hq).trans_eq (e hq).symm,hr,hs,
    weak_classical_all hi ho hw Hv eq⟩

end LiYau.Interval
