import LiYau.IntervalWeakFlow

/-! # Initial trace and sharp Li–Yau estimate for positive weak Neumann solutions -/

open Real MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {T : ℝ} {u : ℝ → X → ℝ}

/-- The integrated equation and space-time positivity suffice. The initial
measure represents the solution up to the null sets allowed by the equation. -/
theorem weak_representation (hw : form.PositiveWeak T u) (hT : 0 < T) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.Regular ∧ ν ≠ 0 ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod volume).restrict (Ioo 0 T ×ˢ (univ : Set X)),
        u q.1 q.2 = flow ν q.1 q.2 := by
  obtain ⟨v,hc,he,hev⟩ := weak_evolution hw.1
  have hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x := by
    intro t ht x
    have hh : ∀ᵐ r ∂volume, r ∈ Ioo 0 t → ∀ᵐ z ∂volume, 0 < v r z := by
      filter_upwards [he,Measure.ae_ae_of_ae_prod hw.2] with r hr h
      intro hrt
      have hm : r ∈ Ioo 0 T := ⟨hrt.1,hrt.2.trans ht.2⟩
      filter_upwards [hr hm,h] with z hz hz'
      exact (hz' ⟨hm,mem_univ _⟩).trans_eq hz
    obtain ⟨r,hr,hpos⟩ := earlier_time ht.1 hh
    have hv : Continuous (v r) := hc.comp_continuous (f := fun z => (r,z)) (by fun_prop)
      (fun z => ⟨⟨hr.1,hr.2.trans ht.2⟩,mem_univ z⟩)
    have h := hev r (t-r) hr.1 (sub_pos.mpr hr.2) (by linarith [ht.2]) x
    rw [show r+(t-r) = t by ring] at h
    rw [h]
    exact heat_positive (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hpos (sub_pos.mpr hr.2) x
  obtain ⟨ν,hν,hreg,hn,hrep⟩ := flow_representation hT hp hc hev
  refine ⟨ν,hν,hreg,hn,?_⟩
  filter_upwards [strip_ae hw.1 hc he,ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
    with q hq hmem
  rw [hq,hrep q.1 hmem.1]

/-- Proposition positive on the interval. The continuous positive version
has a continuous time derivative and satisfies the estimate at each time.
The spatial exceptional set may depend on the time. -/
theorem weak_li_yau (hw : form.PositiveWeak T u) (hT : 0 < T) :
    ∃ v w : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod volume).restrict (Ioo 0 T ×ˢ (univ : Set X)),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x ∧ HasDerivAt (fun r => v r x) (w t x) t) ∧
      ∀ t ∈ Ioo 0 T, localForm univ (fun x => log (v t x)) ∧
        ∀ᵐ y ∂volume, gamma (fun x => log (v t x)) y ≤
          deriv (fun s => log (v s y)) t + 1 / (2*t) := by
  obtain ⟨ν,hν,_,hn,he⟩ := weak_representation hw hT
  have hA : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hθ,h4,ha⟩ := thetaA_spec hA
  have hi : ∀ s ∈ Ioo 0 T, ∀ x, Integrable (kernel s x) ν :=
    fun s hs x => (kernel_slice hs.1 x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨hc,hc',hd⟩ := entropyKernel.positive_regular hA (le_refl 0) zero_lt_one
    hθ h4 ha li_yau ν hi
  exact ⟨flow ν,fun t x => ∫ z, timeSeries 1 t x z ∂ν,he,hc,hc',
    fun t ht x => ⟨flow_pos hn ht.1 x,hd t ht x⟩,fun _ ht => flow_li_yau hn ht.1⟩

end LiYau.Interval
