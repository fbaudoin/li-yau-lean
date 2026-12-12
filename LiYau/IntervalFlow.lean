import LiYau.IntervalLiYau
import LiYau.PositiveTrace

/-! # Li–Yau for heat flows from positive measures on the Neumann interval -/

open Real MeasureTheory Set Filter Topology

namespace LiYau.Interval

noncomputable def flow (ν : Measure X) (t : ℝ) (x : X) := ∫ z, kernel t x z ∂ν

variable {ν : Measure X} {t T : ℝ}

lemma flow_pos [IsFiniteMeasure ν] (hn : ν ≠ 0) (ht : 0 < t) (x : X) :
    0 < flow ν t x := by
  have hi : Integrable (kernel t x) ν :=
    (kernel_slice ht x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [flow,integral_pos_iff_support_of_nonneg (fun z => (kernel_pos ht x z).le) hi,
    show Function.support (kernel t x) = univ from
      eq_univ_of_forall fun z => (kernel_pos ht x z).ne']
  exact Measure.measure_univ_pos.mpr hn

/-- On the compact interval every finite nonzero measure gives a positive
flow. Its logarithmic time derivative is the ordinary derivative. -/
theorem flow_li_yau [IsFiniteMeasure ν] (hn : ν ≠ 0) (ht : 0 < t) :
    localForm univ (fun x => log (flow ν t x)) ∧
    ∀ᵐ y ∂volume, gamma (fun x => log (flow ν t x)) y ≤
      deriv (fun s => log (flow ν s y)) t + 1 / (2*t) := by
  have hA : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hθ,h4,ha⟩ := thetaA_spec hA
  have hi : ∀ s ∈ Ioo 0 (t+1), ∀ x, Integrable (kernel s x) ν :=
    fun s hs x => (kernel_slice hs.1 x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm : t ∈ Ioo 0 (t+1) := ⟨ht,by linarith⟩
  obtain ⟨hc,hc',hd⟩ := entropyKernel.positive_regular hA (le_refl 0) zero_lt_one
    hθ h4 ha li_yau ν hi
  obtain ⟨hf,hg⟩ := heatKernelSpace.positive_LY zero_lt_one li_yau ν hn hi
    (fun s x => ∫ z, timeSeries 1 s x z ∂ν) hc hc' hd t hm
  refine ⟨hf,?_⟩
  filter_upwards [hg] with y hy
  have h : HasDerivAt (fun s => flow ν s y) (∫ z, timeSeries 1 t y z ∂ν) t := hd t hm y
  rw [(h.log (flow_pos hn ht y).ne').deriv,show 1 / (2*t) = 1 / 2 / t by ring]
  rw [one_mul,add_zero] at hy
  exact hy

/-- The initial trace of a continuous positive semigroup evolution on a
finite strip is finite, by the strictly positive lower bound on one row. -/
theorem flow_representation (hT : 0 < T) {u : ℝ → X → ℝ}
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x)
    (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hev : ∀ s t : ℝ, 0 < s → 0 < t → s+t < T → ∀ x,
      u (s+t) x = heat t (u s) x) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.Regular ∧ ν ≠ 0 ∧
      ∀ t ∈ Ioo 0 T, u t = flow ν t := by
  obtain ⟨ν,hr,hn,he⟩ := entropyKernel.representation_of_evolution
    (by norm_num : (0:ℝ) < 1/2) (le_refl 0) zero_lt_one li_yau hT hp hc hev
  have ht := half_pos hT
  have hi : Integrable (kernel (T/2) 0) ν := (he _ ⟨ht,half_lt_self hT⟩ 0).1
  let c := exp (-1 / (4*(T/2))) / (2 * √(π*(T/2)))
  have hpos : 0 < c := by unfold c; positivity
  have hconst : Integrable (fun _ : X => c) ν := by
    refine hi.mono' aestronglyMeasurable_const (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    exact kernel_uniform_lower ht 0 z
  exact ⟨ν,(integrable_const_iff_isFiniteMeasure hpos.ne').mp hconst,hr,hn,
    fun s hs => funext fun x => (he s hs x).2⟩

theorem evolution_li_yau {u : ℝ → X → ℝ}
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x)
    (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hev : ∀ s t : ℝ, 0 < s → 0 < t → s+t < T → ∀ x,
      u (s+t) x = heat t (u s) x) (ht : t ∈ Ioo 0 T) :
    localForm univ (fun x => log (u t x)) ∧
    ∀ᵐ y ∂volume, gamma (fun x => log (u t x)) y ≤
      deriv (fun s => log (u s y)) t + 1 / (2*t) := by
  obtain ⟨ν,hν,_,hn,he⟩ := flow_representation (ht.1.trans ht.2) hp hc hev
  obtain ⟨hf,hg⟩ := flow_li_yau hn ht.1
  rw [he t ht]
  refine ⟨hf,?_⟩
  filter_upwards [hg] with y hy
  have eq : (fun s => log (u s y)) =ᶠ[𝓝 t] (fun s => log (flow ν s y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [he s hs]
  rw [eq.deriv_eq]
  exact hy

end LiYau.Interval
