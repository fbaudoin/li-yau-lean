import LiYau.IntervalWeakPositive

/-! # One initial trace on the whole positive time axis -/

open Real MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {u : ℝ → X → ℝ}

theorem flow_restart (ν : Measure X) [IsFiniteMeasure ν] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : X) :
    heat t (flow ν s) x = flow ν (t+s) x := by
  have hc : Continuous (fun q : X × X => kernel s q.1 q.2) :=
    kernel_continuous.comp_continuous (f := fun q : X × X => (s,q)) (by fun_prop)
      (fun q => ⟨hs,mem_univ _⟩)
  have hi : Integrable (fun q : X × X => kernel t x q.1 * kernel s q.1 q.2)
      (volume.prod ν) :=
    (((kernel_slice ht x).comp continuous_fst).mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold heat flow
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun z => kernel_semigroup ht hs x z)

/-- A finite initial measure found on (0,1) works on every longer strip. -/
theorem weak_representation_forever (hw : form.Weak (Ioi 0) univ u)
    (hp : FormData.Positive volume (Ioi 0 ×ˢ univ) u) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.Regular ∧ ν ≠ 0 ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ (univ : Set X)),
        u q.1 q.2 = flow ν q.1 q.2 := by
  have strip (T : ℝ) : form.PositiveWeak T u :=
    ⟨hw.restrict isOpen_Ioo isOpen_univ Ioo_subset_Ioi_self Subset.rfl,
      hp.mono fun _ h hq => h ⟨hq.1.1,hq.2⟩⟩
  obtain ⟨ν,hν,hr,hn,he⟩ := weak_representation (strip 1) one_pos
  refine ⟨ν,hν,hr,hn,?_⟩
  rw [ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
  rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)] at he
  have extend (n : ℕ) :
      ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)), q.1 ∈ Ioo 0 ((n:ℝ)+1) →
        u q.1 q.2 = flow ν q.1 q.2 := by
    obtain ⟨μ,hμ,_,_,hm⟩ := weak_representation (strip (n+1)) (by positivity)
    rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)] at hm
    have hh := Measure.ae_ae_of_ae_prod (he.and hm)
    filter_upwards [hm] with q h hq
    have ht := lt_min hq.1 (zero_lt_one : (0:ℝ) < 1)
    have ha : ∀ᵐ r ∂volume, r ∈ Ioo 0 (min q.1 1) → flow μ r =ᵐ[volume] flow ν r := by
      filter_upwards [hh] with r h' hr'
      filter_upwards [h'] with z hz
      have h1 := (lt_min_iff.mp hr'.2).2
      have h2 := (lt_min_iff.mp hr'.2).1.trans hq.2
      exact (hz.2 ⟨⟨hr'.1,h2⟩,mem_univ z⟩).symm.trans (hz.1 ⟨⟨hr'.1,h1⟩,mem_univ z⟩)
    obtain ⟨r,hrr,er⟩ := earlier_time ht ha
    have hd := sub_pos.mpr (lt_min_iff.mp hrr.2).1
    have eq : heat (q.1-r) (flow μ r) q.2 = heat (q.1-r) (flow ν r) q.2 := by
      apply integral_congr_ae
      filter_upwards [er] with z hz
      rw [hz]
    rw [flow_restart μ hrr.1 hd,flow_restart ν hrr.1 hd,sub_add_cancel] at eq
    exact (h ⟨hq,mem_univ _⟩).trans eq
  filter_upwards [ae_all_iff.mpr extend] with q h hq
  obtain ⟨n,hn'⟩ := exists_nat_gt q.1
  exact h n ⟨hq.1,by linarith⟩

/-- The same representative works at every positive time, with the
one-dimensional Li–Yau coefficient and no time-independent correction. -/
theorem weak_li_yau_forever (hw : form.Weak (Ioi 0) univ u)
    (hp : FormData.Positive volume (Ioi 0 ×ˢ univ) u) :
    ∃ v w : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ (univ : Set X)),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      (∀ t > 0, ∀ x, 0 < v t x ∧ HasDerivAt (fun r => v r x) (w t x) t) ∧
      ∀ t > 0, localForm univ (fun x => log (v t x)) ∧
        ∀ᵐ y ∂volume, gamma (fun x => log (v t x)) y ≤
          deriv (fun s => log (v s y)) t + 1 / (2*t) := by
  obtain ⟨ν,hν,_,hn,he⟩ := weak_representation_forever hw hp
  have hA : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hθ,h4,ha⟩ := thetaA_spec hA
  have hi (T : ℝ) : ∀ s ∈ Ioo 0 T, ∀ x, Integrable (kernel s x) ν :=
    fun s hs x => (kernel_slice hs.1 x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have reg (T : ℝ) := entropyKernel.positive_regular hA (le_refl 0) zero_lt_one
    hθ h4 ha li_yau ν (hi T)
  have hmem (q : ℝ × X) (hq : q ∈ Ioi (0:ℝ) ×ˢ (univ : Set X)) :
      Ioo 0 (q.1+1) ×ˢ (univ : Set X) ∈ 𝓝 q :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hq.1,by linarith⟩,hq.2⟩
  exact ⟨flow ν,fun t x => ∫ z, timeSeries 1 t x z ∂ν,he,
    fun q hq => ((reg (q.1+1)).1.continuousAt (hmem q hq)).continuousWithinAt,
    fun q hq => ((reg (q.1+1)).2.1.continuousAt (hmem q hq)).continuousWithinAt,
    fun t ht x => ⟨flow_pos hn ht x,(reg (t+1)).2.2 t ⟨ht,by linarith⟩ x⟩,
    fun _ ht => flow_li_yau hn ht⟩

end LiYau.Interval
