import LiYau.IntervalClosure

/-! # Passage to the energy limit on the full open set -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {U V : Set X} {v : ℕ → X → ℝ} {w : X → ℝ}

lemma exhaust_bound (ho : IsOpen U) {f : X → ENNReal} {C : ENNReal}
    (h : ∀ V, IsOpen V → closure V ⊆ U → ∫⁻ x in V, f x ≤ C) :
    ∫⁻ x in U, f x ≤ C := by
  obtain ⟨K,hk,hs,he,hm⟩ := ho.exists_iUnion_isClosed
  rw [← he,setLIntegral_iUnion_of_directed f hm.directed_le]
  apply iSup_le
  intro n
  obtain ⟨W,hw,hi,hW⟩ := enlarge (hk n).isCompact ho (hs n)
  exact (lintegral_mono_set hi).trans (h W hw hW)

lemma patch_fatou (hv : IsOpen V) {a : ℕ → F} {b : F}
    (ha : ∀ n, Matches V (a n) (v n)) (hb : Matches V b w)
    (ht : Tendsto a atTop (𝓝 b)) {C : ENNReal}
    (h : ∀ᶠ n in atTop, ∫⁻ x in V, ENNReal.ofReal (gamma (v n) x) ≤ C) :
    ∫⁻ x in V, ENNReal.ofReal (gamma w x) ≤ C := by
  obtain ⟨p,hp,e⟩ := (tendstoInMeasure_of_tendsto_Lp
    (grad.continuous.continuousAt.tendsto.comp ht)).exists_seq_tendsto_ae
  let f := fun n x => ENNReal.ofReal (gamma (v (p n)) x)
  refine le_trans (le_of_eq ?_) ((lintegral_liminf_le (μ := volume.restrict V) (u := atTop)
    (f := f) fun n => ((slopeD_meas _).pow_const 2).ennreal_ofReal).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae e,slopeD_lift (u := b) (f := w) hv hb,
      ae_all_iff.mpr (fun n => slopeD_lift (u := a n) (f := v n) hv (ha n))] with x l i j
    rw [gamma,i]
    exact (Tendsto.liminf_eq ((ENNReal.tendsto_ofReal (l.pow 2)).congr'
      (show ∀ᶠ n in atTop, ENNReal.ofReal ((grad (a (p n))) x ^ 2) = f n x from
        Eventually.of_forall fun n => by simp [f,gamma,j]))).symm
  · refine liminf_le_of_le (by isBoundedDefault) ?_
    intro d hd
    obtain ⟨n,h1,h2⟩ := (hd.and (hp.tendsto_atTop.eventually h)).exists
    exact h1.trans h2

theorem local_closed (ho : IsOpen U) (hf : ∀ n, localForm U (v n))
    (hb : ∃ C, ∀ n, ∀ x ∈ U, |v n x| ≤ C)
    (ht : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (w x))) (h : EnergyCauchy U v) :
    localForm U w ∧ Tendsto (fun n => ∫⁻ x in U, ENNReal.ofReal
      (gamma (fun z => w z - v n z) x)) atTop (𝓝 0) := by
  constructor
  · intro x hx
    obtain ⟨V,hv,hk,hs⟩ := enlarge isCompact_singleton ho (singleton_subset_iff.mpr hx)
    obtain ⟨_,b,_,e,_⟩ := lifted_limit ho hv hs hf hb ht h
    exact ⟨V,hv,hk rfl,b,e⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp (energy_tendsto hf h) δ hδ)
  filter_upwards [eventually_ge_atTop N.2] with m hm
  apply exhaust_bound ho
  intro V hv hs
  obtain ⟨a,b,ha,e,l⟩ := lifted_limit ho hv hs hf hb ht h
  apply patch_fatou (v := fun n z => v n z - v m z) hv (fun n => (ha n).sub (ha m))
    (e.sub (ha m)) (l.sub tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop N.1] with n hn
  exact (lintegral_mono_set (subset_closure.trans hs)).trans (hN (n,m) ⟨hn,hm⟩)

end LiYau.Interval
