import LiYau.IntervalCutPath
import LiYau.IntervalEntropy
import LiYau.Step1

/-! # The truncated gradient test and weighted Poincaré interface -/

open MeasureTheory Set Filter Topology
open scoped NNReal
namespace LiYau.Interval

theorem heat_subsequence {f : X → ℝ} (hf : localForm univ f) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => heat (s n) f x) atTop (𝓝 (f x)) := by
  obtain ⟨a,ha⟩ := localForm_lift hf
  obtain ⟨s,_,hs,ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  obtain ⟨p,hp,he⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((P_strong (form.j a)).comp ht)).exists_seq_tendsto_ae
  refine ⟨s ∘ p,fun n => hs _,(ht.mono_right nhdsWithin_le_nhds).comp hp.tendsto_atTop,?_⟩
  filter_upwards [he,ha,ae_all_iff.mpr (fun n => P_ae (hs (p n)) (form.j a))] with x e d h
  rw [← d]
  apply e.congr'
  exact Eventually.of_forall fun n => (h n).trans (integral_congr_ae
    (ha.mono fun y hy => congrArg (kernel (s (p n)) x y * ·) hy))

theorem gradient_test {U : Set X} {f χ : X → ℝ} {k : ℝ≥0}
    (ho : IsOpen U) (hf : localForm U f) (hl : LipschitzWith k χ)
    (hb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hs : tsupport χ ⊆ U) (a Δ : ℝ) (hd : 0 ≤ Δ) :
    localForm univ (fun z => χ z * min Δ (max (f z - a) 0)) ∧
    ∀ᵐ z ∂volume, Real.sqrt (gamma (fun z => χ z * min Δ (max (f z - a) 0)) z) ≤
      (Function.support χ).indicator (fun z => Real.sqrt (gamma f z)) z + Δ * k := by
  obtain ⟨V,hv,hk,hv'⟩ := enlarge (isClosed_tsupport χ).isCompact ho hs
  obtain ⟨η,_,he,hs',h1⟩ := local_cutoff ho hv'
  let g := fun x => η x * f x
  have hg : localForm univ g := localForm_iff.mpr (cut_lift he hs' hf)
  let T := fun s : ℝ => min Δ (max (s-a) 0)
  have ht : LipschitzWith 1 (fun s : ℝ => s-a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq]
  have hT : LipschitzWith 1 T := by
    simpa [T] using (LipschitzWith.const Δ).min (ht.max (LipschitzWith.const 0))
  obtain ⟨hG,hm⟩ := gamma_contraction hT hg
  obtain ⟨c,hc⟩ := lipschitz_lift hl
  obtain ⟨b,hb'⟩ := localForm_lift hG
  obtain ⟨hF,hD⟩ := product_lift hc hb'
  have e : (fun z => χ z * min Δ (max (f z - a) 0)) = (fun z => χ z * (T ∘ g) z) := by
    ext z
    by_cases hz : z ∈ Function.support χ
    · simp [T,g,h1 z (hk (subset_tsupport χ hz))]
    simp [Function.notMem_support.mp hz]
  rw [e]
  refine ⟨localForm_iff.mpr hF,?_⟩
  have hl' : ∀ᵐ z ∂volume, gamma χ z ≤ (k:ℝ)^2 := by
    simpa using (local_lipschitz isOpen_univ hl.lipschitzOnWith).2
  filter_upwards [hD,hm,hl'] with z d m l
  simp only [gamma,Real.sqrt_sq_eq_abs,d]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply add_le_add
  · by_cases hz : z ∈ Function.support χ
    · rw [indicator_of_mem hz,abs_of_nonneg (hb z).1]
      have eg : g =ᵐ[volume.restrict V] f :=
        (ae_restrict_mem hv.measurableSet).mono fun y hy => by simp [g,h1 y hy]
      rw [← slopeD_eq hv (hk (subset_tsupport χ hz)) eg]
      apply (mul_le_of_le_one_left (abs_nonneg _) (hb z).2).trans
      simpa only [gamma,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt m
    simp [Function.notMem_support.mp hz]
  · have H : 0 ≤ (T ∘ g) z := le_min hd (le_max_right _ _)
    rw [abs_of_nonneg H]
    exact mul_le_mul (min_le_left _ _) (by
      simpa only [gamma,Real.sqrt_sq_eq_abs,abs_of_nonneg k.coe_nonneg] using Real.sqrt_le_sqrt l)
      (abs_nonneg _) hd

noncomputable def poincareKernel : PoincareKernel X where
  toGradientKernel := entropyKernel.toGradientKernel
  Fd := localForm univ
  ibpF := by
    intro f hf x t ht
    obtain ⟨a,ha⟩ := localForm_lift hf
    exact ibp_form ha x ht
  ae_convF _ hf := heat_subsequence hf
  test_fn _ _ ho hf _ _ hl hb _ hs := gradient_test ho hf hl hb hs

noncomputable def weightedKernel : WKernel X where
  toBKernel := { entropyKernel, poincareKernel with }
  wc_Fd _ h _ _ := h

end LiYau.Interval
