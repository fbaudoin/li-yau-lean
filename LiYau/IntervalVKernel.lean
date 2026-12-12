import LiYau.IntervalHeatPoisson
import LiYau.IntervalTheoremB

/-! # Variance interpolation for the Neumann heat flow -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

theorem heat_pair_deriv {f : X → ℝ} (hf : Integrable f volume)
    {E : Set X} (hE : MeasurableSet E) {s t : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ y, (∫ x in E, kernel r x y) * heat (t-r) f y ^ 2)
      (∫ y, 2 * cross (fun x => (∫ z in E, kernel s z x) * heat (t-s) f x)
        (heat (t-s) f) y - cross (fun x => ∫ z in E, kernel s z x)
          (fun x => heat (t-s) f x ^ 2) y) s := by
  obtain ⟨A,B,ha,hb,hA⟩ := heat_poisson hs.1 ((integrable_const (1:ℝ)).indicator hE)
  obtain ⟨V,D,hv,hd,hV⟩ := heat_poisson (sub_pos.mpr hs.2) hf
  have he : ⇑(form.j A) =ᵐ[volume] (fun y => ∫ x in E, kernel s x y) := by
    filter_upwards [ha] with y e
    exact e.trans (heat_indicator hE s y)
  exact (set_pair_time hf hE hs).congr_deriv (poisson_pair he hv hb hd hA hV)

noncomputable def vKernel : VKernel X where
  toTKernel := tKernel
  Fd_Floc _ h := h
  P_Fd _ ht _ hm hb _ := heat_form ht hm hb
  P_Floc_L2 _ ht _ hm hb _ := heat_form ht hm hb
  energy_P _ ht _ hm hb _ := heat_energy ht hm hb
  Γb_sq a _ _ hv _ _ := cross_sq a hv
  Γb_mul _ _ ha hv _ _ := cross_mul ha hv
  pair_deriv := by
    rintro f hm ⟨M,hM⟩ _ E hE _ t _ s hs
    have h : MemLp f 2 volume := MemLp.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
    exact heat_pair_deriv (h.integrable (by norm_num)) hE hs
  P_memLp _ ht f _ _ hf := by
    change MemLp f 2 volume at hf
    exact heat_memLp ht (hf.integrable (by norm_num))
  l2_cont0 _ _ _ hf := heat_l2_zero hf
  l2_cont _ _ _ hf _ ht := heat_l2_cont hf ht

/-- The weak Bakry–Émery estimate, with the same constant at every scale. -/
theorem weak_bakry_emery {t M : ℝ} (ht : 0 < t) {f : X → ℝ}
    (hm : Measurable f) (hb : ∀ y, |f y| ≤ M) :
    ∀ᵐ z ∂volume, Real.sqrt (gamma (heat t f) z) ≤
      TKernel.CB (1/2) 1 (thetaA (1/2)) / Real.sqrt 2 / Real.sqrt t * M := by
  have hc : 0 < TKernel.CB (1/2) 1 (thetaA (1/2)) := by
    unfold TKernel.CB
    apply lt_of_lt_of_le _ (le_max_left _ _)
    positivity
  exact vKernel.v_to_wBE (R0 := Real.sqrt t) hc
    (fun _ hs _ _ _ _ hg => theoremB hg hs) ht (Real.sq_sqrt ht.le).ge hm hb
    (HasCompactSupport.of_compactSpace _)

end LiYau.Interval
