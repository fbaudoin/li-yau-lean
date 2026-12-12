import LiYau.IntervalPEKernel

/-! # Strong form convergence of heat approximations in the generator domain -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {f g : X → ℝ}

lemma P_rep {v : H} (e : ⇑v =ᵐ[volume] f) {t : ℝ} (ht : 0 < t) :
    ⇑(P t v) =ᵐ[volume] heat t f :=
  (P_ae ht v).mono fun x h => h.trans (integral_congr_ae
    (e.mono fun y j => congrArg (kernel t x y * ·) j))

theorem generator.approx (p : generator f g) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => gamma (heat (s n) f) x) atTop (𝓝 (gamma f x)) := by
  obtain ⟨s,_,hs,ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  choose a b ha hb hp using fun n => p.heat_map (hs n)
  obtain ⟨u,v,hu,hv,h⟩ := p
  have e : (fun n => form.j (a n)) = fun n => P (s n) (form.j u) := by
    funext n
    exact Lp.ext ((ha n).trans (P_rep hu (hs n)).symm)
  have d : b = fun n => P (s n) v := by
    funext n
    exact Lp.ext ((hb n).trans (P_rep hv (hs n)).symm)
  have l := poisson_tendsto h hp (by rw [e]; exact (P_strong _).comp ht)
    (by rw [d]; exact (P_strong _).comp ht)
  obtain ⟨r,hr,he⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((grad.continuous.tendsto u).comp l)).exists_seq_tendsto_ae
  refine ⟨s ∘ r,fun _ => hs _,(ht.mono_right nhdsWithin_le_nhds).comp hr.tendsto_atTop,?_⟩
  filter_upwards [he,slopeD_form hu,ae_all_iff.mpr (fun n => slopeD_form (ha n))] with x i j k
  simp only [gamma,j,Function.comp_apply,k]
  exact i.pow 2

end LiYau.Interval
