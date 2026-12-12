import LiYau.IntervalPartFlow

/-! # Energy dissipation and uniqueness of part flows -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {v w : ℝ → H} {t : ℝ}

lemma PartFlow.sub (h : PartFlow U v) (k : PartFlow U w) : PartFlow U (v-w) := by
  refine ⟨h.cont.sub k.cont,?_,?_⟩
  · intro t ht
    have d := ((h.small t ht).add (k.small t ht)).const_mul 2
    rw [add_zero,mul_zero] at d
    apply squeeze_zero' _ _ d
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg (sq_nonneg _) (le_of_lt hr)
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm,← add_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (le_of_lt hr)
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    nlinarith [sq_nonneg (‖v (t+r) - v t‖ - ‖w (t+r) - w t‖)]
  intro t ht
  obtain ⟨a,e,z,d⟩ := h.equation t ht
  obtain ⟨b,l,p,m⟩ := k.equation t ht
  refine ⟨a-b,by rw [map_sub,e,l,Pi.sub_apply],z.sub p,fun c hc => ?_⟩
  have E : form.energy (a-b) c = form.energy a c - form.energy b c := by
    rw [energy_eq,energy_eq,energy_eq,map_sub,inner_sub_left]
  rw [E]
  apply ((d c hc).sub (m c hc)).congr
  intro r
  simp only [Pi.sub_apply]
  rw [← sub_div,← inner_sub_left,sub_sub_sub_comm (v t) (w t)]

lemma PartFlow.dissipation (h : PartFlow U v) (ht : 0 < t) :
    ∃ a : F, form.j a = v t ∧ ZeroTrace U a ∧
      HasDerivWithinAt (fun s => ‖v s‖^2) (-(2 * form.energy a a)) (Ici t) t := by
  obtain ⟨a,e,z,d⟩ := h.equation t ht
  refine ⟨a,e,z,hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  rw [show Ici t \ {t} = Ioi t by ext; simp [lt_iff_le_and_ne]]
  have l := (h.small t ht).sub ((d a z).const_mul 2)
  rw [zero_sub,e] at l
  have k : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun s : ℝ => s-t) by fun_prop).tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (show t < s from hs)
  apply (l.comp k).congr
  intro s
  simp only [Function.comp_apply,add_sub_cancel,slope_def_field,norm_sub_sq_real,
    inner_sub_left,real_inner_self_eq_norm_sq]
  ring

theorem PartFlow.contract (h : PartFlow U v) (ht : 0 ≤ t) : ‖v t‖ ≤ ‖v 0‖ := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  have d (r : ℝ) : ∃ c : ℝ, 0 < r →
      HasDerivWithinAt (fun s => ‖v s‖^2) c (Ici r) r ∧ c ≤ 0 := by
    by_cases hr : 0 < r
    · obtain ⟨a,_,_,e⟩ := h.dissipation hr
      exact ⟨_,fun _ => ⟨e,by rw [energy_self]; exact neg_nonpos.mpr (by positivity)⟩⟩
    exact ⟨0,fun l => False.elim (hr l)⟩
  choose D hd using d
  have b (s : ℝ) (hs : 0 < s) (hst : s ≤ t) : ‖v t‖^2 ≤ ‖v s‖^2 := by
    have l : Icc s t ⊆ Ici 0 := fun _ h => hs.le.trans h.1
    exact image_le_of_deriv_right_le_deriv_boundary (f' := D) (B := fun _ => ‖v s‖^2)
      (B' := fun _ => 0) ((h.cont.mono l).norm.pow 2)
      (fun r hr => (hd r (hs.trans_le hr.1)).1) le_rfl continuousOn_const
      (fun r _ => hasDerivWithinAt_const _ _ _) (fun r hr => (hd r (hs.trans_le hr.1)).2)
      ⟨hst,le_rfl⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply ge_of_tendsto (((h.cont 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)).norm.pow 2)
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  exact b s hs.1 hs.2

theorem PartFlow.unique (h : PartFlow U v) (k : PartFlow U w) (e : v 0 = w 0) :
    EqOn v w (Ici 0) := by
  intro t ht
  have d := (h.sub k).contract ht
  simp only [Pi.sub_apply,e,sub_self,norm_zero] at d
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm d (norm_nonneg _)))

theorem part_representation (ho : IsOpen U) (h : PartFlow U v) (hs : Supported U (v 0)) :
    EqOn v (fun t => (part_subHeat ho).op t (v 0)) (Ici 0) :=
  h.unique (part_flow ho hs) ((part_subHeat ho).op_zero _).symm

end LiYau.Interval
