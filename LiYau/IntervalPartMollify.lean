import LiYau.IntervalPartDuality
import LiYau.FormApprox

/-! # Representation from the integrated equation with zero trace -/

open MeasureTheory Set Filter Topology
open LiYau.FormData (smoothTime bump)
namespace LiYau.Interval

variable {U : Set X} {a b c d t : ℝ} {f : ℝ → F} {v : ℝ → H}

lemma part_smooth_integrable (hf : MemLp f 2 volume) (n : ℕ) (t : ℝ) :
    Integrable (fun s => FormData.kernel n (t-s) • f s) volume := by
  have hk : HasCompactSupport (FormData.kernel n) := (bump n).hasCompactSupport_normed
  have hη : Continuous (FormData.kernel n) := ((bump n).contDiff_normed (n := 1)).continuous
  have hc : HasCompactSupport (fun s => FormData.kernel n (t-s)) := by
    simp only [sub_eq_add_neg]
    exact hk.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft t))
  exact (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (hη.comp (show Continuous (fun s => t-s) by fun_prop)) hc

lemma part_smooth_trace (ho : IsOpen U) (hf : MemLp f 2 volume)
    (z : ∀ᵐ s ∂volume, s ∈ Icc c d → ZeroTrace U (f s)) (n : ℕ)
    (k : ∀ s, t-s ∈ tsupport (FormData.kernel n) → s ∈ interior (Icc c d)) :
    ZeroTrace U (smoothTime f (FormData.kernel n) t) := by
  let : CompleteSpace ↥(traceSpace U) := (traceSpace_closed ho).completeSpace_coe
  change smoothTime f (FormData.kernel n) t ∈ traceSpace U
  rw [← Submodule.starProjection_eq_self_iff,FormData.smoothTime_eq,
    ← (traceSpace U).starProjection.integral_comp_comm (part_smooth_integrable hf n t)]
  apply integral_congr_ae
  filter_upwards [z] with s h
  apply Submodule.starProjection_eq_self_iff.mpr
  by_cases i : FormData.kernel n (t-s) = 0
  · simp [i]
  exact (traceSpace U).smul_mem _ (h (interior_subset (k s (subset_closure i))))

lemma part_smooth_limit (hf : MemLp f 2 volume)
    (hc : ContinuousOn v (Icc c d)) (e : ∀ᵐ s ∂volume, s ∈ Icc c d → form.j (f s) = v s)
    (ht : t ∈ Ioo c d) :
    Tendsto (fun n => form.j (smoothTime f (FormData.kernel n) t)) atTop (𝓝 (v t)) := by
  let g := (Icc c d).indicator v
  have m : AEStronglyMeasurable g volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc).aestronglyMeasurable
  have l : Tendsto g (𝓝 t) (𝓝 (v t)) := by
    apply (hc.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto.congr'
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (indicator_of_mem hs _).symm
  have p := ContDiffBump.convolution_tendsto_right (μ := volume)
    (φ := bump) (g := fun _ => g) FormData.radius_limit (Eventually.of_forall fun _ => m)
    (l.comp tendsto_snd) (tendsto_const_nhds (x := t))
  apply p.congr'
  filter_upwards [FormData.radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ht.1)),
    FormData.radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ht.2))] with n i j
  rw [FormData.smoothTime_eq,← form.j.integral_comp_comm (part_smooth_integrable hf n t)]
  rw [← convolution_flip]
  change (∫ s, FormData.kernel n (t-s) • g s) = _
  apply integral_congr_ae
  filter_upwards [e] with s h
  rw [map_smul]
  by_cases k : FormData.kernel n (t-s) = 0
  · simp [k]
  have r : t-s ∈ tsupport (FormData.kernel n) := subset_closure k
  rw [FormData.kernel,ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,
    Real.dist_eq,sub_zero,abs_le] at r
  have hs : s ∈ Icc c d := ⟨by linarith [r.2],by linarith [r.1]⟩
  rw [h hs,show g s = v s from indicator_of_mem hs _]

theorem part_smooth_orbit (ho : IsOpen U) (hf : MemLp f 2 volume)
    (he : form.Equation (Icc c d) U f) (z : ∀ᵐ s ∂volume, s ∈ Icc c d → ZeroTrace U (f s))
    (ha : c < a) (hab : a ≤ b) (hb : b < d) :
    ∀ᶠ n in atTop, form.j (smoothTime f (FormData.kernel n) b) =
      (part_subHeat ho).op (b-a) (form.j (smoothTime f (FormData.kernel n) a)) := by
  filter_upwards [FormData.radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    FormData.radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n i j
  have k (t : ℝ) (ht : t ∈ Icc a b) (s : ℝ) (hs : t-s ∈ tsupport (FormData.kernel n)) :
      s ∈ interior (Icc c d) := by
    rw [FormData.kernel,ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,
      Real.dist_eq,sub_zero,abs_le] at hs
    rw [interior_Icc]
    exact ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  have hk : HasCompactSupport (FormData.kernel n) := (bump n).hasCompactSupport_normed
  exact smooth_part_representation ho hab
    ((FormData.smoothTime_smooth hf hk (bump n).contDiff_normed).differentiable (by simp))
    (fun t ht => part_smooth_trace ho hf z n (k t ht))
    (fun t ht _ h => he.slice hf hk (bump n).contDiff_normed (k t ht) h)

theorem part_equation_representation (ho : IsOpen U) (hf : MemLp f 2 volume)
    (he : form.Equation (Icc c d) U f) (z : ∀ᵐ s ∂volume, s ∈ Icc c d → ZeroTrace U (f s))
    (hc : ContinuousOn v (Icc c d)) (e : ∀ᵐ s ∂volume, s ∈ Icc c d → form.j (f s) = v s)
    (ha : c < a) (hab : a ≤ b) (hb : b < d) :
    v b = (part_subHeat ho).op (b-a) (v a) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (part_smooth_limit hf hc e (show b ∈ Ioo c d from ⟨ha.trans_le hab,hb⟩))
    (((part_subHeat ho).op (b-a)).continuous.tendsto _ |>.comp
      (part_smooth_limit hf hc e (show a ∈ Ioo c d from ⟨ha,hab.trans_lt hb⟩)))
  exact part_smooth_orbit ho hf he z ha hab hb

end LiYau.Interval
