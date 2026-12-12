import LiYau.IntervalPartMollify
import LiYau.FormStrong

/-! # Removing the continuity assumption by convergence in the form norm -/

open MeasureTheory Set Filter Topology
open LiYau.FormData (smoothTime)
namespace LiYau.Interval

variable {U : Set X} {c d : ℝ} {f : ℝ → F}

theorem part_smooth_subsequence (hf : MemLp f 2 volume) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ t ∂volume,
      Tendsto (fun n => smoothTime f (FormData.kernel (p n)) t) atTop (𝓝 (f t)) := by
  let e := fun n t => ‖smoothTime f (FormData.kernel n) t - f t‖^2
  have ht : Tendsto (fun n => eLpNorm (e n - (0 : ℝ → ℝ)) 1 volume) atTop (𝓝 0) := by
    have l := ENNReal.tendsto_ofReal (FormData.smoothTime_L2 hf)
    rw [ENNReal.ofReal_zero] at l
    apply l.congr
    intro n
    have i := (FormData.smoothTime_error hf n).1
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm i.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr_ae (ae_of_all _ fun _ => (Real.eNorm_of_nonneg (sq_nonneg _)).symm)
  obtain ⟨p,hp,l⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht).exists_seq_tendsto_ae
  refine ⟨p,hp,?_⟩
  filter_upwards [l] with t h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds
    (show (0 : ℝ → ℝ) t < ε^2 from sq_pos_of_pos he))] with i hi
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) he.le).mp hi

lemma good_time {P : ℝ → Prop} (h : ∀ᵐ t ∂volume, P t) (l : c < d) :
    ∃ s ∈ Ioo c d, P s := by
  by_contra! k
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr l)).ne'
    (measure_mono_null (fun s hs => k s hs) (ae_iff.mp h))

/-- A continuous version for the integrated equation on a single time window.
The exceptional times are chosen once, independently of both endpoints. -/
theorem part_equation_version (ho : IsOpen U) (hf : MemLp f 2 volume)
    (he : form.Equation (Icc c d) U f) (z : ∀ᵐ s ∂volume, s ∈ Icc c d → ZeroTrace U (f s)) :
    ∃ v : ℝ → H, ContinuousOn v (Ioo c d) ∧
      (∀ᵐ t ∂volume, t ∈ Ioo c d → v t = form.j (f t)) ∧
      ∀ a b, c < a → a ≤ b → b < d → v b = (part_subHeat ho).op (b-a) (v a) := by
  obtain ⟨p,hp,l⟩ := part_smooth_subsequence hf
  let A := fun t n => form.j (smoothTime f (FormData.kernel (p n)) t)
  have L : ∀ᵐ t ∂volume, Tendsto (A t) atTop (𝓝 (form.j (f t))) ∧
      (t ∈ Icc c d → ZeroTrace U (f t)) := by
    filter_upwards [l,z] with t i j
    exact ⟨(form.j.continuous.tendsto _).comp i,j⟩
  have E (a b : ℝ) (ha : c < a) (hab : a ≤ b) (hb : b < d) :
      A b =ᶠ[atTop] fun n => (part_subHeat ho).op (b-a) (A a n) :=
    hp.tendsto_atTop.eventually (part_smooth_orbit ho hf he z ha hab hb)
  have K (b : ℝ) : ∃ w : H, b ∈ Ioo c d → Tendsto (A b) atTop (𝓝 w) := by
    by_cases h : b ∈ Ioo c d
    · obtain ⟨a,ha,k,_⟩ := good_time L h.1
      exact ⟨_,fun _ => ((((part_subHeat ho).op (b-a)).continuous.tendsto _).comp k).congr'
        (E a b ha.1 ha.2.le h.2).symm⟩
    exact ⟨0,fun j => (h j).elim⟩
  choose v hv using K
  have B (a b : ℝ) (ha : c < a) (hab : a ≤ b) (hb : b < d) :
      v b = (part_subHeat ho).op (b-a) (v a) :=
    tendsto_nhds_unique_of_eventuallyEq (hv b ⟨ha.trans_le hab,hb⟩)
      ((((part_subHeat ho).op (b-a)).continuous.tendsto _).comp (hv a ⟨ha,hab.trans_lt hb⟩))
      (E a b ha hab hb)
  refine ⟨v,?_,?_,B⟩
  · intro b hb
    obtain ⟨a,ha,k,m⟩ := good_time L hb.1
    have w := tendsto_nhds_unique (hv a ⟨ha.1,ha.2.trans hb.2⟩) k
    have p' : Supported U (v a) := w.symm ▸ (m ⟨ha.1.le,ha.2.le.trans hb.2.le⟩).supported
    apply ContinuousAt.continuousWithinAt
    apply (((part_continuous ho p').continuousAt (Ici_mem_nhds (sub_pos.mpr ha.2))).comp (f := fun s : ℝ => s-a)
      (show ContinuousAt (fun s : ℝ => s-a) b by fun_prop)).congr
    filter_upwards [Ioo_mem_nhds ha.2 hb.2] with t ht
    exact (B a t ha.1 ht.1.le ht.2).symm
  filter_upwards [L] with t h ht
  exact tendsto_nhds_unique (hv t ht) h.1

end LiYau.Interval
