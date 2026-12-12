import LiYau.FormPointOrbit
import LiYau.FormStrip

/-! # Finite initial measures on compact spaces from the weak form equation -/
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] {μ : Measure X} [μ.IsOpenPosMeasure] [SFinite μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}
namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)

variable {I : Set ℝ} {u : ℝ → X → ℝ}

open InitialTrace

include K in
/-- On a compact space there is no tail condition in the trace argument.
Only the form, its kernel and positivity of the weak solution are used. -/
theorem compact_representation (hi : IsOpen I) (hc : OrdConnected I)
    (hi0 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t ∧ t/2 ∈ I)
    (hw : D.Weak I univ u) (hu : Positive μ (I ×ˢ univ) u) :
    ∃ ν : Measure X, ν.Regular ∧ IsFiniteMeasure ν ∧ ν ≠ 0 ∧
      ∃ w : ℝ → X → ℝ, ContinuousOn (fun q : ℝ × X => w q.1 q.2) (I ×ˢ univ) ∧
        (∀ᵐ t ∂volume, t ∈ I → w t =ᵐ[μ] u t) ∧
        ∀ t ∈ I, ∀ x, 0 < w t x ∧ Integrable (p t x) ν ∧ w t x = ∫ y, p t x y ∂ν := by
  obtain ⟨v,hv⟩ := h.compact_orbit hi hc hw
  let w := K.version v
  have pos (t : ℝ) (ht : t ∈ I) (x : X) : 0 < w t x := K.version_pos hv hi hp hu ht x
  have c (t : ℝ) (ht : t ∈ I) (x : X) : Continuous (p t x) :=
    (K.spatial t (hp t ht).1).comp (continuous_const.prodMk continuous_id)
  let L := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl : L.toFilter ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have m : ∀ᶠ s in L.toFilter, Measurable (w s) ∧ ∀ z, 0 ≤ w s z := by
    filter_upwards [hi0.filter_mono hl] with s hs
    have e : Continuous (w s) := continuous_const.inner (K.row_continuous (half_pos (hp _ hs).1))
    exact ⟨e.measurable,fun z => (pos s hs z).le⟩
  obtain ⟨a,ha⟩ := hi0.exists
  let o := Classical.arbitrary X
  obtain ⟨i,l⟩ := K.version_moments hv hi hi0 hp ha o
  have b := (l.eventually (gt_mem_nhds (show w a o < w a o + 1 by linarith))).mono
    (fun _ e => le_of_lt e)
  obtain ⟨ν,hν,htr⟩ := extract L (c a ha o) (K.pos a (hp _ ha).1 o) m
    (i.filter_mono hl) (b.filter_mono hl)
  have e (t : ℝ) (ht : t ∈ I) (x : X) : w t x = ∫ y, p t x y ∂ν := by
    let f : C_c(X,ℝ) := ⟨⟨p t x,c t ht x⟩,HasCompactSupport.of_compactSpace _⟩
    exact tendsto_nhds_unique ((K.version_moments hv hi hi0 hp ht x).2.mono_left hl)
      (htr f).2
  have ne : ν ≠ 0 := by
    intro z
    have j := e a ha o
    rw [z,integral_zero_measure] at j
    exact (pos a ha o).ne' j
  refine ⟨ν,hν,inferInstance,ne,w,K.version_continuous hv hi hp,K.version_agrees hv hp,?_⟩
  intro t ht x
  exact ⟨pos t ht x,Integrable.of_integral_ne_zero ((e t ht x).symm ▸ (pos t ht x).ne'),e t ht x⟩


include K in
theorem compact_positive_strip {T : ℝ} (hT : 0 < T) (hu : D.PositiveWeak T u) :
    ∃ ν : Measure X, ν.Regular ∧ IsFiniteMeasure ν ∧ ν ≠ 0 ∧
      (∀ᵐ t ∂volume, t ∈ Ioo 0 T → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, 0 < ∫ y, p t x y ∂ν) ∧
      ContinuousOn (fun q : ℝ × X => ∫ y, p q.1 q.2 y ∂ν) (Ioo 0 T ×ˢ univ) := by
  have a : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 T := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds]
      with s hs hst
    exact ⟨hs,hst⟩
  obtain ⟨ν,r,i,n,w,c,e,b⟩ := K.compact_representation isOpen_Ioo ordConnected_Ioo a
    (fun t ht => ⟨ht.1,half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩) hu.1 hu.2
  refine ⟨ν,r,i,n,?_,fun t ht x => (b t ht x).1.trans_eq (b t ht x).2.2,?_⟩
  · filter_upwards [e] with t he ht
    exact (he ht).symm.trans (Eventually.of_forall fun x => (b t ht x).2.2)
  exact c.congr fun q hq => (b q.1 hq.1 q.2).2.2.symm

include K in
theorem compact_positive_forever (hw : D.Weak (Ioi 0) univ u)
    (hu : Positive μ (Ioi 0 ×ˢ univ) u) :
    ∃ ν : Measure X, ν.Regular ∧ IsFiniteMeasure ν ∧ ν ≠ 0 ∧
      (∀ᵐ t ∂volume, 0 < t → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν) ∧
      (∀ t > 0, ∀ x, 0 < ∫ y, p t x y ∂ν) ∧
      ContinuousOn (fun q : ℝ × X => ∫ y, p q.1 q.2 y ∂ν) (Ioi 0 ×ˢ univ) := by
  obtain ⟨ν,r,i,n,w,c,e,b⟩ := K.compact_representation (I := Ioi 0) isOpen_Ioi ordConnected_Ioi
    self_mem_nhdsWithin (fun t ht => ⟨ht,half_pos (show 0 < t from ht)⟩) hw hu
  refine ⟨ν,r,i,n,?_,fun t ht x => (b t ht x).1.trans_eq (b t ht x).2.2,?_⟩
  · filter_upwards [e] with t he ht
    exact (he ht).symm.trans (Eventually.of_forall fun x => (b t ht x).2.2)
  exact c.congr fun q hq => (b q.1 hq.1 q.2).2.2.symm

end Kernel
end
end LiYau.FormData.IsDirichlet
