import LiYau.IntervalWeakModes
import LiYau.FormStrip

/-! # A common set of times for the interval heat evolution -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {T : ℝ} {u : ℝ → X → ℝ}

/-- Select a class only where a square-integrable representative exists.
No time measurability of this selection is needed. -/
private noncomputable def sliceClass (v : X → ℝ) : H := by
  classical
  exact if h : ∃ w : H, ⇑w =ᵐ[volume] v then h.choose else 0

private lemma slice_eq {w : H} {v : X → ℝ} (h : ⇑w =ᵐ[volume] v) :
    sliceClass v = w := by
  have he : ∃ w : H, ⇑w =ᵐ[volume] v := ⟨w,h⟩
  rw [sliceClass,dite_eq_left he]
  exact Lp.ext (he.choose_spec.trans h.symm)

/-- All pairs in a single full-measure set satisfy the evolution law.
Countability is needed for the windows, not for the pairs of times. -/
theorem weak_slices (hw : form.Weak (Ioo 0 T) univ u) :
    ∃ (S : Set ℝ) (g : ℝ → H), S ⊆ Ioo 0 T ∧
      (∀ᵐ r ∂volume, r ∈ Ioo 0 T → r ∈ S) ∧
      (∀ r ∈ S, ⇑(g r) =ᵐ[volume] u r) ∧
      ∀ s ∈ S, ∀ t ∈ S, s < t → g t = P (t-s) (g s) := by
  let W := {p : ℚ × ℚ // 0 < (p.1:ℝ) ∧ (p.2:ℝ) < T}
  let a := fun i : W => (i.val.1:ℝ)
  let b := fun i : W => (i.val.2:ℝ)
  have cover : ∀ s t : ℝ, 0 < s → t < T → ∃ i : W, a i < s ∧ t < b i := by
    intro s t hs ht
    obtain ⟨l,hl,hl'⟩ := exists_rat_btwn hs
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ht
    exact ⟨⟨(l,r),hl,hr'⟩,hl',hr⟩
  have windows : ∀ i : W, ∃ f, form.Lift u (Icc (a i) (b i)) univ f ∧
      form.Equation (Icc (a i) (b i)) univ f := by
    intro i
    exact hw.2 _ isCompact_Icc ordConnected_Icc
      (fun r hr => ⟨i.property.1.trans_le hr.1,hr.2.trans_lt i.property.2⟩)
      univ isOpen_univ (by rw [closure_univ]; exact isCompact_univ) (subset_univ _)
  choose f hf he using windows
  let S := {r | r ∈ Ioo 0 T ∧ ∀ i : W, r ∈ Ioo (a i) (b i) →
    ⇑(form.j (f i r)) =ᵐ[volume] u r ∧
    Tendsto (fun n => FormData.smoothTime (f i) (FormData.kernel n) r) atTop (𝓝 (f i r))}
  refine ⟨S,fun r => sliceClass (u r),fun _ h => h.1,?_,?_,?_⟩
  · have hh : ∀ᵐ r ∂volume, ∀ i : W, r ∈ Ioo (a i) (b i) →
        ⇑(form.j (f i r)) =ᵐ[volume] u r ∧
        Tendsto (fun n => FormData.smoothTime (f i) (FormData.kernel n) r) atTop (𝓝 (f i r)) := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [(hf i).2,smooth_limit (hf i).1] with r h l
      exact fun hr => ⟨(h (Ioo_subset_Icc_self hr)).mono fun x hx => hx (mem_univ x),l⟩
    exact hh.mono fun _ hr hm => ⟨hm,hr⟩
  · intro r hr
    obtain ⟨i,hi⟩ := cover r r hr.1.1 hr.1.2
    have h := (hr.2 i hi).1
    dsimp only
    rw [slice_eq h]
    exact h
  · intro s hs t ht hst
    obtain ⟨i,ha,hb⟩ := cover s t hs.1.1 ht.1.2
    obtain ⟨es,ls⟩ := hs.2 i ⟨ha,hst.trans hb⟩
    obtain ⟨et,lt⟩ := ht.2 i ⟨ha.trans hst,hb⟩
    dsimp only
    rw [slice_eq es,slice_eq et]
    exact window_evolution (he i) (hf i).1 ha hb hst ls lt

end LiYau.Interval
