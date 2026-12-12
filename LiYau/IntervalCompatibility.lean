import LiYau.IntervalClass

/-! # Local representatives and global measurability

A class accepting all local regular solutions cannot require arbitrary
extensions of every spatial slice to be Borel on the full interval.
This is already visible on the empty open set.
-/

open MeasureTheory Set Filter Topology Cardinal MeasurableSpace

namespace LiYau.Interval

lemma exists_nonborel : ∃ f : X → ℝ, ¬ Measurable f := by
  by_contra! h
  have H (s : Set X) : MeasurableSet s := by
    classical
    have e : s = (s.indicator (fun _ => (1:ℝ))) ⁻¹' ({1} : Set ℝ) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [e]
    exact h _ (measurableSet_singleton _)
  have hc := cardinal_measurableSet_le_continuum
    ((le_aleph0_iff_set_countable.mpr (countable_countableGeneratingSet (α := X))).trans
      aleph0_lt_continuum.le)
  rw [generateFrom_countableGeneratingSet,show {s : Set X | MeasurableSet s} = Set.univ
    from eq_univ_of_forall H,mk_univ,mk_set] at hc
  have e : Cardinal.mk X = Cardinal.continuum := mk_unitInterval
  rw [e] at hc
  exact (cantor _).not_ge hc

lemma regular_empty (f : X → ℝ) :
    form.RegularOn ∅ ∅ (fun _ => f) (fun _ => f) := by
  refine ⟨⟨by simp,?_⟩,⟨fun _ _ => f,rfl,rfl,by simp⟩,?_⟩
  · intro J _ _ hj V _ _ _
    have e := eq_empty_of_subset_empty hj
    subst J
    refine ⟨fun _ => 0,⟨MemLp.zero,by simp⟩,?_⟩
    intro ζ _ _ φ _
    simp
  · intro χ L _ _ _
    exact ⟨fun _ => 0,contDiffOn_const,by simp⟩

/-- This rules out a simultaneous instantiation of the original two
interfaces. It does not rule out a class restricted to Borel extensions. -/
theorem incompatible_global_measurability (S : SolClass X) (h : form.AcceptsRegular S) :
    ¬ (∀ U f g, S.Poisson U f g → Measurable f ∧ Measurable g) := by
  intro hm
  obtain ⟨f,hf⟩ := exists_nonborel
  have hs := h isOpen_empty isOpen_empty (regular_empty f) ∅ (empty_subset _)
  have hp := S.slice hs 0 ∅ isOpen_empty (by simp)
  exact hf (hm _ _ _ hp).1

theorem no_link_accepts_regular (G : LinkKernel X) : ¬ form.AcceptsRegular G.S :=
  fun h => incompatible_global_measurability G.S h G.Poisson_meas

end LiYau.Interval
