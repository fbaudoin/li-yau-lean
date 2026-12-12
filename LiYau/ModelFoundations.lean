import LiYau.ModelLink

/-! # Applications of the direct form theorems with all model hypotheses discharged -/

open MeasureTheory Set Metric Filter Topology

namespace LiYau.Model

lemma ly_one {Λ : ℝ} (h : 0 ≤ Λ) : localKernel.LY 1 Λ 1 := by
  intro t ht x
  refine ⟨trivial,ae_of_all _ fun _ => ?_⟩
  change (0:ℝ) ≤ 1 * (0 / 1) + Λ + 1 / t
  simpa using add_nonneg h (one_div_nonneg.mpr ht.le)

set_option maxHeartbeats 800000 in
/-- Both form characterizations at the same arbitrary finite scale. -/
theorem local_foundations_one {R : ℝ} (hr : 0 < R) :
    (∃ r C E : ℝ, 0 < r ∧ r ≤ R ∧ 1 ≤ C ∧ 1 ≤ E ∧
      D1.WeakPHI r C ∧ localClass.PE r E) ∧
    (∃ C δ : ℝ, 0 < C ∧ 1 ≤ δ ∧ localKernel.FormLocLY D1 R C δ) := by
  have h : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ localKernel.LY A (A / R ^ 2) δ :=
    ⟨1,1,one_pos,one_pos,ly_one (by positivity)⟩
  constructor
  · apply (localKernel.localChar_i_iff_a_form compatible_one dirichlet_one
      accepts_regular_one poisson_one hr ?_).mp h
    intro s z r v vt hpos hv
    obtain ⟨I,U,hi,hu,hs,hreg⟩ := regular_one s z r v vt hpos hv
    exact ⟨I,U,hi,hu,hs,hreg.1⟩
  exact (localKernel.localChar_i_iff_c_form compatible_one dirichlet_one regular_one
    accepts_regular_one poisson_one hr).mp h

/-- An arbitrary a.e. positive integrated solution on the infinite strip
agrees a.e. with a single strictly positive constant. -/
theorem positive_constant_one {u : ℝ → Unit → ℝ}
    (hw : D1.Weak (Ioi 0) univ u)
    (hp : FormData.Positive (Measure.dirac ()) (Ioi 0 ×ˢ univ) u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ q ∂((volume : Measure ℝ).prod (Measure.dirac ())).restrict
      (Ioi 0 ×ˢ univ), u q.1 q.2 = c := by
  obtain ⟨v,_,he,_,hv,⟨ν,_,_,hν⟩,_⟩ := localKernel.weak_foundations_forever
    one_pos le_rfl one_pos (ly_one (Λ := 0) le_rfl) compatible_one dirichlet_one
    accepts_regular_one poisson_one hw hp
  refine ⟨v 1 (),hv 1 (show (0:ℝ) < 1 from one_pos) (),?_⟩
  filter_upwards [he,ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q h hq
  exact h.trans (((hν q.1 hq.1 q.2).2).trans (hν 1 (show (0:ℝ) < 1 from one_pos) ()).2.symm)

end LiYau.Model
