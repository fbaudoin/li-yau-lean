import LiYau.IntervalPartCoercive
import LiYau.IntervalPartUnique

/-! # Uniform exponential decay on proper open sets -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {U : Set X} {v : ℝ → H} {a : H} {t : ℝ}

/-- Coercivity uses a single point of the complement. This rate is uniform
over all proper open sets and is not asserted to be optimal. -/
theorem PartFlow.decay (p : PartFlow U v) (hp : U ≠ univ) (ht : 0 ≤ t) :
    ‖v t‖ ≤ exp (-t) * ‖v 0‖ := by
  let g := fun s => exp (2*s) * ‖v s‖^2
  have c : ContinuousOn g (Ici 0) :=
    (show Continuous (fun s : ℝ => exp (2*s)) by fun_prop).continuousOn.mul (p.cont.norm.pow 2)
  have d (r : ℝ) : ∃ k : ℝ, 0 < r → HasDerivWithinAt g k (Ici r) r ∧ k ≤ 0 := by
    by_cases h : 0 < r
    · obtain ⟨b,e,z,l⟩ := p.dissipation h
      have m := z.coercive hp
      rw [e] at m
      have j : HasDerivAt (fun s : ℝ => exp (2*s)) (exp (2*r)*2) r := by
        simpa using (((hasDerivAt_id' r).const_mul 2).exp)
      refine ⟨_,fun _ => ⟨j.hasDerivWithinAt.mul l,?_⟩⟩
      nlinarith [mul_le_mul_of_nonneg_left m (exp_pos (2*r)).le]
    exact ⟨0,fun j => (h j).elim⟩
  choose D hd using d
  have w : g t ≤ g 0 := by
    rcases ht.eq_or_lt with rfl|ht
    · exact le_rfl
    apply ge_of_tendsto ((c 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self))
    filter_upwards [Ioc_mem_nhdsGT ht] with s h
    exact image_le_of_deriv_right_le_deriv_boundary (f' := D) (B := fun _ => g s)
      (B' := fun _ => 0) (c.mono (show Icc s t ⊆ Ici 0 from fun _ k => h.1.le.trans k.1))
      (fun r hr => (hd r (h.1.trans_le hr.1)).1) le_rfl continuousOn_const
      (fun r _ => hasDerivWithinAt_const _ _ _) (fun r hr => (hd r (h.1.trans_le hr.1)).2)
      ⟨h.2,le_rfl⟩
  simp only [g,exp_zero,one_mul,two_mul,exp_add] at w
  rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith

theorem part_exp_decay (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) (ht : 0 ≤ t) :
    ‖(part_subHeat ho).op t a‖ ≤ exp (-t) * ‖a‖ := by
  simpa only [SubHeat.op_zero] using (part_flow ho ha).decay hp ht

lemma part_integrable (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) :
    IntegrableOn (fun t => (part_subHeat ho).op t a) (Ioi 0) volume := by
  refine ((integrableOn_exp_neg_Ioi 0).integrable.mul_const ‖a‖).mono'
    (((part_continuous ho ha).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact part_exp_decay ho hp ha (le_of_lt ht)

end LiYau.Interval
