import LiYau.IntervalPartWeak

/-! # Jointly continuous representatives and pointwise representation -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {I : Set ℝ} {u : ℝ → X → ℝ} {v : ℝ → H} {t : ℝ}

lemma earlier_part_time (hi : IsOpen I) (ht : t ∈ I) : ∃ s ∈ I, s < t := by
  obtain ⟨c,d,h,k,l⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds ht)
  rw [← mem_interior_iff_mem_nhds,interior_Icc] at k
  exact ⟨c,l (left_mem_Icc.mpr (h.1.trans h.2)),k.1⟩

lemma PartVersion.slice (p : PartVersion I U u v) (ho : IsOpen U) (hi : IsOpen I)
    (ht : t ∈ I) : ∃ a : F, form.j a = v t ∧ ZeroTrace U a := by
  obtain ⟨s,hs,h⟩ := earlier_part_time hi ht
  obtain ⟨a,e,z,_⟩ := part_regularization ho (sub_pos.mpr h) (v s)
  exact ⟨a,e.trans (p.orbit s hs t ht h.le ho).symm,z⟩

theorem PartVersion.continuous_rep (p : PartVersion I U u v) (ho : IsOpen U) (hi : IsOpen I) :
    ∃ w : ℝ → X → ℝ, ContinuousOn (Function.uncurry w) (I ×ˢ univ) ∧
      (∀ t ∈ I, ⇑(v t) =ᵐ[volume] w t ∧ ∀ x ∉ U, w t x = 0) ∧
      ∀ a ∈ I, ∀ b ∈ I, a < b → w b = act (partKernel U (b-a)) (v a) := by
  have B (t : ℝ) : ∃ g : X → ℝ, t ∈ I → Continuous g ∧ ⇑(v t) =ᵐ[volume] g ∧
      ∀ x ∉ U, g x = 0 := by
    by_cases h : t ∈ I
    · obtain ⟨a,e,g,c,l,z⟩ := p.slice ho hi h
      rw [e] at l
      exact ⟨g,fun _ => ⟨c,l,z⟩⟩
    exact ⟨0,fun j => (h j).elim⟩
  choose w k using B
  have m (a : ℝ) (ha : a ∈ I) (b : ℝ) (hb : b ∈ I) (h : a < b) :
      w b = act (partKernel U (b-a)) (v a) := by
    have e := (k b hb).2.1
    rw [p.orbit a ha b hb h.le ho] at e
    have j := e.symm.trans ((part_subHeat ho).op_ae (sub_pos.mpr h) (v a))
    exact funext fun x => Measure.eqOn_of_ae_eq (by simpa using j)
      (k b hb).1.continuousOn (part_action_continuous ho (sub_pos.mpr h) _).continuousOn
      (by simp) (mem_univ x)
  refine ⟨w,?_,fun t ht => (k t ht).2,m⟩
  rintro ⟨t,x⟩ ⟨ht,_⟩
  obtain ⟨s,hs,h⟩ := earlier_part_time hi ht
  let δ := t-s
  have hd : 0 < δ := sub_pos.mpr h
  let r := fun q : ℝ × X => q.1 - δ
  have cr : Continuous r := continuous_fst.sub continuous_const
  have j : r (t,x) ∈ I := by simpa [r,δ] using hs
  have c := (p.cont.continuousAt (hi.mem_nhds j)).comp (f := r) cr.continuousAt
  apply ContinuousAt.continuousWithinAt
  apply (((part_row_map ho hd).comp continuous_snd).continuousAt.inner (𝕜 := ℝ) c).congr
  filter_upwards [cr.continuousAt.eventually (hi.mem_nhds j),
    (continuous_fst.continuousAt (x := (t,x))).eventually (hi.mem_nhds ht)] with q i l
  have d : r q < q.1 := sub_lt_self _ hd
  have a := m (r q) i q.1 l d
  rw [show q.1 - r q = δ by unfold r; ring] at a
  exact (part_row_pair ho hd q.2 (v (r q))).trans (congrFun a q.2).symm

/-- All assertions about the chosen representative are pointwise. Only the
agreement with the input uses exceptional time and space sets. -/
theorem part_weak_representation (ho : IsOpen U) (hi : IsOpen I) (hc : OrdConnected I)
    (h : form.Weak I U u) (z : PartTrace I U u) :
    ∃ w : ℝ → X → ℝ, ContinuousOn (Function.uncurry w) (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ x ∉ U, w t x = 0) ∧
      (∀ᵐ t ∂volume, t ∈ I → w t =ᵐ[volume] U.indicator (u t)) ∧
      ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ x, w b x = ∫ y in U, partKernel U (b-a) x y * w a y := by
  obtain ⟨v,p⟩ := part_weak_version ho hi hc h z
  obtain ⟨w,c,e,k⟩ := p.continuous_rep ho hi
  refine ⟨w,c,fun t ht => (e t ht).2,?_,?_⟩
  · filter_upwards [p.agrees] with t i ht
    exact (e t ht).1.symm.trans (i ht)
  intro a ha b hb l x
  rw [k a ha b hb l,act_congr (e a ha).1]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [(e a ha).2 y hy,mul_zero]

end LiYau.Interval
