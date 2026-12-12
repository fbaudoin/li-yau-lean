import LiYau.IntervalPartCore

/-! # Backward testing for smooth solutions on finite time windows -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {U : Set X} {a b t : ℝ} {φ : F}

lemma ZeroTrace.supported (z : ZeroTrace U φ) : Supported U (form.j φ) := by
  obtain ⟨_,_,e,h⟩ := z
  filter_upwards [e] with x i hx
  exact i.trans (h x hx)

lemma ZeroTrace.orbit (ho : IsOpen U) (z : ZeroTrace U φ) (ht : 0 ≤ t) :
    ∃ v : F, form.j v = (part_subHeat ho).op t (form.j φ) ∧ ZeroTrace U v := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨φ,by simp,z⟩
  obtain ⟨v,e,p,_⟩ := part_regularization ho ht (form.j φ)
  exact ⟨v,e,p⟩

lemma scalar_right_constant {g : ℝ → ℝ} (h : a ≤ b) (c : ContinuousOn g (Icc a b))
    (d : ∀ t ∈ Ico a b, HasDerivWithinAt g 0 (Ici t) t) : g b = g a := by
  have k {p : ℝ → ℝ} (l : ContinuousOn p (Icc a b))
      (m : ∀ t ∈ Ico a b, HasDerivWithinAt p 0 (Ici t) t) : p b ≤ p a :=
    image_le_of_deriv_right_le_deriv_boundary (f' := fun _ => 0) (B := fun _ => p a)
      (B' := fun _ => 0) l m le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun _ _ => le_rfl) ⟨h,le_rfl⟩
  exact le_antisymm (k c d) (neg_le_neg_iff.mp
    (k c.neg fun t ht => by simpa using (d t ht).neg))

lemma part_backward_deriv (ho : IsOpen U) (z : ZeroTrace U φ) (ht : 0 ≤ t)
    {w : ℝ → H} {v : F} {d : H} (e : form.j v = w t) (p : ZeroTrace U v)
    (hd : HasDerivAt w d t)
    (l : ∀ ψ : F, ZeroTrace U ψ → inner ℝ (form.j ψ) d = form.energy ψ v) :
    HasDerivWithinAt (fun r => inner ℝ ((part_subHeat ho).op r (form.j φ)) (w r))
      0 (Ici t) t := by
  let Q := (part_subHeat ho).op
  obtain ⟨ψ,j,hψ⟩ := z.orbit ho ht
  have k : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun s : ℝ => s-t) by fun_prop).tendsto t).mono_left
        (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (show t < s from hs)
  have m := ((part_continuous ho z.supported t (mem_Ici.mpr ht)).mono
    (show Ioi t ⊆ Ici 0 from fun _ i => ht.trans (le_of_lt i))).tendsto
  have n := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE t)
  have D := part_bilinear ho hψ p
  have L := (m.inner (𝕜 := ℝ) n).sub (D.comp k)
  rw [← j,l ψ hψ,sub_self] at L
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  rw [show Ici t \ {t} = Ioi t by ext; simp [lt_iff_le_and_ne]]
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have r : 0 < s-t := sub_pos.mpr hs
  simp only [Function.comp_apply,slope_def_module,real_inner_smul_right,smul_eq_mul,j,e]
  rw [← (part_subHeat ho).op_add r.le ht,sub_add_cancel,inner_sub_left,inner_sub_right]
  ring

theorem smooth_part_representation (ho : IsOpen U) (hab : a ≤ b) {v : ℝ → F}
    (c : Differentiable ℝ v) (z : ∀ t ∈ Icc a b, ZeroTrace U (v t))
    (l : ∀ t ∈ Icc a b, ∀ ψ : F, form.Test U ψ →
      form.mass ψ (deriv v t) + form.energy (v t) ψ = 0) :
    form.j (v b) = (part_subHeat ho).op (b-a) (form.j (v a)) := by
  let w := fun r => form.j (v (b-r))
  have C : Continuous w := form.j.continuous.comp (c.continuous.comp (by fun_prop))
  have e (φ : F) (hφ : ZeroTrace U φ) :
      inner ℝ (form.j φ) (form.j (v b)) =
        inner ℝ (form.j φ) ((part_subHeat ho).op (b-a) (form.j (v a))) := by
    let g := fun r => inner ℝ ((part_subHeat ho).op r (form.j φ)) (w r)
    have cg : ContinuousOn g (Icc 0 (b-a)) :=
      ((part_continuous ho hφ.supported).mono Icc_subset_Ici_self).inner C.continuousOn
    have d (r : ℝ) (hr : r ∈ Ico 0 (b-a)) : HasDerivWithinAt g 0 (Ici r) r := by
      have i : b-r ∈ Icc a b := ⟨by linarith [hr.2],by linarith [hr.1]⟩
      have k : HasDerivAt w (-(form.j (deriv v (b-r)))) r := by
        have j := (c (b-r)).hasDerivAt.scomp r ((hasDerivAt_id' r).const_sub b)
        simpa [Function.comp_def,w] using form.j.hasFDerivAt.comp_hasDerivAt r j
      refine part_backward_deriv ho hφ hr.1 rfl (z _ i) k ?_
      intro ψ hψ
      have p : IsClosed {u : F | form.mass u (deriv v (b-r)) + form.energy (v (b-r)) u = 0} := by
        change IsClosed {u : F | inner ℝ (form.j u) (form.j (deriv v (b-r))) +
          form.energy (v (b-r)) u = 0}
        exact isClosed_eq ((form.j.continuous.inner continuous_const).add
          (form.energy _).continuous) continuous_const
      have q := closure_minimal (fun x hx => l _ i x hx) p (hψ.core ho)
      change inner ℝ (form.j ψ) (form.j (deriv v (b-r))) + form.energy (v (b-r)) ψ = 0 at q
      rw [inner_neg_right,energy_eq,real_inner_comm (grad (v (b-r))) (grad ψ),← energy_eq]
      linarith
    have y := scalar_right_constant (sub_nonneg.mpr hab) cg d
    simp only [g,w,sub_sub_cancel,sub_zero,SubHeat.op_zero,
      (part_subHeat ho).op_symm (sub_nonneg.mpr hab)] at y
    exact y.symm
  obtain ⟨φ,j,hφ⟩ := (z a ⟨le_rfl,hab⟩).orbit ho (sub_nonneg.mpr hab)
  have k := e _ ((z b ⟨hab,le_rfl⟩).sub hφ)
  rw [map_sub,j,← sub_eq_zero,← inner_sub_right,real_inner_self_eq_norm_sq] at k
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp k))

end LiYau.Interval
