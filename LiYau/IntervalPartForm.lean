import LiYau.IntervalTraceApprox

/-! # Exact identification of the part form through heat differences -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {a b : F} {u : H} {C : ℝ}

theorem part_loss_limit (ho : IsOpen U) (z : ZeroTrace U a) :
    Tendsto (fun t => (part_subHeat ho).loss t (form.j a) / t) (𝓝[>] 0)
      (𝓝 (form.energy a a)) := by
  let h := part_subHeat ho
  obtain ⟨v,e,hv⟩ := z.abs
  have d : Tendsto (fun t => (h.loss t (form.j a) - neumann_subHeat.loss t (form.j a))/t)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have l := (neumann_loss_limit v).const_sub (form.energy v v)
    rw [sub_self] at l
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ l
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    have k := h.loss_error hp (form.j a)
    rw [← e] at k
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
    apply (div_le_div_of_nonneg_right k hp.le).trans
    rw [sub_div]
    exact sub_le_sub (by rw [div_le_iff₀ hp,mul_comm]; exact hv.bounded ho t hp) le_rfl
  simpa only [sub_div,sub_add_cancel,zero_add] using d.add (neumann_loss_limit a)

/-- Bounded differences detect the full part domain and the exact energy,
including the zero trace condition on null boundary sets. -/
theorem part_loss_iff (ho : IsOpen U) :
    (part_subHeat ho).BoundedLoss u C ↔
      ∃ a : F, form.j a = u ∧ ZeroTrace U a ∧ form.energy a a ≤ C := by
  constructor
  · intro l
    obtain ⟨a,rfl,z,_⟩ := form_of_part_loss ho l
    refine ⟨a,rfl,z,le_of_tendsto (part_loss_limit ho z) ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [div_le_iff₀ (show 0 < t from ht),mul_comm]
    exact l t ht
  rintro ⟨a,rfl,z,d⟩ t ht
  exact (z.bounded ho t ht).trans (mul_le_mul_of_nonneg_left d ht.le)

/-- Finite right limits characterize the part form, with no prescribed bound. -/
theorem part_form_iff (ho : IsOpen U) :
    Tendsto (fun t => (part_subHeat ho).loss t u / t) (𝓝[>] 0) (𝓝 C) ↔
      ∃ a : F, form.j a = u ∧ ZeroTrace U a ∧ form.energy a a = C := by
  constructor
  · intro h
    obtain ⟨a,rfl,z,_⟩ := form_of_part_loss ho ((part_subHeat ho).bounded_of_limit u h)
    exact ⟨a,rfl,z,tendsto_nhds_unique (part_loss_limit ho z) h⟩
  rintro ⟨a,rfl,z,rfl⟩
  exact part_loss_limit ho z

lemma ZeroTrace.add (ha : ZeroTrace U a) (hb : ZeroTrace U b) : ZeroTrace U (a+b) := by
  obtain ⟨f,c,e,h⟩ := ha
  obtain ⟨g,d,l,k⟩ := hb
  refine ⟨f+g,c.add d,?_,fun y hy => by simp [h y hy,k y hy]⟩
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans (e.add l)

/-- Polarization recovers the bilinear energy on every pair of part tests. -/
theorem part_bilinear (ho : IsOpen U) (ha : ZeroTrace U a) (hb : ZeroTrace U b) :
    Tendsto (fun t => inner ℝ (form.j a - (part_subHeat ho).op t (form.j a)) (form.j b) / t)
      (𝓝[>] 0) (𝓝 (form.energy a b)) := by
  have h := (((part_loss_limit ho (ha.add hb)).sub (part_loss_limit ho ha)).sub
    (part_loss_limit ho hb)).div_const 2
  have e : (form.energy (a+b) (a+b) - form.energy a a - form.energy b b)/2 =
      form.energy a b := by
    simp only [energy_eq]
    simp only [map_add,inner_add_left,inner_add_right]
    rw [real_inner_comm (grad a) (grad b)]
    ring
  rw [e] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [SubHeat.loss,map_add,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    inner_sub_left]
  rw [(part_subHeat ho).op_symm hp.le (form.j b) (form.j a),
    real_inner_comm (form.j a) (form.j b),real_inner_comm ((part_subHeat ho).op t (form.j a))
      (form.j b)]
  ring

end LiYau.Interval
