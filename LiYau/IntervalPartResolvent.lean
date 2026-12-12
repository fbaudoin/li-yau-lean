import LiYau.IntervalPartDecay
import LiYau.IntervalPartInverse

/-! # The zero resolvent on the entire supported L² space -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {a b : H} {t : ℝ}

noncomputable def partResolvent (ho : IsOpen U) (a : H) :=
  ∫ t in Ioi (0:ℝ), (part_subHeat ho).op t a

theorem partResolvent_norm (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) :
    ‖partResolvent ho a‖ ≤ ‖a‖ := by
  refine le_trans (norm_integral_le_of_norm_le
    ((integrableOn_exp_neg_Ioi 0).integrable.mul_const ‖a‖) ?_) ?_
  rotate_left
  · rw [integral_mul_const,integral_exp_neg_Ioi,neg_zero,exp_zero,one_mul]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact part_exp_decay ho hp ha (le_of_lt ht)

lemma partResolvent_shift (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) (ht : 0 < t) :
    partResolvent ho a - (part_subHeat ho).op t (partResolvent ho a) =
      ∫ r in (0:ℝ)..t, (part_subHeat ho).op (max 0 r) a := by
  let Q := (part_subHeat ho).op
  let f := fun r => Q r a
  have i := part_integrable ho hp ha
  have j : (∫ r in Ioi 0, f (r+t)) = ∫ r in Ioi t, f r := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self ((Ioi t).indicator f) t]
    apply integral_congr_ae
    apply ae_of_all
    intro r
    simp [indicator]
  have e : Q t (partResolvent ho a) = ∫ r in Ioi t, f r := by
    rw [← j,partResolvent,← (Q t).integral_comp_comm i]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change Q t (Q r a) = Q (r+t) a
    rw [add_comm,(part_subHeat ho).op_add ht.le (le_of_lt hr)]
  rw [e,intervalIntegral.integral_of_le ht.le]
  have k := intervalIntegral.integral_Ioi_sub_Ioi i ht.le
  rw [intervalIntegral.integral_of_le ht.le] at k
  apply k.trans
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [max_eq_right hr.1.le]

theorem partResolvent_generator (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) :
    Tendsto (fun t : ℝ => t⁻¹ • (partResolvent ho a -
      (part_subHeat ho).op t (partResolvent ho a))) (𝓝[>] 0) (𝓝 a) := by
  have c := part_orbit_cont ho ha
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) 0)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  rw [max_self,SubHeat.op_zero] at d
  apply ((hasDerivAt_iff_tendsto_slope.mp d).mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module,sub_zero,intervalIntegral.integral_same,sub_zero,
    partResolvent_shift ho hp ha ht]

theorem partResolvent_inverse (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) :
    ∃ w : F, form.j w = partResolvent ho a ∧ ZeroTrace U w ∧
      ∀ φ : F, ZeroTrace U φ → form.energy w φ = inner ℝ a (form.j φ) :=
  part_inverse_of_generator ho (partResolvent_generator ho hp ha)

theorem partResolvent_iff (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) {w : F}
    (z : ZeroTrace U w) : form.j w = partResolvent ho a ↔
      ∀ φ : F, ZeroTrace U φ → form.energy w φ = inner ℝ a (form.j φ) := by
  obtain ⟨v,e,k,l⟩ := partResolvent_inverse ho hp ha
  rw [← e]
  exact ⟨fun h => (injective h).symm ▸ l,fun h => congrArg form.j
    (part_inverse_unique hp z k (fun φ i => (h φ i).trans (l φ i).symm))⟩

theorem partResolvent_symm (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a)
    (hb : Supported U b) :
    inner ℝ (partResolvent ho a) b = inner ℝ a (partResolvent ho b) := by
  obtain ⟨w,e,z,l⟩ := partResolvent_inverse ho hp ha
  obtain ⟨v,d,k,m⟩ := partResolvent_inverse ho hp hb
  rw [← e,← d,real_inner_comm b,← m w z,← l v k,energy_eq,energy_eq,real_inner_comm]

end LiYau.Interval
