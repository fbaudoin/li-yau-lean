import LiYau.IntervalPartResolvent

/-! # Pointwise convergence of the Green integral for L² data -/

open Real MeasureTheory Set Filter Topology Function
namespace LiYau.Interval
variable {U : Set X} {a : H} {t : ℝ}

theorem part_row_estimate (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a)
    (ht : 0 < t) (x : X) :
    ‖act (partKernel U t) a x‖ ≤ t ^ (-(1/2:ℝ)) * exp (-(1/2) * t) * ‖a‖ := by
  let Q := part_subHeat ho
  have h := half_pos ht
  obtain ⟨b,e,z,d⟩ := part_regularization ho h (Q.op (t/2) a)
  obtain ⟨f,c,k,r⟩ := z.pointwise hp
  have j : form.j b = Q.op t a := by
    rw [e,← Q.op_add h.le h.le,add_halves]
  rw [j] at k
  have l : EqOn f (act (partKernel U t) a) univ :=
    Measure.eqOn_of_ae_eq (by simpa using k.symm.trans (Q.op_ae ht a))
      c.continuousOn (part_action_continuous ho ht a).continuousOn (by simp)
  have w := (r x).trans d
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at w
  rw [← l (mem_univ x),rpow_neg ht.le,← sqrt_eq_rpow,
    show -(1/2:ℝ)*t = -(t/2) by ring,mul_assoc]
  refine le_trans (b := (√t)⁻¹ * ‖Q.op (t/2) a‖) ?_
    (mul_le_mul_of_nonneg_left (part_exp_decay ho hp ha h.le) (by positivity))
  rw [← div_eq_inv_mul,le_div_iff₀ (sqrt_pos.mpr ht),Real.norm_eq_abs]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,sq_abs,sq_sqrt ht.le]
  exact (le_div_iff₀ ht).mp w

theorem part_row_integrable (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) (x : X) :
    IntegrableOn (fun t => act (partKernel U t) a x) (Ioi 0) volume := by
  have i := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (-1:ℝ) < -(1/2:ℝ)) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1/2)
  simp only [rpow_one] at i
  have m : Measurable (fun t => act (partKernel U t) a x) :=
    (part_action_joint U (Lp.stronglyMeasurable a).measurable).comp
      (f := fun t : ℝ => (t,x)) (by fun_prop)
  refine (i.integrable.mul_const ‖a‖).mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact part_row_estimate ho hp ha ht x

theorem part_product_integrable (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) (x : X) :
    Integrable (uncurry fun t y => partKernel U t x y * a y)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have m : Measurable (fun p : ℝ × X => partKernel U p.1 x p.2 * a p.2) :=
    ((part_joint U).comp (f := fun p : ℝ × X => (p.1,x,p.2)) (by fun_prop)).mul
      ((Lp.stronglyMeasurable a).measurable.comp measurable_snd)
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (part_good ho ht).applied (intH a) x
  have z : Supported U |a| := by
    filter_upwards [ha,Lp.coeFn_abs a] with y h e hy
    rw [e,h hy,abs_zero]
  apply (part_row_integrable ho hp z x).integrable.congr
  apply ae_of_all
  intro t
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_abs a] with y e
  simp only [e,Real.norm_eq_abs,abs_mul,abs_of_nonneg (part_nonneg _ _ _ _)]

theorem partPotential_L2_time (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) (x : X) :
    partPotential U a x = ∫ t in Ioi (0:ℝ), act (partKernel U t) a x := by
  unfold partPotential partGreen act
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap (part_product_integrable ho hp ha x)).symm

end LiYau.Interval
