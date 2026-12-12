import LiYau.IntervalGreenTime

/-! # The Green potential applied to a compactly supported generator -/

open MeasureTheory Set Metric Filter Topology
namespace LiYau.Interval

lemma ball_preconnected (x : X) (s : ℝ) : IsPreconnected (ball x s) := by
  let π := projIcc (0:ℝ) 1 zero_le_one
  have e : π '' (Icc (0:ℝ) 1 ∩ ball (x:ℝ) s) = ball x s := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,h⟩,rfl⟩
      change dist ((π z : X):ℝ) (x:ℝ) < s
      rw [show (π z : ℝ) = z from congrArg Subtype.val (projIcc_of_mem _ hz)]
      exact h
    intro hy
    exact ⟨y,⟨y.property,hy⟩,projIcc_of_mem _ y.property⟩
  rw [← e]
  exact ((convex_Icc (0:ℝ) 1).inter (convex_ball (x:ℝ) s)).isPreconnected.image π
    continuous_projIcc.continuousOn

variable {x w : X} {s t T θ K : ℝ} {f g : X → ℝ}

lemma potential_row (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) :
    Integrable (greenKernel (ball x s) w) (volume.restrict (ball x s)) :=
  (green_integrable hT hθ h hw).integral_prod_right

lemma killed_average_limit (hs : tsupport f ⊆ ball x s) (cf : Continuous f)
    (p : generatorBound f K) (hk : 0 ≤ K) (w : X) :
    Tendsto (fun t => (∫ r in (0:ℝ)..t, act (killed (ball x s) r) f w)/t)
      (𝓝[>] 0) (𝓝 (f w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun t : ℝ => t*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const K
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have i : IntervalIntegrable (fun r => act (killed (ball x s) r) f w) volume 0 t := by
    have m : Measurable (fun r => act (killed (ball x s) r) f w) := by
      have j : Measurable (fun q : ℝ × X => killed (ball x s) q.1 w q.2 * f q.2) :=
        ((killed_joint _).comp (measurable_fst.prodMk (measurable_const.prodMk
          measurable_snd))).mul (cf.measurable.comp measurable_snd)
      exact (j.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    apply (integrable_const C).mono' m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (killed_good (U := ball x s) isOpen_ball hr.1).contraction w
      (killed_mass_le isOpen_ball hr.1 w) (fun y => c y trivial)
  have e : ∀ r ∈ uIoc 0 t, ‖act (killed (ball x s) r) f w - f w‖ ≤ t*K := by
    rw [uIoc_of_le ht.le]
    intro r hr
    exact (killed_action_error isOpen_ball (ball_preconnected x s) hs p cf hk hr.1 w).trans
      (mul_le_mul_of_nonneg_right hr.2 hk)
  have b := intervalIntegral.norm_integral_le_of_norm_le_const e
  rw [intervalIntegral.integral_sub i intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,abs_of_pos ht] at b
  rw [div_sub' ht.ne',norm_div,Real.norm_eq_abs t,abs_of_pos ht,div_le_iff₀ ht]
  exact b

theorem potential_generator (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) (hs : tsupport f ⊆ ball x s) (p : generator f g)
    (cf : Continuous f) (cg : Continuous g) :
    potential (ball x s) g w = -f w := by
  let U := ball x s
  let D := fun t y => (act (killed U t) f y - f y)/t
  have l (y) : Tendsto (fun t => D t y) (𝓝[>] 0) (𝓝 (g y)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [killed_generator isOpen_ball (ball_preconnected x s) hs p cf cg
      (half_pos he)] with t ht
    rw [Real.dist_eq]
    exact (ht y).trans_lt (half_lt_self he)
  obtain ⟨K,hk,q⟩ := NeumannCore.bound (f := f) ⟨cf,g,cg,p⟩
  have r := potential_row hT hθ h hw
  have m : Measurable (greenKernel U w) := (green_meas U).comp (f := fun y : X => (w,y))
    (measurable_const.prodMk measurable_id)
  have lim : Tendsto (fun t => potential U (D t) w) (𝓝[>] 0) (𝓝 (potential U g w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => greenKernel U w y * K)
      (F := fun t y => greenKernel U w y * D t y) (f := fun y => greenKernel U w y * g y)
      ?_ ?_ (r.mul_const K) (ae_of_all _ fun y => (l y).const_mul (greenKernel U w y))
    · exact Eventually.of_forall fun t => (m.mul
        (((killed_action_meas U t cf.measurable).sub cf.measurable).div_const t)).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    apply ae_of_all
    intro y
    change ‖greenKernel U w y * D t y‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (green_nonneg _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (green_nonneg _ _ _)
    unfold D
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm K]
    exact killed_action_error isOpen_ball (ball_preconnected x s) hs q cf hk ht y
  apply tendsto_nhds_unique lim
  apply Tendsto.congr' _ (killed_average_limit hs cf q hk w).neg
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have i := r.mul_bdd cf.aestronglyMeasurable (ae_of_all _ fun y => c y trivial)
  have j := r.mul_bdd (killed_action_meas U t cf.measurable).aestronglyMeasurable
    (c := C) (ae_of_all _ fun z => (killed_good (U := U) isOpen_ball ht).contraction z
      (killed_mass_le isOpen_ball ht z) (fun y => c y trivial))
  change -((∫ r in (0:ℝ)..t, act (killed (ball x s) r) f w)/t) = potential U (D t) w
  rw [← potential_shift hT hθ h hw cf ht]
  unfold potential D
  simp_rw [← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub j i,← neg_div,neg_sub]

end LiYau.Interval
