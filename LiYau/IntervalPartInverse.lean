import LiYau.IntervalPartShift

/-! # Strong generator identity and the variational inverse on bounded data -/

open MeasureTheory Set Function Filter Topology
namespace LiYau.Interval

variable {U : Set X} {M t : ℝ} {f : X → ℝ} {u v : H}

lemma part_orbit_cont (ho : IsOpen U) (hu : Supported U u) :
    Continuous (fun t => (part_subHeat ho).op (max 0 t) u) :=
  (part_continuous ho hu).comp_continuous (by fun_prop) fun x => mem_Ici.mpr (le_max_left 0 x)

lemma partPotential_difference (ho : IsOpen U) (hp : U ≠ univ) (hf : Measurable f)
    (b : ∀ y, |f y| ≤ M) (hu : Supported U u) (eu : ⇑u =ᵐ[volume] f)
    (ev : ⇑v =ᵐ[volume] partPotential U f) (ht : 0 < t) :
    v - (part_subHeat ho).op t v = ∫ r in (0:ℝ)..t, (part_subHeat ho).op (max 0 r) u := by
  apply ext_inner_left ℝ
  intro w
  rw [H_pair,intervalIntegral.integral_of_le ht.le,
    ← integral_inner ((part_orbit_cont ho hu).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  let G := fun r x => w x * act (partKernel U r) f x
  have i : Integrable (uncurry G) ((volume.restrict (Ioc 0 t)).prod volume) := by
    refine ((((Lp.memLp w).integrable (by norm_num)).abs.comp_snd
      (volume.restrict (Ioc 0 t))).mul_const M).mono'
        ((((Lp.stronglyMeasurable w).measurable.comp (measurable_snd (α := ℝ) (β := X))).mul
          (part_action_joint U hf)).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t)))]
      with p h
    change ‖w p.2 * act (partKernel U p.1) f p.2‖ ≤ |w p.2| * M
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((part_good ho h.1).contraction p.2
      (part_mass_upper ho h.1 p.2) b) (abs_nonneg _)
  have e : (∫ r in Ioc 0 t, inner ℝ w ((part_subHeat ho).op (max 0 r) u)) =
      ∫ r in Ioc 0 t, ∫ x, G r x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [max_eq_right hr.1.le,H_pair]
    apply integral_congr_ae
    filter_upwards [(part_subHeat ho).op_ae hr.1 u] with x h
    rw [h,act_congr eu]
  rw [e,integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v ((part_subHeat ho).op t v),ev,
    (part_subHeat ho).op_ae ht v] with x h k l
  unfold G
  rw [h,Pi.sub_apply,k,l,act_congr ev,partPotential_shift ho hp hf b ht,
    intervalIntegral.integral_of_le ht.le,integral_const_mul]

theorem partPotential_generator (ho : IsOpen U) (hp : U ≠ univ) (hf : Measurable f)
    (b : ∀ y, |f y| ≤ M) (hu : Supported U u) (eu : ⇑u =ᵐ[volume] f)
    (ev : ⇑v =ᵐ[volume] partPotential U f) :
    Tendsto (fun t : ℝ => t⁻¹ • (v - (part_subHeat ho).op t v)) (𝓝[>] 0) (𝓝 u) := by
  have c := part_orbit_cont ho hu
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) 0)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  rw [max_self,SubHeat.op_zero] at d
  apply ((hasDerivAt_iff_tendsto_slope.mp d).mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module,sub_zero,intervalIntegral.integral_same,sub_zero,
    partPotential_difference ho hp hf b hu eu ev ht]

theorem part_inverse_of_generator (ho : IsOpen U)
    (h : Tendsto (fun t : ℝ => t⁻¹ • (v - (part_subHeat ho).op t v)) (𝓝[>] 0) (𝓝 u)) :
    ∃ a : F, form.j a = v ∧ ZeroTrace U a ∧
      ∀ φ : F, ZeroTrace U φ → form.energy a φ = inner ℝ u (form.j φ) := by
  have l (w : H) : Tendsto (fun t => inner ℝ (v - (part_subHeat ho).op t v) w / t)
      (𝓝[>] 0) (𝓝 (inner ℝ u w)) := by
    apply (h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))).congr
    intro t
    rw [real_inner_smul_left,div_eq_inv_mul]
  have k := l v
  simp only [inner_sub_left,real_inner_self_eq_norm_sq] at k
  obtain ⟨a,e,z,_⟩ := (part_form_iff ho).mp k
  refine ⟨a,e,z,fun φ p => ?_⟩
  have L := part_bilinear ho z p
  rw [e] at L
  exact tendsto_nhds_unique L (l _)

theorem partPotential_inverse (ho : IsOpen U) (hp : U ≠ univ) (hf : Measurable f)
    (b : ∀ y, |f y| ≤ M) (hu : Supported U u) (eu : ⇑u =ᵐ[volume] f) :
    ∃ a : F, ⇑(form.j a) =ᵐ[volume] partPotential U f ∧ ZeroTrace U a ∧
      ∀ φ : F, ZeroTrace U φ → form.energy a φ = inner ℝ u (form.j φ) := by
  have i : MemLp (partPotential U f) 2 volume :=
    MemLp.of_bound (partPotential_meas U hf).aestronglyMeasurable (4*M)
      (ae_of_all _ (partPotential_bound ho hp hf b))
  obtain ⟨a,e,z,l⟩ := part_inverse_of_generator ho
    (partPotential_generator ho hp hf b hu eu i.coeFn_toLp)
  exact ⟨a,e.symm ▸ i.coeFn_toLp,z,l⟩

end LiYau.Interval
