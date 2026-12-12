import LiYau.IntervalGreenTail

/-! # Pointwise finiteness and joint Hölder continuity of the Green kernel -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {U : Set X}

theorem partGreen_time_int (ho : IsOpen U) (hp : U ≠ univ) (x y : X) :
    IntegrableOn (fun r => partKernel U r x y) (Ioi 0) volume := by
  let R := fun n : ℕ => (1:ℝ)/2^n
  have P (n : ℕ) : 0 < R n := by unfold R; positivity
  let F := fun n r => ENNReal.ofReal (partKernel U (r + R n) x y)
  have m (n : ℕ) : Measurable (F n) :=
    ((part_joint U).comp (f := fun r : ℝ => (r + R n,x,y)) (by fun_prop)).ennreal_ofReal
  have l (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n => F n r) atTop (𝓝 (ENNReal.ofReal (partKernel U r x y))) := by
    have d : Tendsto R atTop (𝓝[>] 0) := dyadic_limit zero_lt_one
    have k := (part_time_right ho hr x y).comp d
    exact ENNReal.tendsto_ofReal k
  have b (n : ℕ) : (∫⁻ r in Ioi (0:ℝ), F n r) ≤ ENNReal.ofReal 1 := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (greenTail_time ho hp (P n) x y)
      (ae_of_all _ fun _ => part_nonneg _ _ _ _),shift_tail (R n) (fun r => partKernel U r x y)]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((greenTail_estimate ho hp (P n) x).1 y))
  have a : Measurable (fun r => partKernel U r x y) :=
    (part_joint U).comp (f := fun r : ℝ => (r,x,y)) (by fun_prop)
  refine ⟨a.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => part_nonneg _ _ _ _)).mpr ?_⟩
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := 1))
  apply le_trans _ ((lintegral_liminf_le (u := atTop) m).trans
    (liminf_le_of_le (h := fun a k => by obtain ⟨n,hn⟩ := k.exists; exact hn.trans (b n))))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (l r hr).liminf_eq.ge

theorem greenTail_limit (ho : IsOpen U) (hp : U ≠ univ) (x y : X) :
    Tendsto (fun n : ℕ => greenTail U (1/2^n) x y) atTop (𝓝 (partGreen U x y)) := by
  let r := fun n : ℕ => (1:ℝ)/2^n
  have d : Tendsto r atTop (𝓝[>] 0) := dyadic_limit zero_lt_one
  have l : (⋃ n, Ioi (r n)) = Ioi 0 := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,h⟩
      exact lt_trans (show 0 < r n by unfold r; positivity) h
    intro i
    exact ((tendsto_nhdsWithin_iff.mp d).1.eventually (gt_mem_nhds (show 0 < t from i))).exists
  have k : Monotone (fun n => Ioi (r n)) := by
    intro n m h
    exact Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h))
  have i := partGreen_time_int ho hp x y
  rw [← l] at i
  have j := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioi) k i
  rw [l] at j
  exact j

theorem partGreen_le_one (ho : IsOpen U) (hp : U ≠ univ) (x y : X) :
    partGreen U x y ≤ 1 :=
  le_of_tendsto' (greenTail_limit ho hp x y) fun _ =>
    (le_abs_self _).trans ((greenTail_estimate ho hp (by positivity) x).1 y)

theorem partGreen_holder (ho : IsOpen U) (hp : U ≠ univ) (x y z : X) :
    |partGreen U x z - partGreen U x y| ≤ √(dist y z) := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (le_of_tendsto'
    (((greenTail_limit ho hp x z).sub (greenTail_limit ho hp x y)).pow 2)
    fun _ => (greenTail_estimate ho hp (by positivity) x).2 y z)

theorem partGreen_continuous (ho : IsOpen U) (hp : U ≠ univ) :
    Continuous (Function.uncurry (partGreen U)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let g := fun q : X × X => √(dist p.1 q.1) + √(dist p.2 q.2)
  have c : Continuous g := by unfold g; fun_prop
  have l := c.tendsto p
  simp only [g,dist_self,sqrt_zero,add_zero] at l
  apply squeeze_zero (fun _ => norm_nonneg _) _ l
  intro q
  rw [Real.norm_eq_abs]
  apply (abs_sub_le _ (partGreen U p.1 q.2) _).trans
  apply add_le_add _ (partGreen_holder ho hp p.1 p.2 q.2)
  change |partGreen U q.1 q.2 - partGreen U p.1 q.2| ≤ _
  rw [partGreen_symm U q.1,partGreen_symm U p.1]
  exact partGreen_holder ho hp q.2 p.1 q.1

theorem partGreen_L1 (ho : IsOpen U) (hp : U ≠ univ) {f : X → ℝ} (i : Integrable f volume) :
    Continuous (partPotential U f) ∧ (∀ x ∉ U, partPotential U f x = 0) ∧
      (∀ x, |partPotential U f x| ≤ ∫ y, |f y|) ∧
      ∀ x z, |partPotential U f z - partPotential U f x| ≤ √(dist x z) * ∫ y, |f y| := by
  have m (x : X) : AEStronglyMeasurable (fun y => partGreen U x y * f y) volume :=
    (((partGreen_meas U).comp (f := fun y : X => (x,y)) (by fun_prop)).aestronglyMeasurable).mul
      i.aestronglyMeasurable
  have b (x : X) : ∀ᵐ y ∂volume, ‖partGreen U x y * f y‖ ≤ |f y| := by
    apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (partGreen_nonneg _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (partGreen_le_one ho hp x y)
  refine ⟨continuous_of_dominated m b i.abs ?_,?_,?_,?_⟩
  · exact ae_of_all _ fun y => ((partGreen_continuous ho hp).comp
      (f := fun x : X => (x,y)) (by fun_prop)).mul continuous_const
  · intro x hx
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun y => by
      simp [partGreen_zero (show ¬ linked U x y from fun h => hx h.1)]
  · intro x
    exact norm_integral_le_of_norm_le i.abs (b x)
  intro x z
  unfold partPotential
  rw [← integral_sub (i.abs.mono' (m z) (b z)) (i.abs.mono' (m x) (b x)),← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (f := fun y => partGreen U z y * f y - partGreen U x y * f y) (i.abs.const_mul (√(dist x z))) ?_
  apply ae_of_all
  intro y
  simp only [Real.norm_eq_abs,← sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [partGreen_symm U z,partGreen_symm U x]
  exact partGreen_holder ho hp y x z

end LiYau.Interval
