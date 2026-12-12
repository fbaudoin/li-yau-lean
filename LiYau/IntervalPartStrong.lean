import LiYau.IntervalPartForm

/-! # Strong continuity of the exhausted semigroup on the L² part space -/

open Real MeasureTheory Set Filter Topology Function
namespace LiYau.Interval

variable {U : Set X} {t : ℝ} {u : H}

def Supported (U : Set X) (u : H) := ∀ᵐ x ∂volume, x ∉ U → u x = 0

lemma part_supported (ho : IsOpen U) (ht : 0 < t) (u : H) :
    Supported U ((part_subHeat ho).op t u) := by
  filter_upwards [(part_subHeat ho).op_ae ht u] with x e hx
  rw [e,act]
  simp [fun y => part_zero t (x := x) (y := y) (show ¬ linked U x y from fun l => hx l.1)]

lemma part_mass_upper (ho : IsOpen U) (ht : 0 < t) (x : X) :
    (∫ y, partKernel U t x y) ≤ 1 :=
  (integral_mono (part_mass_int ho ht x)
    ((kernel_slice ht x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (part_le ho ht x)).trans (kernel_mass ht x).le

lemma part_mass_tendsto (ho : IsOpen U) {x : X} (hx : x ∈ U) :
    Tendsto (fun t => 1 - ∫ y, partKernel U t x y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have b := part_interior_mass ho isCompact_singleton (singleton_subset_iff.mpr hx) zero_lt_one
  apply squeeze_zero' _ _ (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_nonneg.mpr (part_mass_upper ho ht x)
  exact b.mono fun t l => by simpa using l x (mem_singleton x)

lemma weighted_loss_limit (ho : IsOpen U) (hu : Supported U u) :
    Tendsto (fun t => ∫ x, (1 - ∫ y, partKernel U t x y) * u x ^ 2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have i := (Lp.memLp u).integrable_sq
  conv_rhs => rw [← integral_zero X ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => u x ^ 2) ?_ ?_ i ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (aestronglyMeasurable_const.sub
      ((part_good ho ht).meas.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable).mul
      i.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x => ?_
    have a := sub_nonneg.mpr (part_mass_upper ho ht x)
    have b : 0 ≤ ∫ y, partKernel U t x y := integral_nonneg (part_nonneg _ _ _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg a (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  filter_upwards [hu] with x ex
  by_cases hx : x ∈ U
  · simpa only [zero_mul] using (part_mass_tendsto ho hx).mul_const (u x ^ 2)
  simp [ex hx]

lemma KernelBound.weighted {A : MatrixKernel} {M : ℝ} (k : KernelBound A M)
    (s : ∀ x y, A x y = A y x) (u : H) :
    (∫ x, act A u x * u x) ≤ ∫ x, (∫ y, A x y) * u x ^ 2 := by
  have i := (Lp.memLp u).integrable_sq
  have j := k.act_integrable i
  have a : Integrable (uncurry fun x y => A x y * u y ^ 2) (volume.prod volume) :=
    (i.comp_snd (volume : Measure X)).bdd_mul k.meas.aestronglyMeasurable
      (ae_of_all _ fun p => k.norm_le p.1 p.2)
  have b : Integrable (fun x => (∫ y, A x y) * u x ^ 2) volume := by
    have d := (i.comp_fst (volume : Measure X)).bdd_mul k.meas.aestronglyMeasurable
      (ae_of_all _ fun p => k.norm_le p.1 p.2)
    simpa only [integral_mul_const,uncurry] using d.integral_prod_left
  have e : (∫ x, act A (fun y => u y ^ 2) x) = ∫ x, (∫ y, A x y) * u x ^ 2 := by
    unfold act
    rw [integral_integral_swap a]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp_rw [integral_mul_const]
      exact congrArg (· * u x ^ 2) (integral_congr_ae (ae_of_all _ fun y => s y x))
  have p := (intH u).mul_prod (intH u)
  have d : Integrable (uncurry fun x y => A x y * (u x * u y)) (volume.prod volume) :=
    p.bdd_mul k.meas.aestronglyMeasurable (ae_of_all _ fun p => k.norm_le p.1 p.2)
  have c : Integrable (fun x => act A u x * u x) volume := by
    refine d.integral_prod_left.congr (ae_of_all _ fun x => ?_)
    dsimp only [uncurry]
    rw [act,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp; ring)
  have l := integral_mono (c.const_mul 2) (b.add j) (fun x => by
    change 2 * (act A u x * u x) ≤ (∫ y, A x y) * u x ^ 2 + act A (fun y => u y ^ 2) x
    have m : Integrable (A x) volume := by simpa using k.applied (integrable_const (1:ℝ)) x
    rw [act,act,← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (m.mul_const _) (k.applied i x)]
    apply integral_mono (((k.applied (intH u) x).mul_const _).const_mul _) ((m.mul_const _).add (k.applied i x))
    intro y
    simp only [Pi.add_apply]
    nlinarith only [mul_nonneg (k.nonneg x y) (sq_nonneg (u x - u y))])
  simp only [Pi.add_apply] at l
  rw [integral_const_mul,integral_add b j,e] at l
  linarith

lemma part_loss_upper (ho : IsOpen U) (ht : 0 < t) (u : H) :
    (part_subHeat ho).loss t u ≤ (‖u‖^2 - inner ℝ (P t u) u) +
      ∫ x, (1 - ∫ y, partKernel U t x y) * u x ^ 2 := by
  let A := fun x y => kernel t x y - partKernel U t x y
  have k : KernelBound A (∑' i, timeBound 0 t i) :=
    ⟨(kernel_good ht).meas.sub (part_good ho ht).meas,
      fun x y => sub_nonneg.mpr (part_le ho ht x y),
      fun x y => (sub_le_self _ (part_nonneg _ _ _ _)).trans ((kernel_good ht).le x y)⟩
  have s (x y) : A x y = A y x := by unfold A; rw [kernel_symm,part_symm]
  have e (x) : (∫ y, A x y) = 1 - ∫ y, partKernel U t x y := by
    unfold A
    rw [integral_sub ((kernel_slice ht x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (part_mass_int ho ht x),kernel_mass ht]
  have b := k.weighted s u
  simp_rw [e] at b
  rw [SubHeat.loss]
  suffices d : inner ℝ (P t u) u - inner ℝ ((part_subHeat ho).op t u) u ≤
      ∫ x, (1 - ∫ y, partKernel U t x y) * u x ^ 2 by linarith
  rw [← inner_sub_left,H_pair]
  apply le_trans _ b
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (P t u) ((part_subHeat ho).op t u),P_ae ht u,
    (part_subHeat ho).op_ae ht u] with x d l m
  rw [d,Pi.sub_apply,l,m,act,act,heat]
  simp only [A,sub_mul,integral_sub (row_integrable ht (intH u) x)
    ((part_good ho ht).applied (intH u) x)]

/-- Strong continuity at time zero on L²(U), viewed by zero extension. -/
theorem part_strong (ho : IsOpen U) (hu : Supported U u) :
    Tendsto (fun t => (part_subHeat ho).op t u) (𝓝[>] 0) (𝓝 u) := by
  have l := ((tendsto_const_nhds (x := ‖u‖^2)).sub
    ((P_strong u).inner (𝕜 := ℝ) (tendsto_const_nhds (x := u)))).add (weighted_loss_limit ho hu)
  have d := (l.const_mul 2).sqrt
  rw [real_inner_self_eq_norm_sq,sub_self,add_zero,mul_zero,sqrt_zero] at d
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ d
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← sqrt_sq (norm_nonneg _)]
  exact sqrt_le_sqrt (((part_subHeat ho).op_diff t u).trans
    (mul_le_mul_of_nonneg_left (part_loss_upper ho ht u) (by norm_num)))

end LiYau.Interval
