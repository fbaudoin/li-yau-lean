import LiYau.IntervalSurvival

/-! # The limit of the interval survival kernels -/

open MeasureTheory Set Filter Topology Function
open scoped Classical
noncomputable section
namespace LiYau.Interval

variable {U : Set X} {t : ℝ} {x y : X}

def killed (U : Set X) (t : ℝ) (x y : X) :=
  if IsOpen U ∧ 0 < t then ⨅ n, survive U n t x y else 0

theorem killed_meas (U : Set X) (t : ℝ) : Measurable (uncurry (killed U t)) := by
  change Measurable (fun p : X × X => killed U t p.1 p.2)
  by_cases h : IsOpen U ∧ 0 < t
  · simpa only [uncurry,killed,ite_eq_left h] using
      (Measurable.iInf (fun n => survive_meas h.1 n h.2))
  simp [killed,h]

theorem killed_limit (ho : IsOpen U) (ht : 0 < t) (x y : X) :
    Tendsto (fun n => survive U n t x y) atTop (𝓝 (killed U t x y)) := by
  rw [killed,ite_eq_left (And.intro ho ht)]
  exact tendsto_atTop_ciInf (survive_anti ho ht x y)
    ⟨0,forall_mem_range.mpr fun n => survive_nonneg U n ht x y⟩

theorem killed_nonneg (U : Set X) (t : ℝ) (x y : X) : 0 ≤ killed U t x y := by
  by_cases h : IsOpen U ∧ 0 < t
  · exact ge_of_tendsto' (killed_limit h.1 h.2 x y) fun n => survive_nonneg U n h.2 x y
  simp [killed,h]

theorem killed_le (ho : IsOpen U) (ht : 0 < t) (x y : X) : killed U t x y ≤ kernel t x y :=
  le_of_tendsto' (killed_limit ho ht x y) fun n => survive_le U n ht x y

theorem killed_zero (t : ℝ) (h : ¬ linked U x y) : killed U t x y = 0 := by
  simp [killed,survive_zero _ _ h]

theorem survive_symm (U : Set X) (n : ℕ) (t : ℝ) (x y : X) :
    survive U n t x y = survive U n t y x := by
  induction n generalizing t x y with
  | zero =>
    simp only [survive,show linked U x y ↔ linked U y x from ⟨linked.symm,linked.symm⟩,
      kernel_symm t x y]
  | succ n ih =>
    rw [survive,survive]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp; rw [ih _ x z,ih _ z y,mul_comm]

theorem killed_symm (U : Set X) (t : ℝ) (x y : X) : killed U t x y = killed U t y x := by
  simp only [killed,survive_symm U _ t x y]

theorem killed_half (ho : IsOpen U) (ht : 0 < t) (x y : X) :
    killed U t x y = ∫ z, killed U (t/2) x z * killed U (t/2) z y := by
  have h := half_pos ht
  apply tendsto_nhds_unique ((killed_limit ho ht x y).comp (tendsto_add_atTop_nat 1))
  change Tendsto (fun n => ∫ z, survive U n (t/2) x z * survive U n (t/2) z y) _ _
  refine tendsto_integral_of_dominated_convergence (fun z => kernel (t/2) x z * kernel (t/2) z y)
    (fun n => (survive_product ho n h x y).aestronglyMeasurable)
    (((kernel_slice h x).mul (kernel_column h y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun n => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => (killed_limit ho h x z).mul (killed_limit ho h z y))
  dsimp
  rw [abs_of_nonneg (mul_nonneg (survive_nonneg U n h x z)
    (survive_nonneg U n h z y))]
  exact mul_le_mul (survive_le U n h x z) (survive_le U n h z y)
    (survive_nonneg U n h z y) (kernel_pos h x z).le

lemma survive_row (ho : IsOpen U) (n : ℕ) (ht : 0 < t) (x : X) :
    Integrable (survive U n t x) volume :=
  (integrable_const (∑' i, timeBound 0 t i)).mono'
    ((survive_meas ho n ht).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (survive_bound U n ht x))


variable {χ : X → ℝ} {K : ℝ}

lemma survive_test (ho : IsOpen U) (hc : Continuous χ) (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hK : 0 ≤ K) (base : ∀ s > 0, ∀ x, χ x - s*K ≤ ∫ y, survive U 0 s x y * χ y)
    (n : ℕ) (ht : 0 < t) (x : X) :
    χ x - t*K ≤ ∫ y, survive U n t x y * χ y := by
  induction n generalizing t x with
  | zero => exact base t ht x
  | succ n ih =>
    have h := half_pos ht
    let q := survive U n (t/2)
    have m : Measurable (uncurry q) := survive_meas ho n h
    have r : Integrable (q x) volume := survive_row ho n h x
    have b (z) : ‖χ z‖ ≤ 1 := by simpa [abs_of_nonneg (hb z).1] using (hb z).2
    have i : Integrable (uncurry fun z y => q x z * q z y * χ y) (volume.prod volume) := by
      let C := ∑' i, timeBound 0 (t/2) i
      refine (integrable_const (C*C*1)).mono'
        ((((m.comp (measurable_const.prodMk measurable_fst)).mul m).mul
          (hc.measurable.comp measurable_snd)).aestronglyMeasurable) (ae_of_all _ ?_)
      rintro ⟨z,y⟩
      change ‖q x z * q z y * χ y‖ ≤ _
      rw [norm_mul,norm_mul]
      have hC : 0 ≤ C := (norm_nonneg _).trans (survive_bound U n h x z)
      exact mul_le_mul (mul_le_mul (survive_bound U n h x z) (survive_bound U n h z y)
        (norm_nonneg _) hC) (b y) (norm_nonneg _) (mul_nonneg hC hC)
    change _ ≤ ∫ y, (∫ z, q x z * q z y) * χ y
    simp_rw [← integral_mul_const]
    rw [← integral_integral_swap i]
    have l := integral_mono ((show Integrable (fun z => q x z * χ z) volume from
      r.mul_bdd hc.aestronglyMeasurable (ae_of_all _ b)).sub (r.mul_const (t/2*K)))
      i.integral_prod_left (fun z => by
        change q x z * χ z - q x z * (t/2*K) ≤ ∫ y, q x z * q z y * χ y
        simp_rw [mul_assoc,integral_const_mul,← mul_sub]
        exact mul_le_mul_of_nonneg_left (ih h z) (survive_nonneg U n h x z))
    simp only [Pi.sub_apply,uncurry_apply_pair] at l
    rw [integral_sub (r.mul_bdd hc.aestronglyMeasurable (ae_of_all _ b)) (r.mul_const _),
      integral_mul_const] at l
    have mass : (∫ z, q x z) ≤ 1 :=
      (integral_mono r ((kernel_slice h x).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (survive_le U n h x)).trans (kernel_mass h x).le
    apply le_trans _ l
    have e : χ x - t/2*K ≤ ∫ z, q x z * χ z := ih h x
    nlinarith [mul_le_mul_of_nonneg_right mass (mul_nonneg h.le hK)]


theorem killed_mass_lower (ho : IsOpen U) (hc : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hK : 0 ≤ K)
    (base : ∀ s > 0, ∀ x, χ x - s*K ≤ ∫ y, survive U 0 s x y * χ y)
    (ht : 0 < t) (x : X) : χ x - t*K ≤ ∫ y in U, killed U t x y := by
  apply ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    (F := fun n => survive U n t x) (μ := volume.restrict U)
    (fun _ => ∑' i, timeBound 0 t i)
    (fun n => (survive_row ho n ht x).restrict.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (survive_bound U n ht x))
    (ae_of_all _ (killed_limit ho ht x)))
  intro n
  apply le_trans (survive_test ho hc hb hK base n ht x)
  rw [← integral_indicator ho.measurableSet]
  apply integral_mono_of_nonneg (ae_of_all _ fun y =>
    mul_nonneg (survive_nonneg U n ht x y) (hb y).1)
    ((survive_row ho n ht x).indicator ho.measurableSet)
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
    exact mul_le_of_le_one_right (survive_nonneg U n ht x y) (hb y).2
  change survive U n t x y * χ y ≤ _
  rw [indicator_of_notMem hy,survive_zero _ _ (fun g => hy g.symm.1),zero_mul]

end LiYau.Interval
