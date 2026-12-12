import LiYau.IntervalPartPI

/-! # The Green integral on an arbitrary proper relative open set -/

open MeasureTheory Set Function
namespace LiYau.Interval
variable {U : Set X} {M : ℝ} {f : X → ℝ}

noncomputable def partGreen (U : Set X) (w y : X) :=
  ∫ t in Ioi (0:ℝ), partKernel U t w y

theorem partGreen_meas (U : Set X) : Measurable (uncurry (partGreen U)) := by
  have m : Measurable (fun q : (X × X) × ℝ => partKernel U q.2 q.1.1 q.1.2) :=
    (part_joint U).comp (measurable_snd.prodMk measurable_fst)
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

theorem partGreen_symm (U : Set X) (w y : X) : partGreen U w y = partGreen U y w :=
  integral_congr_ae (ae_of_all _ fun t => part_symm U t w y)

theorem partGreen_nonneg (U : Set X) (w y : X) : 0 ≤ partGreen U w y :=
  integral_nonneg fun t => part_nonneg U t w y

lemma partGreen_zero {w y : X} (h : ¬ linked U w y) : partGreen U w y = 0 := by
  simp [partGreen,fun t => part_zero t h]

lemma part_lifetime_full (ho : IsOpen U) (hp : U ≠ univ) (w : X) :
    (∫⁻ t in Ioi 0, ∫⁻ y, ENNReal.ofReal (partKernel U t w y)) ≤ ENNReal.ofReal 4 := by
  apply le_trans _ (part_lifetime ho hp w)
  apply lintegral_mono
  intro t
  dsimp only
  rw [← lintegral_indicator ho.measurableSet]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
  simp [part_zero t (show ¬ linked U w y from fun e => hy e.symm.1)]

lemma partGreen_integrable (ho : IsOpen U) (hp : U ≠ univ) (w : X) :
    Integrable (fun p : ℝ × X => partKernel U p.1 w p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have m : Measurable (fun p : ℝ × X => partKernel U p.1 w p.2) :=
    (part_joint _).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  refine ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => part_nonneg _ _ _ _)).mpr ?_⟩
  rw [lintegral_prod _ m.ennreal_ofReal.aemeasurable]
  exact (part_lifetime_full ho hp w).trans_lt ENNReal.ofReal_lt_top

theorem partGreen_mass (ho : IsOpen U) (hp : U ≠ univ) (w : X) :
    (∫⁻ y in U, ENNReal.ofReal (partGreen U w y)) =
      ∫⁻ t in Ioi 0, ∫⁻ y in U, ENNReal.ofReal (partKernel U t w y) := by
  have i := (partGreen_integrable ho hp w).mono_measure
    (Measure.prod_mono (le_refl _) (Measure.restrict_le_self (s := U)))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (partGreen U w) (volume.restrict U) from i.integral_prod_right)
    (ae_of_all _ (partGreen_nonneg _ _))]
  unfold partGreen
  rw [← integral_prod_symm _ i,ofReal_integral_eq_lintegral_ofReal i
    (ae_of_all _ fun _ => part_nonneg _ _ _ _),
    lintegral_prod _ i.aemeasurable.ennreal_ofReal]

theorem partGreen_bound (ho : IsOpen U) (hp : U ≠ univ) (w : X) :
    (∫ y, partGreen U w y) ≤ 4 := by
  have i := partGreen_integrable ho hp w
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 4)).mp
  unfold partGreen
  rw [← integral_prod_symm _ i,ofReal_integral_eq_lintegral_ofReal i
    (ae_of_all _ fun _ => part_nonneg _ _ _ _),
    lintegral_prod _ i.aemeasurable.ennreal_ofReal]
  exact part_lifetime_full ho hp w

noncomputable def partPotential (U : Set X) (f : X → ℝ) (w : X) :=
  ∫ y, partGreen U w y * f y

lemma partPotential_meas (U : Set X) (hf : Measurable f) : Measurable (partPotential U f) :=
  (((partGreen_meas U).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem partPotential_time (ho : IsOpen U) (hp : U ≠ univ) (w : X)
    (hf : Measurable f) (b : ∀ y, |f y| ≤ M) :
    IntegrableOn (fun r => act (partKernel U r) f w) (Ioi 0) volume ∧
    partPotential U f w = ∫ r in Ioi 0, act (partKernel U r) f w := by
  have i : Integrable (uncurry fun r y => partKernel U r w y * f y)
      ((volume.restrict (Ioi 0)).prod volume) :=
    (partGreen_integrable ho hp w).mul_bdd (hf.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun q => b q.2)
  refine ⟨i.integral_prod_left,?_⟩
  unfold partPotential partGreen act
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap i).symm

end LiYau.Interval
