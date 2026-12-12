import LiYau.IntervalPartContinuous

/-! # Cutoff survival and the energy estimate for the zero-trace semigroup -/

open MeasureTheory Set
namespace LiYau.Interval

variable {U V : Set X} {t K : ℝ} {χ f : X → ℝ}

theorem part_duhamel (ho : IsOpen U) (hc : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hs : tsupport χ ⊆ U)
    (h : generatorBound χ K) (ht : 0 < t) (x : X) :
    χ x - t*K ≤ ∫ y in U, partKernel U t x y := by
  obtain ⟨V,hv,hi,hV⟩ := enlarge (isClosed_tsupport χ).isCompact ho hs
  apply (killed_duhamel hv hc hb hi h ht x).trans
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    (fun y hy => killed_zero t (show ¬ linked V x y from fun e => hy e.symm.1)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun y hy => part_zero t (show ¬ linked U x y from fun e => hy e.symm.1))]
  exact integral_mono_of_nonneg (ae_of_all _ (killed_nonneg _ _ _)) (part_mass_int ho ht x)
    (ae_of_all _ fun y => killed_le_part hv hV ht x y ho)

theorem part_energy (ho : IsOpen U) (hv : IsOpen V) (hs : closure U ⊆ V)
    (hf : localForm V f) (ht : 0 < t) :
    (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (partKernel U t x y) *
      ENNReal.ofReal ((f x - f y)^2)) ≤
      ENNReal.ofReal (2*t) * ∫⁻ x in U, ENNReal.ofReal (gamma f x) := by
  apply le_trans _ (killed_energy ho hv hs hf ht)
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (part_le_killed ho ht x y)) _

noncomputable def partPiKernel : PIKernel X where
  toCKernel := cKernel
  pU := partKernel
  pU_meas _ t := (part_joint _).comp (f := fun p : X × X => (t,p)) (by fun_prop)
  pU_nonneg := part_nonneg
  pU_le _ ho _ ht _ y := (part_le_killed ho ht _ y).trans (killed_le ho ht _ y)
  Lb := generatorBound
  duhamel _ ho _ hc hb _ hs _ h _ ht := ae_of_all _ fun x hx => by
    rw [← hx]
    exact part_duhamel ho hc hb hs h ht x
  energy _ _ ho _ hv hs _ hf _ ht := part_energy ho hv hs hf ht

theorem part_lifetime (ho : IsOpen U) (hp : U ≠ univ) (w : X) :
    (∫⁻ t in Ioi 0, ∫⁻ y in U, ENNReal.ofReal (partKernel U t w y)) ≤ ENNReal.ofReal 4 := by
  by_cases hw : w ∈ U
  · have l := IIKernel.green_mass_of_ck_open partPiKernel
      (fun _ hv _ _ i j z _ y _ => part_ck hv i j z y) ho
      (by norm_num : (0:ℝ) < 2) (by norm_num : (1:ℝ)/2 < 1) (fun z _ => part_half_mass ho hp z) hw
    rw [show (2:ℝ) / (1 - 1/2) = 4 by norm_num] at l
    exact l
  simp [fun (t : ℝ) (y : X) => part_zero t (show ¬ linked U w y from fun e => hw e.1)]

end LiYau.Interval
