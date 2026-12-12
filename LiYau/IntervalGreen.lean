import LiYau.IntervalKilledSemigroup
import LiYau.IntervalLink
import LiYau.IIKernel

/-! # The Green kernel and the mass identity on balls with uniform decay -/

open MeasureTheory Set Metric Function
namespace LiYau.Interval

variable {U : Set X} {x w : X} {s T θ : ℝ}

lemma survive_joint (ho : IsOpen U) (n : ℕ) :
    Measurable (fun p : ℝ × X × X => survive U n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero =>
    have h : Measurable (fun p : ℝ × X × X => kernel p.1 p.2.1 p.2.2) := by
      unfold kernel
      apply Measurable.tsum
      intro i
      unfold term wave decay cosine
      exact Continuous.measurable (by fun_prop)
    exact h.indicator ((linked_open ho).measurableSet.preimage measurable_snd)
  | succ n ih =>
    have m : Measurable (fun p : (ℝ × X × X) × X =>
        survive U n (p.1.1/2) p.1.2.1 p.2 * survive U n (p.1.1/2) p.2 p.1.2.2) :=
      (ih.comp (f := fun p : (ℝ × X × X) × X => (p.1.1/2,p.1.2.1,p.2)) (by fun_prop)).mul
        (ih.comp (f := fun p : (ℝ × X × X) × X => (p.1.1/2,p.2,p.1.2.2)) (by fun_prop))
    exact (m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem killed_joint (U : Set X) :
    Measurable (fun p : ℝ × X × X => killed U p.1 p.2.1 p.2.2) := by
  classical
  by_cases ho : IsOpen U
  · have e := (Measurable.iInf (survive_joint ho)).indicator
      (measurableSet_Ioi (a := (0:ℝ)) |>.preimage (measurable_fst (β := X × X)))
    convert e using 1
    funext p
    simp [killed,ho,indicator]
  simp [killed,ho]

noncomputable def greenKernel (U : Set X) (w y : X) :=
  ∫ t in Ioi (0:ℝ), killed U t w y

theorem green_meas (U : Set X) : Measurable (uncurry (greenKernel U)) := by
  have m : Measurable (fun q : (X × X) × ℝ => killed U q.2 q.1.1 q.1.2) :=
    (killed_joint U).comp (measurable_snd.prodMk measurable_fst)
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

theorem green_symm (U : Set X) (w y : X) : greenKernel U w y = greenKernel U y w :=
  integral_congr_ae (ae_of_all _ fun t => killed_symm U t w y)

theorem green_nonneg (U : Set X) (w y : X) : 0 ≤ greenKernel U w y :=
  integral_nonneg fun t => killed_nonneg U t w y

def DecayOn (U : Set X) (T θ : ℝ) : Prop :=
  ∀ w ∈ U, ∫ y in U, killed U T w y ≤ θ

theorem lifetime_bound (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) :
    (∫⁻ t in Ioi 0, ∫⁻ y in ball x s, ENNReal.ofReal (killed (ball x s) t w y)) ≤
      ENNReal.ofReal (T / (1 - θ)) :=
  IIKernel.green_mass_of_ck piKernel (fun _ ho _ _ i j z _ y _ => killed_ck ho i j z y)
    hT hθ h hw

theorem green_integrable (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) :
    Integrable (fun p : ℝ × X => killed (ball x s) p.1 w p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (ball x s))) := by
  have m : Measurable (fun p : ℝ × X => killed (ball x s) p.1 w p.2) :=
    (killed_joint _).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  refine ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => killed_nonneg _ _ _ _)).mpr ?_⟩
  rw [lintegral_prod _ m.ennreal_ofReal.aemeasurable]
  exact (lifetime_bound hT hθ h hw).trans_lt ENNReal.ofReal_lt_top

theorem green_mass (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) :
    (∫⁻ y in ball x s, ENNReal.ofReal (greenKernel (ball x s) w y)) =
      ∫⁻ t in Ioi 0, ∫⁻ y in ball x s, ENNReal.ofReal (killed (ball x s) t w y) := by
  have i := green_integrable hT hθ h hw
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (greenKernel (ball x s) w) (volume.restrict (ball x s)) from i.integral_prod_right)
    (ae_of_all _ (green_nonneg _ _))]
  unfold greenKernel
  rw [← integral_prod_symm _ i,ofReal_integral_eq_lintegral_ofReal i
    (ae_of_all _ fun _ => killed_nonneg _ _ _ _),
    lintegral_prod _ i.aemeasurable.ennreal_ofReal]

end LiYau.Interval
