import LiYau.IntervalGreen
import LiYau.IntervalKilledDerivative

/-! # Time translation of the interval Green potential -/

open MeasureTheory Set Metric Function Filter Topology
namespace LiYau.Interval
noncomputable section

def potential (U : Set X) (f : X → ℝ) (w : X) :=
  ∫ y in U, greenKernel U w y * f y

variable {U : Set X} {x w : X} {s t T θ M : ℝ} {f g : X → ℝ}

lemma potential_meas (U : Set X) (hf : Measurable f) : Measurable (potential U f) :=
  (((green_meas U).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict U)).measurable

lemma killed_set_action (U : Set X) (t : ℝ) (f : X → ℝ) (w : X) :
    (∫ y in U, killed U t w y * f y) = act (killed U t) f w := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [killed_zero _ (show ¬ linked U w y from fun e => hy e.symm.1),zero_mul]

lemma killed_mass_le (ho : IsOpen U) (ht : 0 < t) (w : X) :
    (∫ y, killed U t w y) ≤ 1 :=
  (integral_mono_of_nonneg (ae_of_all _ (killed_nonneg U t w))
    ((kernel_slice ht w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ (killed_le ho ht w))).trans (kernel_mass ht w).le

lemma killed_action_meas (U : Set X) (t : ℝ) (hf : Measurable f) :
    Measurable (act (killed U t) f) :=
  (((killed_meas U t).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

lemma killed_action_add (ho : IsOpen U) (ht : 0 < t) (hs : 0 < s) (i : Integrable f volume)
    (w : X) : act (killed U (t+s)) f w = act (killed U t) (act (killed U s) f) w := by
  have e : killed U (t+s) = conv (killed U t) (killed U s) :=
    funext fun x => funext (killed_semigroup ho ht hs x)
  rw [e,(killed_good ho ht).act_comp (killed_good ho hs) i]

lemma potential_time (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) (hf : Measurable f) (b : ∀ y, |f y| ≤ M) :
    IntegrableOn (fun r => act (killed (ball x s) r) f w) (Ioi 0) volume ∧
    potential (ball x s) f w = ∫ r in Ioi 0, act (killed (ball x s) r) f w := by
  let U := ball x s
  have i : Integrable (uncurry fun r y => killed U r w y * f y)
      ((volume.restrict (Ioi 0)).prod (volume.restrict U)) :=
    (green_integrable hT hθ h hw).mul_bdd (hf.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun q => b q.2)
  have e (r) : (∫ y in U, killed U r w y * f y) = act (killed U r) f w :=
    killed_set_action _ _ _ _
  constructor
  · exact i.integral_prod_left.congr (ae_of_all _ e)
  unfold potential greenKernel
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap i]
  exact integral_congr_ae (ae_of_all _ e)

lemma shift_tail (t : ℝ) (F : ℝ → ℝ) :
    (∫ r in Ioi 0, F (r+t)) = ∫ r in Ioi t, F r := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi t).indicator F) t]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  simp [indicator]

theorem potential_shift (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (hw : w ∈ ball x s) (cf : Continuous f) (ht : 0 < t) :
    potential (ball x s) f w - potential (ball x s) (act (killed (ball x s) t) f) w =
      ∫ r in (0:ℝ)..t, act (killed (ball x s) r) f w := by
  obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have b (y : X) : |f y| ≤ C := c y trivial
  have i := cf.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  obtain ⟨j,e⟩ := potential_time hT hθ h hw cf.measurable b
  have d := (potential_time hT hθ h hw (killed_action_meas (ball x s) t cf.measurable)
    (fun z => (killed_good isOpen_ball ht).contraction z (killed_mass_le isOpen_ball ht z) b)).2
  rw [e,d,← intervalIntegral.integral_Ioi_sub_Ioi j ht.le,
    ← shift_tail t (fun r => act (killed (ball x s) r) f w)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun _ hr => (killed_action_add isOpen_ball hr ht i w).symm

end
end LiYau.Interval
