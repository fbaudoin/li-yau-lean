import LiYau.IntervalPartGreen
import LiYau.IntervalGreenTime

/-! # Translation of the zero-trace Green integral under the part semigroup -/

open MeasureTheory Set Function
namespace LiYau.Interval
variable {U : Set X} {M t : ℝ} {f : X → ℝ}

lemma part_action_joint (U : Set X) (hf : Measurable f) :
    Measurable (fun p : ℝ × X => act (partKernel U p.1) f p.2) := by
  have m : Measurable (fun p : (ℝ × X) × X => partKernel U p.1.1 p.1.2 p.2 * f p.2) :=
    ((part_joint U).comp (f := fun p : (ℝ × X) × X => (p.1.1,p.1.2,p.2)) (by fun_prop)).mul
      (hf.comp measurable_snd)
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma partPotential_bound (ho : IsOpen U) (hp : U ≠ univ) (hf : Measurable f)
    (b : ∀ y, |f y| ≤ M) (w : X) : |partPotential U f w| ≤ 4*M := by
  have i : Integrable (partGreen U w) volume := (partGreen_integrable ho hp w).integral_prod_right
  unfold partPotential
  apply abs_integral_le_integral_abs.trans
  refine le_trans (integral_mono (i.mul_bdd hf.aestronglyMeasurable (ae_of_all _ b)).abs
    (i.mul_const M) ?_) ?_
  · intro y
    simp only [abs_mul,abs_of_nonneg (partGreen_nonneg U w y)]
    exact mul_le_mul_of_nonneg_left (b y) (partGreen_nonneg U w y)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (partGreen_bound ho hp w) ((abs_nonneg _).trans (b w))

lemma part_time_norm (ho : IsOpen U) (hp : U ≠ univ) (hf : Measurable f)
    (b : ∀ y, |f y| ≤ M) (w : X) :
    (∫ r in Ioi (0:ℝ), ‖act (partKernel U r) f w‖) ≤ 4*M := by
  have b' : ∀ y, abs |f y| ≤ M := fun y => by simpa using b y
  obtain ⟨i,e⟩ := partPotential_time ho hp w hf.abs b'
  refine le_trans ?_ ((le_abs_self _).trans (partPotential_bound ho hp hf.abs b' w))
  rw [e]
  apply integral_mono_ae (partPotential_time ho hp w hf b).1.norm i
  apply ae_of_all
  intro r
  simp only [Real.norm_eq_abs,act]
  apply abs_integral_le_integral_abs.trans
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun y => by
    simp only [abs_mul,abs_of_nonneg (part_nonneg _ _ _ _)]))


lemma part_shift_int (ho : IsOpen U) (hp : U ≠ univ) (hf : Measurable f)
    (b : ∀ y, |f y| ≤ M) (ht : 0 < t) (w : X) :
    Integrable (uncurry fun z r => partKernel U t w z * act (partKernel U r) f z)
      ((volume : Measure X).prod (volume.restrict (Ioi 0))) := by
  let G := fun z r => partKernel U t w z * act (partKernel U r) f z
  have m : Measurable (uncurry G) :=
    (((part_good ho ht).row w).comp (measurable_fst (α := X) (β := ℝ))).mul
      ((part_action_joint U hf).comp (f := fun p : X × ℝ => (p.2,p.1)) (measurable_snd.prodMk measurable_fst))
  have i : Integrable (uncurry G)
      ((volume : Measure X).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z =>
      (partPotential_time ho hp z hf b).1.integrable.const_mul (partKernel U t w z),?_⟩
    refine ((part_mass_int ho ht w).mul_const (4*M)).mono'
      (m.norm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    simp only [uncurry,G,norm_mul,integral_const_mul,
      Real.norm_eq_abs,abs_of_nonneg (part_nonneg U t w z)]
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (part_time_norm ho hp hf b z) (part_nonneg _ _ _ _)
  exact i

theorem partPotential_shift (ho : IsOpen U) (hp : U ≠ univ) (hf : Measurable f)
    (b : ∀ y, |f y| ≤ M) (ht : 0 < t) (w : X) :
    partPotential U f w - act (partKernel U t) (partPotential U f) w =
      ∫ r in (0:ℝ)..t, act (partKernel U r) f w := by
  obtain ⟨j,e⟩ := partPotential_time ho hp w hf b
  rw [e,← intervalIntegral.integral_Ioi_sub_Ioi j ht.le,
    ← shift_tail t (fun r => act (partKernel U r) f w)]
  congr 1
  let G := fun z r => partKernel U t w z * act (partKernel U r) f z
  have i : Integrable (uncurry G) ((volume : Measure X).prod (volume.restrict (Ioi 0))) :=
    part_shift_int ho hp hf b ht w
  have a : act (partKernel U t) (partPotential U f) w =
      ∫ z, ∫ r in Ioi (0:ℝ), G z r := by
    apply integral_congr_ae
    apply ae_of_all
    intro z
    unfold G
    simp only [integral_const_mul,(partPotential_time ho hp z hf b).2]
  rw [a,integral_integral_swap i]
  have fi : Integrable f volume := (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ b)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have d : partKernel U (r+t) = conv (partKernel U t) (partKernel U r) := by
    rw [add_comm]
    exact funext fun x => funext (part_semigroup ho ht hr x)
  dsimp only
  rw [d,(part_good ho ht).act_comp (part_good ho hr) fi]
  rfl

end LiYau.Interval
