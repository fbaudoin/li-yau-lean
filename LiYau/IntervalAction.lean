import LiYau.IntervalKilledSemigroup

/-! # Integration against the interval survival kernels -/

open MeasureTheory Set Filter Topology Function
noncomputable section
namespace LiYau.Interval

def act (A : MatrixKernel) (f : X → ℝ) (x : X) := ∫ y, A x y * f y

variable {A B : MatrixKernel} {a b : ℝ} {f g : X → ℝ} {U : Set X} {t : ℝ}

namespace KernelBound

lemma norm_le (h : KernelBound A a) (x y) : ‖A x y‖ ≤ a := by
  rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg _ _)]
  exact h.le _ _

lemma applied (h : KernelBound A a) (i : Integrable f volume) (x : X) :
    Integrable (fun y => A x y * f y) volume :=
  i.bdd_mul (h.row x).aestronglyMeasurable (ae_of_all _ (h.norm_le x))

lemma act_integrable (h : KernelBound A a) (i : Integrable f volume) :
    Integrable (act A f) volume :=
  ((i.comp_snd (volume : Measure X)).bdd_mul h.meas.aestronglyMeasurable
    (ae_of_all _ fun p => h.norm_le p.1 p.2)).integral_prod_left

lemma act_comp (h : KernelBound A a) (j : KernelBound B b) (i : Integrable f volume) (x : X) :
    act (conv A B) f x = act A (act B f) x := by
  have m : Integrable (uncurry fun z y => A x z * B z y * f y) (volume.prod volume) :=
    (i.comp_snd (volume : Measure X)).bdd_mul
      (((h.row x).comp measurable_fst).mul j.meas).aestronglyMeasurable
      (ae_of_all _ fun p => h.prod j x p.2 p.1)
  unfold act conv
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap m]
  simp_rw [mul_assoc,integral_const_mul]

lemma act_sub (h : KernelBound A a) (i : Integrable f volume) (j : Integrable g volume) (x : X) :
    act A (fun z => f z - g z) x = act A f x - act A g x := by
  unfold act
  simp_rw [mul_sub]
  exact integral_sub (h.applied i x) (h.applied j x)

lemma act_add (h : KernelBound A a) (i : Integrable f volume) (j : Integrable g volume) (x : X) :
    act A (fun z => f z + g z) x = act A f x + act A g x := by
  unfold act
  simp_rw [mul_add]
  exact integral_add (h.applied i x) (h.applied j x)

lemma contraction (h : KernelBound A a) (x : X) (m : (∫ y, A x y) ≤ 1) {C : ℝ}
    (l : ∀ y, |f y| ≤ C) : |act A f x| ≤ C := by
  have i : Integrable (A x) volume := (integrable_const a).mono'
    (h.row x).aestronglyMeasurable (ae_of_all _ (h.norm_le x))
  have p := (abs_nonneg _).trans (l x)
  unfold act
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (i.mul_const C) (ae_of_all _ fun y => ?_))
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left p m
  change |A x y * f y| ≤ A x y * C
  rw [abs_mul,abs_of_nonneg (h.nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (l y) (h.nonneg _ _)

end KernelBound

lemma act_scale (A : MatrixKernel) (r : ℝ) (f : X → ℝ) (x : X) :
    act A (fun y => r*f y) x = r * act A f x := by
  unfold act
  simp_rw [mul_left_comm (A x _) r,integral_const_mul]

lemma survive_mass (ho : IsOpen U) (n : ℕ) (ht : 0 < t) (x : X) :
    (∫ y, survive U n t x y) ≤ 1 :=
  (integral_mono (survive_row ho n ht x) ((kernel_slice ht x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (survive_le U n ht x)).trans (kernel_mass ht x).le

lemma act_survive_limit (ho : IsOpen U) (ht : 0 < t) (i : Integrable f volume) (x : X) :
    Tendsto (fun n => act (survive U n t) f x) atTop (𝓝 (act (killed U t) f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => (∑' j, timeBound 0 t j) * ‖f y‖)
    (fun n => ((survive_good ho n ht).applied i x).aestronglyMeasurable)
    (i.norm.const_mul _) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => (killed_limit ho ht x y).mul_const _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (survive_bound U n ht x y) (norm_nonneg _)

lemma first_action (hc : IsPreconnected U) (hs : tsupport f ⊆ U) {x : X} (hx : x ∈ U) :
    act (survive U 0 t) f x = heat t f x := by
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ U
  · have e : linked U x y := ⟨hx,hc.subset_connectedComponentIn hx (Subset.rfl) hy⟩
    simp [survive,e]
  simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from fun e => hy (hs e))]

lemma act_outside {x : X} (hx : x ∉ U) (n : ℕ) :
    act (survive U n t) f x = 0 := by
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun y => by
    simp [survive_zero n t (show ¬ linked U x y from fun e => hx e.1)]

end LiYau.Interval
