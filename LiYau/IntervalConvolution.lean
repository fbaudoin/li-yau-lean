import LiYau.IntervalKilled

/-! # Convolution of bounded nonnegative kernels on the interval -/

open MeasureTheory Set Filter Topology Function
noncomputable section
namespace LiYau.Interval

abbrev MatrixKernel := X → X → ℝ

def conv (A B : MatrixKernel) (x y : X) := ∫ z, A x z * B z y

structure KernelBound (A : MatrixKernel) (C : ℝ) : Prop where
  meas : Measurable (uncurry A)
  nonneg : ∀ x y, 0 ≤ A x y
  le : ∀ x y, A x y ≤ C

variable {A B D P Q : MatrixKernel} {a b d : ℝ}

namespace KernelBound

lemma pos (h : KernelBound A a) : 0 ≤ a := (h.nonneg 0 0).trans (h.le _ _)

lemma row (h : KernelBound A a) (x : X) : Measurable (A x) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

lemma col (h : KernelBound A a) (x : X) : Measurable (fun z => A z x) :=
  h.meas.comp (measurable_id.prodMk measurable_const)

lemma prod (h : KernelBound A a) (g : KernelBound B b) (x y z : X) :
    ‖A x z * B z y‖ ≤ a*b := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.nonneg _ _) (g.nonneg _ _))]
  exact mul_le_mul (h.le _ _) (g.le _ _) (g.nonneg _ _) h.pos

lemma int (h : KernelBound A a) (g : KernelBound B b) (x y : X) :
    Integrable (fun z => A x z * B z y) volume :=
  (integrable_const (a*b)).mono' (((h.row x).mul (g.col y)).aestronglyMeasurable)
    (ae_of_all _ (h.prod g x y))

lemma comp (h : KernelBound A a) (g : KernelBound B b) : KernelBound (conv A B) (a*b) := by
  constructor
  · have m : Measurable (fun p : (X × X) × X => A p.1.1 p.2 * B p.2 p.1.2) :=
      (h.meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (g.meas.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · exact fun x y => integral_nonneg fun z => mul_nonneg (h.nonneg x z) (g.nonneg z y)
  intro x y
  apply le_trans (integral_mono (h.int g x y) (integrable_const (a*b)) fun z =>
    mul_le_mul (h.le _ _) (g.le _ _) (g.nonneg _ _) h.pos)
  simp

lemma mono (h : KernelBound A a) (g : KernelBound B b) {p q : ℝ}
    (i : KernelBound P p) (j : KernelBound Q q) (e : A ≤ P) (f : B ≤ Q) :
    conv A B ≤ conv P Q :=
  fun x y => integral_mono (h.int g x y) (i.int j x y)
    fun z => mul_le_mul (e x z) (f z y) (g.nonneg _ _) (i.nonneg _ _)

lemma assoc (h : KernelBound A a) (g : KernelBound B b) (k : KernelBound D d) :
    conv (conv A B) D = conv A (conv B D) := by
  funext x y
  have i : Integrable (uncurry fun z w => A x z * B z w * D w y) (volume.prod volume) := by
    refine (integrable_const (a*b*d)).mono'
      ((((h.row x).comp measurable_fst).mul g.meas).mul
        ((k.col y).comp measurable_snd)).aestronglyMeasurable (ae_of_all _ ?_)
    rintro ⟨z,w⟩
    change ‖A x z * B z w * D w y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (h.prod g x w z) ((abs_of_nonneg (k.nonneg w y)).le.trans (k.le w y))
      (norm_nonneg _) (mul_nonneg h.pos g.pos)
  unfold conv
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap i]
  simp_rw [mul_assoc,integral_const_mul]

lemma limit {F G : ℕ → MatrixKernel} (h : ∀ n, KernelBound (F n) a)
    (g : ∀ n, KernelBound (G n) b)
    (e : ∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (A x y)))
    (f : ∀ x y, Tendsto (fun n => G n x y) atTop (𝓝 (B x y))) (x y : X) :
    Tendsto (fun n => conv (F n) (G n) x y) atTop (𝓝 (conv A B x y)) :=
  tendsto_integral_of_dominated_convergence (fun _ => a*b)
    (fun n => ((h n).int (g n) x y).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ ((h n).prod (g n) x y))
    (ae_of_all _ fun z => (e x z).mul (f z y))

end KernelBound

variable {U : Set X} {t s : ℝ}

lemma survive_good (ho : IsOpen U) (n : ℕ) (ht : 0 < t) :
    KernelBound (survive U n t) (∑' i, timeBound 0 t i) :=
  ⟨survive_meas ho n ht,survive_nonneg U n ht,fun x y =>
    (le_abs_self _).trans (survive_bound U n ht x y)⟩

lemma killed_good (ho : IsOpen U) (ht : 0 < t) :
    KernelBound (killed U t) (∑' i, timeBound 0 t i) :=
  ⟨killed_meas U t,killed_nonneg U t,fun x y =>
    (killed_le ho ht x y).trans ((le_abs_self _).trans (kernel_bound ht x y))⟩

lemma killed_le_survive (ho : IsOpen U) (n : ℕ) (ht : 0 < t) :
    killed U t ≤ survive U n t := fun x y =>
  le_of_tendsto (killed_limit ho ht x y)
    ((eventually_ge_atTop n).mono fun _ h => survive_anti ho ht x y h)

end LiYau.Interval
