import LiYau.IntervalRevKernel
import LiYau.SemigroupPI

/-! # Dyadic survival kernels on relative open subsets of the interval -/

open MeasureTheory Set Filter Topology Metric Function

namespace LiYau.Interval

instance interval_locallyConnected : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hu
  let π := projIcc (0:ℝ) 1 zero_le_one
  have e (y : X) : π y = y := projIcc_of_mem _ y.property
  have h : π ⁻¹' U ∈ 𝓝 (x:ℝ) :=
    continuous_projIcc.continuousAt.preimage_mem_nhds (by rwa [projIcc_of_mem _ x.property])
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨π '' ball (x:ℝ) r,?_,(convex_ball (x:ℝ) r).isPreconnected.image π
    continuous_projIcc.continuousOn,image_subset_iff.mpr hs⟩
  exact mem_of_superset (ball_mem_nhds x hr) fun y hy => ⟨y,hy,e y⟩

variable {U : Set X} {t : ℝ} {x y z : X}

/-- Endpoints belong to the same component of the open set. -/
def linked (U : Set X) (x y : X) := x ∈ U ∧ y ∈ connectedComponentIn U x

lemma linked.symm (h : linked U x y) : linked U y x :=
  ⟨connectedComponentIn_subset U x h.2,by
    rw [← connectedComponentIn_eq h.2]; exact mem_connectedComponentIn h.1⟩

lemma linked.trans (h : linked U x y) (g : linked U y z) : linked U x z :=
  ⟨h.1,by rw [connectedComponentIn_eq h.2]; exact g.2⟩

lemma linked_open (ho : IsOpen U) : IsOpen {p : X × X | linked U p.1 p.2} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨connectedComponentIn U x ×ˢ connectedComponentIn U x,?_,
    ho.connectedComponentIn.prod ho.connectedComponentIn,mem_connectedComponentIn hx,hy⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  exact (linked.symm (show linked U x a from ⟨hx,ha⟩)).trans ⟨hx,hb⟩

noncomputable section
open scoped Classical

def survive (U : Set X) : ℕ → ℝ → X → X → ℝ
  | 0, t, x, y => if linked U x y then kernel t x y else 0
  | n+1, t, x, y => ∫ z, survive U n (t/2) x z * survive U n (t/2) z y

lemma survive_meas (ho : IsOpen U) (n : ℕ) (ht : 0 < t) :
    Measurable (uncurry (survive U n t)) := by
  induction n generalizing t with
  | zero =>
    have hc : Continuous (uncurry (kernel t)) :=
      kernel_continuous.comp_continuous (f := fun q : X × X => (t,q)) (by fun_prop)
        (fun _ => ⟨ht,trivial⟩)
    exact hc.measurable.indicator (linked_open ho).measurableSet
  | succ n ih =>
    have h := ih (half_pos ht)
    have m : Measurable (fun p : (X × X) × X =>
        survive U n (t/2) p.1.1 p.2 * survive U n (t/2) p.2 p.1.2) :=
      (h.comp ((measurable_fst.fst).prodMk measurable_snd)).mul
        (h.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma survive_nonneg (U : Set X) (n : ℕ) (ht : 0 < t) (x y : X) : 0 ≤ survive U n t x y := by
  induction n generalizing t x y with
  | zero => rw [survive]; split; exact (kernel_pos ht x y).le; exact le_rfl
  | succ n ih =>
    rw [survive]
    exact integral_nonneg fun z => mul_nonneg (ih (half_pos ht) _ _) (ih (half_pos ht) _ _)

lemma survive_zero (n : ℕ) (t : ℝ) (h : ¬ linked U x y) : survive U n t x y = 0 := by
  induction n generalizing t x y with
  | zero => simp [survive,h]
  | succ n ih =>
    rw [survive]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro z
    change survive U n (t/2) x z * survive U n (t/2) z y = 0
    by_cases hz : linked U x z
    · rw [ih _ (fun g => h (hz.trans g)),mul_zero]
    rw [ih _ hz,zero_mul]

lemma kernel_column (ht : 0 < t) (y : X) : Continuous (fun z => kernel t z y) :=
  (kernel_slice ht y).congr fun z => kernel_symm t y z

theorem survive_le (U : Set X) (n : ℕ) (ht : 0 < t) (x y : X) :
    survive U n t x y ≤ kernel t x y := by
  induction n generalizing t x y with
  | zero => rw [survive]; split; exact le_rfl; exact (kernel_pos ht x y).le
  | succ n ih =>
    have h := half_pos ht
    rw [survive]
    have eq := kernel_semigroup h h x y
    rw [add_halves] at eq
    refine le_trans (integral_mono_of_nonneg ?_
      (((kernel_slice h x).mul (kernel_column h y)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ?_) eq.le
    · exact ae_of_all _ fun z => mul_nonneg (survive_nonneg U n h x z) (survive_nonneg U n h z y)
    exact ae_of_all _ fun z => mul_le_mul (ih h x z) (ih h z y)
      (survive_nonneg U n h z y) (kernel_pos h x z).le

lemma survive_bound (U : Set X) (n : ℕ) (ht : 0 < t) (x y : X) :
    ‖survive U n t x y‖ ≤ ∑' i, timeBound 0 t i := by
  rw [Real.norm_eq_abs,abs_of_nonneg (survive_nonneg U n ht x y)]
  exact (survive_le U n ht x y).trans ((le_abs_self _).trans (kernel_bound ht x y))

lemma survive_product (ho : IsOpen U) (n : ℕ) (ht : 0 < t) (x y : X) :
    Integrable (fun z => survive U n t x z * survive U n t z y) volume := by
  have m := survive_meas ho n ht
  have i : Integrable (fun z => survive U n t z y) volume :=
    ((kernel_column ht y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
      (m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        change ‖survive U n t z y‖ ≤ kernel t z y
        rw [Real.norm_eq_abs,abs_of_nonneg (survive_nonneg U n ht z y)]
        exact survive_le U n ht z y)
  exact i.bdd_mul (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (survive_bound U n ht x))

theorem survive_anti (ho : IsOpen U) (ht : 0 < t) (x y : X) :
    Antitone (fun n => survive U n t x y) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing t x y with
  | zero =>
    by_cases h : linked U x y
    · simpa only [survive,ite_eq_left h] using survive_le U 1 ht x y
    rw [survive_zero _ _ h,survive_zero _ _ h]
  | succ n ih =>
    have h := half_pos ht
    change (∫ z, survive U (n+1) (t/2) x z * survive U (n+1) (t/2) z y) ≤
      ∫ z, survive U n (t/2) x z * survive U n (t/2) z y
    exact integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg
      (survive_nonneg U (n+1) h x z) (survive_nonneg U (n+1) h z y))
      (survive_product ho n h x y) (ae_of_all _ fun z =>
        mul_le_mul (ih h x z) (ih h z y) (survive_nonneg U (n+1) h z y)
          (survive_nonneg U n h x z))

end
end LiYau.Interval
