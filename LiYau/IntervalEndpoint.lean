import LiYau.IntervalGreenTest

/-! # Why fixed-time survival grids need an inner exhaustion -/

open MeasureTheory Set Metric Filter Topology
open scoped Classical
namespace LiYau.Interval

variable {U : Set X} {t : ℝ} {x y : X}

lemma survive_full (hc : IsPreconnected U) (ha : ∀ᵐ z ∂volume, z ∈ U)
    (n : ℕ) (ht : 0 < t) (hx : x ∈ U) (hy : y ∈ U) :
    survive U n t x y = kernel t x y := by
  induction n generalizing t x y with
  | zero =>
    have l : linked U x y := ⟨hx,hc.subset_connectedComponentIn hx Subset.rfl hy⟩
    simp [survive,l]
  | succ n ih =>
    rw [survive]
    refine Eq.trans (integral_congr_ae ?_) ((kernel_semigroup (half_pos ht) (half_pos ht) x y).trans
      (by rw [add_halves]))
    filter_upwards [ha] with z hz
    rw [ih (half_pos ht) hx hz,ih (half_pos ht) hz hy]

theorem killed_full (ho : IsOpen U) (hc : IsPreconnected U) (ha : ∀ᵐ z ∂volume, z ∈ U)
    (ht : 0 < t) (hx : x ∈ U) (hy : y ∈ U) : killed U t x y = kernel t x y :=
  tendsto_nhds_unique (killed_limit ho ht x y)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (survive_full hc ha n ht hx hy).symm))

lemma endpoint_ball_ae : ∀ᵐ x ∂volume, x ∈ ball (1:X) 1 := by
  filter_upwards [interior_ae] with x hx
  rw [mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
  change -1 < (x:ℝ) - 1 ∧ (x:ℝ) - 1 < 1
  constructor <;> linarith [hx.1,hx.2]

lemma endpoint_survival (ht : 0 < t) (hx : x ∈ ball (1:X) 1) :
    act (killed (ball (1:X) 1) t) (fun _ => 1) x = 1 := by
  refine Eq.trans (integral_congr_ae ?_) (kernel_mass ht x)
  filter_upwards [endpoint_ball_ae] with y hy
  rw [mul_one,killed_full isOpen_ball (ball_preconnected _ _) endpoint_ball_ae ht hx hy]

/-- At every positive time, the grid action on one has no continuous
version with the required zero trace at the excluded endpoint. -/
theorem survival_trace_obstruction (ht : 0 < t) :
    ¬ ∃ g : X → ℝ, Continuous g ∧ g 0 = 0 ∧
      g =ᵐ[volume] act (killed (ball (1:X) 1) t) (fun _ => 1) := by
  rintro ⟨g,c,h,e⟩
  have a : g =ᵐ[volume] (fun _ => 1) := by
    filter_upwards [e,endpoint_ball_ae] with y hy i
    exact hy.trans (endpoint_survival ht i)
  have l : EqOn g (fun _ => 1) univ :=
    Measure.eqOn_of_ae_eq (by simpa using a) c.continuousOn continuousOn_const (by simp)
  exact zero_ne_one (h.symm.trans (l (mem_univ _)))

end LiYau.Interval
