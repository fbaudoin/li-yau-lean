import LiYau.IntervalLocalEstimate

/-! # Spatial gradient stability of regular interval approximations -/

open MeasureTheory Set Metric Filter Topology

namespace LiYau.Interval

/-- At each fixed time, control differences of slopes by uniform errors in
the functions and their time derivatives. -/
theorem slope_stability {K : Set (ℝ × X)} {u v ut vt : ℝ → X → ℝ}
    (hu : localClass.Sol K u ut) (hv : localClass.Sol K v vt)
    {t r M N : ℝ} {z : X} (hr : 0 < r) (hs : {t} ×ˢ ball z (2*r) ⊆ K)
    (hm : ∀ x ∈ ball z (2*r), |u t x - v t x| ≤ M)
    (hn : ∀ x ∈ ball z (2*r), |ut t x - vt t x| ≤ N) :
    ∀ᵐ x ∂volume.restrict (ball z r),
      |slopeD (u t) x - slopeD (v t) x| ≤ 8 * (M/r + r*N) := by
  have hd : localClass.Sol K (fun t x => u t x - v t x) (fun t x => ut t x - vt t x) := by
    simpa only [neg_one_mul,add_zero,sub_eq_add_neg] using localClass.sol_sub hu hv
  have H := poisson_estimate r z r hr le_rfl _ _ M N
    (localClass.slice hd t _ isOpen_ball hs) hm hn
  have hs' : {t} ×ˢ ball z r ⊆ K :=
    (Set.prod_mono (Subset.refl ({t} : Set ℝ)) (ball_subset_ball (x := z) (by linarith : r ≤ 2*r))).trans hs
  have hf : localForm (ball z r) (fun x => u t x - v t x) :=
    localClass.sol_Floc hd t _ isOpen_ball hs'
  have hg : localForm (ball z r) (v t) := localClass.sol_Floc hv t _ isOpen_ball hs'
  change ∀ᵐ x ∂volume.restrict (ball z r),
    Real.sqrt (gamma (fun x => u t x - v t x) x) ≤ _ at H
  filter_upwards [H,slopeD_add hf hg] with x hx e
  simp only [sub_add_cancel] at e
  rw [e,add_sub_cancel_right]
  rwa [gamma,Real.sqrt_sq_eq_abs] at hx

end LiYau.Interval
