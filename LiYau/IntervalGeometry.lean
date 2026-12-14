import LiYau.IntervalLink
import LiYau.IIKernel

/-! # Interval ball volumes and scale-independent inequalities -/

open MeasureTheory Set Metric
namespace LiYau.Interval

theorem volume_ball (x : X) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal (min ((x:ℝ)+r) 1 - max ((x:ℝ)-r) 0) := by
  change volume (Subtype.val ⁻¹' ball (x:ℝ) r : Set X) = _
  rw [unitInterval.measurePreserving_subtypeVal.measure_preimage
    isOpen_ball.measurableSet.nullMeasurableSet]
  change (volume.restrict (Icc (0:ℝ) 1)) (ball (x:ℝ) r) = _
  rw [
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc,Measure.restrict_apply isOpen_ball.measurableSet,
    Real.ball_eq_Ioo,Ioo_inter_Ioo,Real.volume_Ioo]

theorem volume_doubling (x : X) (r : ℝ) (hr : 0 < r) :
    volume (ball x (2*r)) ≤ ENNReal.ofReal 2 * volume (ball x r) := by
  rw [volume_ball,volume_ball,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have a := x.property.1
  have b := x.property.2
  simp only [min_def,max_def]
  split_ifs <;> linarith

noncomputable def weakGradientConstant :=
  TKernel.CB (1/2) 1 (thetaA (1/2)) / Real.sqrt 2

lemma weakGradientConstant_pos : 0 < weakGradientConstant := by
  unfold weakGradientConstant TKernel.CB
  apply div_pos _ (by positivity)
  apply lt_of_lt_of_le _ (le_max_left _ _)
  positivity

theorem poincare_all (R : ℝ) (hr : 0 < R) :
    PoincR0 volume gamma localForm R (linkKernel.CPoinc 2 weakGradientConstant) :=
  linkKernel.poincR0_iii geo_step (by norm_num : (1:ℝ) ≤ 2)
    (fun x r h _ => volume_doubling x r h) weakGradientConstant_pos.le
    (fun _ ht _ _ hm _ hb _ => weak_bakry_emery ht hm hb) hr

theorem cheng_yau_all (R : ℝ) (hr : 0 < R) :
    cyKernel.CY R (cyKernel.CCY 2 weakGradientConstant (Real.exp 2162) 1 1) := by
  have h := cyKernel.cheng_yau geo_step (by norm_num : (1:ℝ) ≤ 2)
    (fun x r h _ => volume_doubling x r h) weakGradientConstant_pos.le
    (fun _ ht _ _ hm _ hb _ => weak_bakry_emery ht hm hb) hr hr
    (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2162)) (borel_phi R)
  simpa only [CYKernel.CCY,div_self hr.ne',div_one] using h

/-- The extension axiom of the original IIKernel forces every function
to be Borel, already by taking the empty open set. -/
theorem no_iiKernel (G : IIKernel X .unrestricted) : False := by
  obtain ⟨f,hf⟩ := exists_nonborel
  have h := G.Poisson_ae ∅ _ f _ isOpen_empty (G.Poisson_const ∅ isOpen_empty 0)
    (ae_of_all _ fun _ hx => False.elim hx)
  exact hf (G.Poisson_meas _ _ _ h).1

end LiYau.Interval
