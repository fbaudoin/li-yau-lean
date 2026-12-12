import LiYau.IntervalClosed
import LiYau.TheoremB

/-! # Joint kernel gradients and the interval instance for Theorem B -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

lemma continuous_flux {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : X × X => rowFlux t p.2 p.1) := by
  have hb : Summable (fun n => timeBound 0 t n + timeBound 1 t n) :=
    (timeBound_summable 0 ht).add (timeBound_summable 1 ht)
  refine continuous_tsum (f := fun n (p : X × X) => fluxTerm n t p.2 p.1)
    ?_ hb (fun n p => fluxTerm_bound n ht p.2 p.1)
  intro n
  unfold fluxTerm wave cosine flux
  fun_prop

lemma column_slope {t : ℝ} (ht : 0 < t) (y : X) :
    ∀ᵐ z ∂volume, slopeD (fun w => kernel t w y) z = rowFlux t y z := by
  rw [show (fun w => kernel t w y) = kernel t y from funext (fun w => kernel_symm t w y)]
  exact kernel_slope ht y

theorem kernel_energy_uniform {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∃ δ > 0, ∀ y y' : X, dist y y' < δ →
      ∫⁻ z, ENNReal.ofReal (gamma (fun w => kernel t w y - kernel t w y') z) ≤
        ENNReal.ofReal ε := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_flux ht)) _ (Real.sqrt_pos.mpr he)
  have H (y) : localForm univ (fun w => kernel t w y) := by
    rw [show (fun w => kernel t w y) = kernel t y from funext (fun w => kernel_symm t w y)]
    exact localForm_iff.mpr (kernel_lift ht y)
  refine ⟨δ,hd,fun y y' hy => ?_⟩
  have E := slopeD_sub (H y) (H y')
  rw [Measure.restrict_univ] at E
  have L : (∫⁻ _ : X, ENNReal.ofReal ε) = ENNReal.ofReal ε := by simp
  refine le_trans (lintegral_mono_ae ?_) L.le
  filter_upwards [E,column_slope ht y,column_slope ht y'] with z e i j
  have H' := h (a := (z,y)) (b := (z,y')) (by simpa [Prod.dist_eq,hd] using hy)
  rw [gamma,e,i,j]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq] at H'
  exact (sq_le_sq.mpr (H'.le.trans (le_abs_self _))).trans (Real.sq_sqrt he.le).le

noncomputable def tKernel : TKernel X where
  toWKernel := weightedKernel
  Gk t z y := |rowFlux t y z|
  Gk_meas _ ht := (continuous_flux ht).abs.measurable
  Gk_version t ht := ae_of_all _ fun y => by
    filter_upwards [column_slope ht y] with z h
    change |rowFlux t y z| = Real.sqrt (gamma (fun w => kernel t w y) z)
    rw [gamma,h,Real.sqrt_sq_eq_abs]
  kernel_ucont _ ht _ _ _ he := by
    obtain ⟨δ,hd,h⟩ := kernel_energy_uniform ht he
    exact ⟨δ,hd,fun y _ y' _ => h y y'⟩
  tk_closed _ ho _ _ _ hf hb ht h := local_closed ho hf hb ht h

end LiYau.Interval
