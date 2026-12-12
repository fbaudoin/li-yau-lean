import LiYau.IntervalSine
import LiYau.IntervalHeatPoisson

/-! # Intertwining the Neumann derivative and the sine kernel -/

open Real MeasureTheory Set Filter
namespace LiYau.Interval

variable {t : ℝ} {f : X → ℝ}

theorem sine_derivative (ht : 0 < t) (x : X) :
    ContDiff ℝ 1 (sineRow t x) ∧ ∀ y : X, deriv (sineRow t x) y = -rowFlux t y x := by
  let d := fun (n : ℕ) (z : ℝ) => -(weight n * (decay n t * cosine n z) * flux n x)
  have hc (n : ℕ) : Continuous (d n) := by unfold d cosine; fun_prop
  have hb (n : ℕ) (z : ℝ) : ‖d n z‖ ≤ timeBound 0 t n + timeBound 1 t n := by
    refine le_trans ?_ (fluxTerm_bound n ht 0 x)
    simp only [d,fluxTerm,wave,show ((0:X):ℝ) = 0 by rfl,cosine,mul_zero,cos_zero,mul_one,
      norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) (show ‖cos (freq n * z)‖ ≤ 1 by rw [Real.norm_eq_abs]; exact abs_cos_le_one _))
      (norm_nonneg _)) (norm_nonneg _)
  have h (n : ℕ) (z : ℝ) : HasDerivAt (sineTerm n t x) (d n z) z := by
    unfold sineTerm d flux cosine
    convert (((hasDerivAt_id' z).const_mul (freq n)).sin).const_mul
      (weight n * (decay n t * sin (freq n * x))) using 1
    ring
  have m : Summable (fun n => timeBound 0 t n + timeBound 1 t n) :=
    (timeBound_summable 0 ht).add (timeBound_summable 1 ht)
  have H (z : ℝ) : HasDerivAt (sineRow t x) (∑' n, d n z) z :=
    hasDerivAt_tsum m h hb (sine_summable ht x 0) z
  have e : deriv (sineRow t x) = fun z => ∑' n, d n z := funext fun z => (H z).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun z => (H z).differentiableAt,?_⟩,fun y => ?_⟩
  · rw [e]
    exact continuous_tsum hc m hb
  rw [e]
  exact tsum_neg

theorem heat_slope (ht : 0 < t) (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, slopeD (heat t f) x = ∫ y, rowFlux t y x * f y := by
  obtain ⟨a,b,ca,_,ha,_,_⟩ := row_lifts ht
  have ia : Integrable (fun x => f x • a x) volume :=
    hf.smul_of_top_left (ca.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hc : Continuous (Function.uncurry (kernel t)) :=
    kernel_continuous.comp_continuous (f := fun p => (t,p)) (by fun_prop)
      fun p => ⟨ht,trivial⟩
  have e : ⇑(form.j (∫ x, f x • a x)) =ᵐ[volume] heat t f := by
    rw [← form.j.integral_comp_comm ia]
    simp only [map_smul]
    filter_upwards [(continuous_rows (u := fun x => form.j (a x)) hc ha).2 f hf] with y eq
    exact eq.trans (integral_congr_ae (ae_of_all _ fun x =>
      congrArg (· * f x) (kernel_symm t x y)))
  have g := slopeD_form e
  rw [← grad.integral_comp_comm ia] at g
  simp only [map_smul] at g
  have c : Continuous (Function.uncurry (fun x y : X => rowFlux t x y)) :=
    (continuous_flux ht).comp (f := fun p : X × X => (p.2,p.1)) (by fun_prop)
  have l (x : X) : ⇑(grad (a x)) =ᵐ[volume] (fun y : X => rowFlux t x y) :=
    (slopeD_form (ha x)).symm.trans (kernel_slope ht x)
  exact g.trans ((continuous_rows (u := fun x => grad (a x)) c l).2 f hf)

/-- The sine kernel has zero trace at both ends, so integration by parts
requires no boundary condition on the initial form element. -/
theorem heat_intertwine (ht : 0 < t) (hf : localForm univ f) :
    ∀ᵐ x ∂volume, slopeD (heat t f) x = ∫ y : X, sineRow t x y * slopeD f y := by
  obtain ⟨a,ha⟩ := localForm_lift hf
  have i : Integrable f volume := ((Lp.memLp (form.j a)).integrable (by norm_num)).congr ha
  filter_upwards [heat_slope ht i] with x hx
  obtain ⟨hc,hd⟩ := sine_derivative ht x
  have h := by_parts a _ hc (sine_boundary t x)
  have e : (∫ y : X, deriv (sineRow t x) y * form.j a y) = -(∫ y, rowFlux t y x * f y) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ha] with y he
    rw [hd,he,neg_mul]
  rw [e] at h
  rw [hx,neg_add_eq_zero.mp h]
  exact integral_congr_ae ((slopeD_form ha).symm.mono fun y he => congrArg (_ * ·) he)

end LiYau.Interval
