import LiYau.IntervalSubHeat

/-! # The trace estimate for the Neumann form -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

lemma interval_indicator_integral (x y : X) (f : ℝ → ℝ) :
    (∫ z : X, (Ioc (x:ℝ) y).indicator f z) = ∫ z in Ioc (x:ℝ) y, f z := by
  rw [integral_interval ((Ioc (x:ℝ) y).indicator f),intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc x.property.1 y.property.2)]

lemma ac_oscillation_le {p : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval p 0 1)
    {a : F} (hd : ∀ᵐ (z : X) ∂volume, deriv p z = grad a z)
    (x y : X) (h : (x:ℝ) ≤ y) :
    (p y - p x)^2 ≤ dist x y * form.energy a a := by
  let S := Ioc (x:ℝ) (y:ℝ)
  let χ := fun z : X => S.indicator (fun _ => (1:ℝ)) z
  have i : MemLp χ 2 volume := by
    have e : χ = (Ioc x y).indicator (fun _ => (1:ℝ)) := by
      ext z
      simp only [χ,S,indicator,mem_Ioc]
      rfl
    rw [e]
    exact (memLp_const (1:ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  let u := i.toLp χ
  have e : ⇑u =ᵐ[volume] χ := i.coeFn_toLp
  have l : ‖u‖^2 = dist x y := by
    rw [norm_sq,Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    refine Eq.trans (integral_congr_ae ?_) ((interval_indicator_integral x y (fun _ => 1)).trans ?_)
    · filter_upwards [e] with z hz
      rw [hz]
      change χ z ^ 2 = χ z
      by_cases k : (z:ℝ) ∈ S <;> simp [χ,k]
    rw [setIntegral_const,smul_eq_mul,mul_one,Measure.real,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  have hs : uIcc (x:ℝ) (y:ℝ) ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact ordConnected_Icc.uIcc_subset x.property y.property
  have b : inner ℝ u (grad a) = p y - p x := by
    rw [L2.inner_def,← (hp.mono hs).integral_deriv_eq_sub,intervalIntegral.integral_of_le h,
      ← interval_indicator_integral]
    apply integral_congr_ae
    filter_upwards [e,hd] with z hz d
    rw [Real.inner_apply,hz,← d]
    change S.indicator (fun _ => (1:ℝ)) z * deriv p z = S.indicator (deriv p) z
    by_cases k : (z:ℝ) ∈ S <;> simp [k]
  rw [← b,← l,energy_self,← mul_pow]
  exact sq_le_sq.mpr ((norm_inner_le_norm (𝕜 := ℝ) u (grad a)).trans (le_abs_self _))

theorem form_oscillation (a : F) :
    ∃ f : X → ℝ, Continuous f ∧ ⇑(form.j a) =ᵐ[volume] f ∧
      ∀ x y, (f y - f x)^2 ≤ dist x y * form.energy a a := by
  obtain ⟨p,hp,e,d⟩ := representative a
  refine ⟨_,acContinuous hp,e,fun x y => ?_⟩
  rcases le_total (x:ℝ) (y:ℝ) with h|h
  · exact ac_oscillation_le hp d x y h
  rw [sub_sq_comm,dist_comm]
  exact ac_oscillation_le hp d y x h

end LiYau.Interval
