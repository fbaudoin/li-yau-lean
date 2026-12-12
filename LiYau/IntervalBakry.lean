import LiYau.IntervalOptimal

/-! # The two Bakry–Émery estimates and optimal compact decay for all form data -/

open Real MeasureTheory Set
namespace LiYau.Interval

variable {t C : ℝ} {f : X → ℝ}

theorem gradientBound_iff (ht : 0 < t) (hC : 0 ≤ C) :
    GradientBound t C ↔ ∀ f : X → ℝ, localForm univ f →
      ∀ᵐ x ∂volume, ENNReal.ofReal (√(gamma (heat t f) x)) ≤ ENNReal.ofReal C *
        ∫⁻ y, ENNReal.ofReal (kernel t x y) * ENNReal.ofReal (√(gamma f y)) := by
  unfold GradientBound
  refine forall_congr' fun g => forall_congr' fun hg => ?_
  have e (x : X) :
      (∫⁻ y, ENNReal.ofReal (kernel t x y) * ENNReal.ofReal |slopeD g y|) =
        ENNReal.ofReal (heat t (fun y => |slopeD g y|) x) := by
    rw [heat,ofReal_integral_eq_lintegral_ofReal (heat_abs_slope_integrable ht hg x)
      (ae_of_all _ fun y => mul_nonneg (kernel_pos ht x y).le (abs_nonneg _))]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (kernel_pos ht x y).le).symm
  have p (x : X) : 0 ≤ C * heat t (fun y => |slopeD g y|) x :=
    mul_nonneg hC (integral_nonneg fun y => mul_nonneg (kernel_pos ht x y).le (abs_nonneg _))
  simp only [gamma,sqrt_sq_eq_abs,e,← ENNReal.ofReal_mul hC,ENNReal.ofReal_le_ofReal_iff (p _)]

theorem theoremB_sharp (ht : 0 < t) (hf : localForm univ f) :
    ∀ᵐ x ∂volume, ENNReal.ofReal (√(gamma (heat t f) x)) ≤
      ∫⁻ y, ENNReal.ofReal (kernel t x y) * ENNReal.ofReal (√(gamma f y)) := by
  simpa using (gradientBound_iff ht zero_le_one).mp (optimal_contraction.1 t ht) f hf

theorem gradient_quadratic (ht : 0 < t) (hf : localForm univ f) :
    ∀ᵐ x ∂volume, gamma (heat t f) x ≤ heat t (gamma f) x := by
  filter_upwards [gradient_contraction ht hf] with x h
  have l := (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
    (heat_sq_le (f := fun y => |slopeD f y|) ht (slope_memLp hf).abs x)
  unfold gamma
  simpa only [sq_abs] using l

theorem energy_contraction (ht : 0 < t) (hf : localForm univ f) :
    (∫⁻ x, ENNReal.ofReal (gamma (heat t f) x)) ≤ ∫⁻ x, ENNReal.ofReal (gamma f x) := by
  have i : Integrable (gamma f) volume := (slope_memLp hf).integrable_sq
  have j := (heat_continuous ht i).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  apply le_trans (lintegral_mono_ae ((gradient_quadratic ht hf).mono
    fun _ e => ENNReal.ofReal_le_ofReal e))
  rw [← ofReal_integral_eq_lintegral_ofReal j
    (ae_of_all _ fun x => integral_nonneg fun y => mul_nonneg (kernel_pos ht x y).le (sq_nonneg _)),
    heat_integral ht i,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _)]

/-- The compact decay estimate in the extended integral formulation. -/
theorem compact_decay : IsGreatest
    {r : ℝ | ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, localForm univ f →
      ∀ᵐ x ∂volume, ENNReal.ofReal (√(gamma (heat t f) x)) ≤
        ENNReal.ofReal (K * exp (-(r*t))) *
          ∫⁻ y, ENNReal.ofReal (kernel t x y) * ENNReal.ofReal (√(gamma f y))} (π^2) := by
  refine ⟨?_,?_⟩
  · obtain ⟨K,hK,h⟩ := optimal_decay.1
    exact ⟨K,hK,fun t ht => (gradientBound_iff ht (mul_nonneg hK (exp_pos _).le)).mp (h t ht)⟩
  rintro r ⟨K,hK,h⟩
  exact optimal_decay.2 ⟨K,hK,fun t ht =>
    (gradientBound_iff ht (mul_nonneg hK (exp_pos _).le)).mpr (h t ht)⟩

end LiYau.Interval
