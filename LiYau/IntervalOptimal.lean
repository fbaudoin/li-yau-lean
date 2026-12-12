import LiYau.IntervalDecay
import LiYau.IntervalSpectrum

/-! # Optimal gradient constants and the compact-space conclusion -/

open Real MeasureTheory Set Filter
namespace LiYau.Interval

/-- A real-integral formulation of the gradient estimate at one time. -/
def GradientBound (t C : ℝ) : Prop :=
  ∀ f : X → ℝ, localForm univ f →
    ∀ᵐ x ∂volume, |slopeD (heat t f) x| ≤ C * heat t (fun y => |slopeD f y|) x

lemma first_mode_variation : 0 < ∫ y : X, |slopeD (fun z : X => cosine 1 z) y| := by
  have e := (slopeD_form (f := fun z : X => cosine 1 z) (mode_value 1)).trans (mode_grad 1)
  have c : Continuous (fun y : X => |flux 1 y|) :=
    ((flux_cont 1).comp continuous_subtypeVal).abs
  rw [integral_congr_ae (show (fun y : X => |slopeD (fun z : X => cosine 1 z) y|) =ᵐ[volume]
    (fun y : X => |flux 1 y|) from e.mono fun _ h => congrArg abs h)]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := ⟨1/2,by constructor <;> norm_num⟩) c
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => abs_nonneg _) ?_
  simp [flux,freq,← div_eq_mul_inv,pi_ne_zero]

theorem GradientBound.lower {t C : ℝ} (h : GradientBound t C) (ht : 0 < t) :
    exp (-π^2 * t) ≤ C := by
  let f := fun z : X => cosine 1 z
  let k := fun y => |slopeD f y|
  let a := exp (-π^2 * t)
  have ha : 0 < a := exp_pos _
  have hf : localForm univ f := localForm_iff.mpr ⟨_,mode_value 1⟩
  have e : heat t f = fun z => a * f z := by
    funext z
    simpa [heat,wave,decay,rate,freq,a,f] using kernel_mode ht z 1
  have b : ∀ᵐ x ∂volume, a * k x ≤ C * heat t k x := by
    have d := h f hf
    rw [e] at d
    filter_upwards [d,(gamma_smul a hf).2] with x l m
    have u := congrArg Real.sqrt m
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le,gamma,gamma,
      Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs] at u
    exact u.symm.le.trans l
  have i : Integrable k volume := ((slope_memLp hf).integrable (by norm_num)).abs
  have j : Integrable (heat t k) volume ∧ ∫ y, heat t k y = ∫ y, k y :=
    ⟨(heat_continuous ht i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      heat_integral ht i⟩
  have v := integral_mono_ae (i.const_mul a) (j.1.const_mul C) b
  rw [integral_const_mul,integral_const_mul,j.2] at v
  exact le_of_mul_le_mul_right v first_mode_variation

theorem optimal_contraction : IsLeast {C : ℝ | ∀ t > 0, GradientBound t C} 1 := by
  refine ⟨fun _ ht _ hf => by simpa only [one_mul] using gradient_contraction ht hf,?_⟩
  intro C hC
  by_contra! h
  have ht : 0 < ((1-C)/2) / π^2 := by positivity
  have b := (hC _ ht).lower ht
  rw [neg_mul,mul_div_cancel₀ _ (by positivity : π^2 ≠ 0)] at b
  linarith [Real.add_one_le_exp (-((1-C)/2))]

def gradientRates : Set ℝ :=
  {r | ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0, GradientBound t (K * exp (-(r*t)))}

theorem optimal_decay : IsGreatest gradientRates (π^2) := by
  refine ⟨⟨decayConstant,decayConstant_pos.le,fun t ht _ hf => ?_⟩,?_⟩
  · simpa only [neg_mul] using gradient_decay ht hf
  rintro r ⟨K,hK,h⟩
  by_contra! he
  have ht : 0 < (K+1) / (r-π^2) := by positivity
  have b (t : ℝ) (hp : 0 < t) : exp ((r-π^2)*t) ≤ K := by
    rw [show (r-π^2)*t = -π^2*t - -(r*t) by ring,exp_sub]
    exact (div_le_iff₀ (exp_pos _)).mpr ((h t hp).lower hp)
  have d := b _ ht
  rw [mul_div_cancel₀ _ (sub_pos.mpr he).ne'] at d
  linarith [Real.add_one_le_exp (K+1)]

local instance : IsFiniteMeasure gradientKernel.μ :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure X))

/-- The compact-space spectral conclusion with the explicit first eigenvalue. -/
theorem compact_gradient :
    IsLeast gradientKernel.PositiveEigenvalues (π^2) ∧ IsGreatest gradientRates (π^2) :=
  ⟨first_eigenvalue,optimal_decay⟩

end LiYau.Interval
