import LiYau.SobolevTruncate

/-! # Exact Sobolev energies of the truncated data -/
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ContDiff
namespace LiYau.Regularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "μ" => (volume : Measure E)
open Metric Set Filter Topology
local notation "H" => Lp ℂ 2 μ

def weight (s : ℝ) (x : E) : ℂ := ↑((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem weight_growth (s : ℝ) : (weight (E := E) s).HasTemperateGrowth := by
  unfold weight
  fun_prop

theorem weight_square (s : ℝ) (f : H) (n : ℕ) :
    MemLp (fun x => weight s x * restrictBall f n x) 2 μ := by
  have c := (weight_growth (E := E) s).1.continuous
  obtain ⟨B,h⟩ := (isCompact_closedBall (0 : E) (n : ℝ)).exists_bound_of_continuousOn
    c.continuousOn
  refine ((Lp.memLp f).norm.const_mul |B|).mono'
    (c.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [restrictBall_eq f n] with x i
  rw [i,norm_mul]
  by_cases b : x ∈ closedBall (0 : E) (n : ℝ)
  · rw [indicator_of_mem b]
    exact mul_le_mul_of_nonneg_right ((h x b).trans (le_abs_self B)) (norm_nonneg _)
  rw [indicator_of_notMem b,norm_zero,mul_zero]
  positivity

def weighted (s : ℝ) (f : H) (n : ℕ) : H := (weight_square s f n).toLp _

theorem weighted_eq (s : ℝ) (f : H) (n : ℕ) :
    (weighted s f n : 𝓢'(E,ℂ)) =
      smulLeftCLM ℂ (weight s) (restrictBall f n : 𝓢'(E,ℂ)) := by
  ext φ
  rw [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(weight_square s f n).coeFn_toLp] with x h
  simp only [weighted,h,SchwartzMap.smulLeftCLM_apply_apply (weight_growth s),smul_eq_mul]
  ring

theorem bessel_truncate (s : ℝ) (f : H) (n : ℕ) :
    besselPotential E ℂ s (truncate f n : 𝓢'(E,ℂ)) =
      (𝓕⁻ (weighted s (𝓕 f) n) : H) := by
  apply_fun (𝓕 : 𝓢'(E,ℂ) → 𝓢'(E,ℂ)) using Function.LeftInverse.injective
    (g := 𝓕⁻) fourierInv_fourier_eq
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq,
    fourier_fourierInv_eq,weighted_eq,truncate,fourier_fourierInv_eq]
  rfl


theorem truncate_smooth (f : H) (n : ℕ) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ (truncate f n : E → ℂ) =ᵐ[μ] g :=
  smooth_rep _ fun s => ⟨_,bessel_truncate s f n⟩

theorem sobolev_of_bound {f : H} {s C : ℝ} (p : 0 ≤ C)
    (b : ∀ n : ℕ, ‖weighted s (𝓕 f) n‖ ≤ C) :
    MemSobolev s 2 (f : 𝓢'(E,ℂ)) := by
  apply sobolev_limit p _ (truncate_tendsto f)
  intro n
  refine ⟨_,?_,bessel_truncate s f n⟩
  rw [← Lp.norm_fourier_eq,fourier_fourierInv_eq]
  exact b n


theorem weighted_restrict {f g : H} {s : ℝ}
    (a : besselPotential E ℂ s (f : 𝓢'(E,ℂ)) = (g : 𝓢'(E,ℂ))) (n : ℕ) :
    weighted s (𝓕 f) n = restrictBall (𝓕 g) n := by
  have t := fourier_besselPotential_eq_smulLeftCLM_fourier_apply s (f : 𝓢'(E,ℂ))
  rw [a,Lp.fourier_toTemperedDistribution_eq,Lp.fourier_toTemperedDistribution_eq] at t
  have h := weight_eq (𝓕 f) (𝓕 g) (weight_growth s) t.symm
  apply Lp.ext
  filter_upwards [h,(weight_square s (𝓕 f) n).coeFn_toLp,restrictBall_eq (𝓕 f) n,
    restrictBall_eq (𝓕 g) n] with x j k m l
  unfold weighted
  rw [k,m,l]
  by_cases b : x ∈ closedBall (0 : E) (n : ℝ)
  · rw [indicator_of_mem b,indicator_of_mem b,j]
  rw [indicator_of_notMem b,indicator_of_notMem b,mul_zero]

theorem sobolev_iff_bound {f : H} {s : ℝ} :
    MemSobolev s 2 (f : 𝓢'(E,ℂ)) ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖weighted s (𝓕 f) n‖ ≤ C := by
  constructor
  · rintro ⟨g,a⟩
    refine ⟨‖𝓕 g‖,norm_nonneg _,fun n => ?_⟩
    rw [weighted_restrict a]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [restrictBall_eq (𝓕 g) n] with x i
    rw [i]
    by_cases b : x ∈ closedBall (0 : E) (n : ℝ) <;> simp [b]
  rintro ⟨C,p,b⟩
  exact sobolev_of_bound p b

end
end LiYau.Regularity
