import LiYau.SobolevWeights

/-! # Absorbing a higher frequency error in a fractional gain estimate -/
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ContDiff
namespace LiYau.Regularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "μ" => (volume : Measure E)
open Metric Set Filter Topology
local notation "H" => Lp ℂ 2 μ

theorem absorb {A : ℕ → ℝ} {B C : ℝ} (p : 0 ≤ B) (q : 0 ≤ C)
    (growth : ∀ n : ℕ, A n ≤ (n + 1 : ℝ) * B)
    (step : ∀ n, A n ≤ C + A (2*n) / 4) (n : ℕ) : A n ≤ 2*C := by
  have b (k n : ℕ) : A n ≤ 2*C + (1/2 : ℝ)^k * ((n + 1 : ℝ) * B) := by
    induction k generalizing n with
    | zero => rw [pow_zero,one_mul]; linarith [growth n]
    | succ k ih =>
      have t := ih (2*n)
      push_cast at t
      rw [pow_succ]
      linarith [step n,show 0 ≤ (1/2 : ℝ)^k * B by positivity]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const ((n + 1 : ℝ) * B)
  simpa using ge_of_tendsto' (t.const_add (2*C)) (fun k => b k n)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem weight_growth_le {δ : ℝ} (d : δ ≤ 1) (s : ℝ) {x : E} {n : ℕ}
    (j : x ∈ closedBall (0 : E) (n : ℝ)) :
    ‖weight (s+δ) x‖ ≤ (n + 1 : ℝ) * ‖weight s x‖ := by
  have l : ‖x‖ ≤ (n : ℝ) := by simpa using j
  have h : (1 + ‖x‖ ^ 2) ^ (δ / 2) ≤ (n : ℝ) + 1 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1 + ‖x‖ ^ 2)
      (show δ / 2 ≤ 1 / 2 by linarith)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [norm_nonneg x]⟩
  simp only [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity :
    0 < (1 + ‖x‖ ^ 2) ^ ((s + δ) / 2)),abs_of_pos (by positivity : 0 < (1 + ‖x‖ ^ 2) ^ (s / 2))]
  rw [add_div,Real.rpow_add (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)


theorem weighted_growth {δ : ℝ} (d : δ ≤ 1) (s : ℝ) (f : H) (n : ℕ) :
    ‖weighted (s+δ) f n‖ ≤ (n + 1 : ℝ) * ‖weighted s f n‖ := by
  let r : ℝ := n + 1
  have p : 0 ≤ r := by unfold r; positivity
  rw [show (n + 1 : ℝ) = ‖r‖ by rw [Real.norm_eq_abs,abs_of_nonneg p],← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_smul r (weighted s f n), (weight_square s f n).coeFn_toLp,
    (weight_square (s+δ) f n).coeFn_toLp,restrictBall_eq f n] with x a b c e
  rw [a,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg p]
  unfold weighted
  rw [b,c,norm_mul,norm_mul,← mul_assoc]
  by_cases j : x ∈ closedBall (0 : E) (n : ℝ)
  · exact mul_le_mul_of_nonneg_right (weight_growth_le d s j) (norm_nonneg _)
  rw [e,indicator_of_notMem j,norm_zero,mul_zero,mul_zero]

theorem gain_of_step {f : H} {s δ C : ℝ} (a : MemSobolev s 2 (f : 𝓢'(E,ℂ)))
    (d : δ ≤ 1) (q : 0 ≤ C)
    (step : ∀ n : ℕ, ‖weighted (s+δ) (𝓕 f) n‖ ≤ C + ‖weighted (s+δ) (𝓕 f) (2*n)‖ / 4) :
    MemSobolev (s+δ) 2 (f : 𝓢'(E,ℂ)) := by
  obtain ⟨B,p,b⟩ := sobolev_iff_bound.mp a
  exact sobolev_of_bound (by positivity : 0 ≤ 2*C) (absorb p q (fun n =>
    (weighted_growth d s _ n).trans (mul_le_mul_of_nonneg_left (b n) (by positivity))) step)

end
end LiYau.Regularity
