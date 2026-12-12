import LiYau.TheoremBLarge

/-!
# Lemma `bounded-data`(c), and `P_t g ∈ 𝓕_loc(X)` for all times

* `TKernel.tendsto_P`: bounded pointwise convergence under `P_t` (dominated convergence);
* `TKernel.bounded_data_c`: **Lemma `bounded-data`(c)** (for `Λs ≤ 1`): if `k_n → 0` boundedly,
  then `√Γ(P_s k_n) → 0` a.e.;
* `TKernel.floc_P_all`: `P_t g ∈ 𝓕_loc(X)` for bounded Borel `g` and all `t > 0`
  (Lemma `bounded-data`(b));
* `TKernel.bounded_data_c_all`: Lemma `bounded-data`(c) for all `t > 0`.

(Formerly part of `RLSBounded.lean`, whose other content belonged to the removed Section 5.)
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

set_option linter.unusedSectionVars false

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

/-- Bounded pointwise convergence passes under `P_t`. -/
lemma tendsto_P {t : ℝ} (ht : 0 < t) (x : X) {u : ℕ → X → ℝ} {u0 : X → ℝ}
    (hum : ∀ n, Measurable (u n)) {B : ℝ} (hB : ∀ n y, |u n y| ≤ B)
    (hlim : ∀ y, Tendsto (fun n => u n y) atTop (𝓝 (u0 y))) :
    Tendsto (fun n => ∫ y, G.p t x y * u n y ∂G.μ) atTop (𝓝 (∫ y, G.p t x y * u0 y ∂G.μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => G.p t x y * B)
    (fun n => ((G.p_cont ht x).measurable.mul (hum n)).aestronglyMeasurable)
    ((G.integrable t ht x).mul_const _) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => (hlim y).const_mul _)
  rw [norm_mul, Real.norm_of_nonneg (G.pos t ht x y).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB n y) (G.pos t ht x y).le

/-- **Lemma `bounded-data`(c)**, for `Λs ≤ 1`. -/
theorem bounded_data_c {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {s : ℝ} (hs : 0 < s) (hΛs : Λ * s ≤ 1) {k : ℕ → X → ℝ} (hkm : ∀ n, Measurable (k n))
    {K : ℝ} (hK : ∀ n y, |k n y| ≤ K) (hk0 : ∀ y, Tendsto (fun n => k n y) atTop (𝓝 0)) :
    ∀ᵐ z ∂G.μ, Tendsto (fun n => Real.sqrt (G.Γ (fun z => ∫ y, G.p s z y * k n y ∂G.μ) z))
      atTop (𝓝 0) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hrep := ae_all_iff.2 fun n => G.rep_const hA hΛ hδ hθ hθ4 hθA hLY hs hΛs (hkm n) (hK n) 0
  filter_upwards [hrep, G.Gk_dom hA hΛ hδ hθ hθ4 hθA hLY hs hΛs, G.Gk_nonneg hs] with z hz hd hn
  set Cg := Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt s with hCg
  have hmom := (G.toGradientKernel.moment hA hΛ hδ hLY hs z).2.1
  have hbi : Integrable (fun y => K * (Cg * ((1 + dist z y / Real.sqrt s) * G.p s z y))) G.μ := by
    have : (fun y => K * (Cg * ((1 + dist z y / Real.sqrt s) * G.p s z y))) =
        fun y => K * Cg * G.p s z y + K * Cg / Real.sqrt s * (dist z y * G.p s z y) := by
      funext y; ring
    rw [this]
    exact ((G.integrable s hs z).const_mul _).add (hmom.const_mul _)
  have hGm : Measurable fun y => G.Gk s z y :=
    (G.Gk_meas s hs).comp (measurable_const.prodMk measurable_id)
  have hI : Tendsto (fun n => ∫ y, |k n y - 0| * G.Gk s z y ∂G.μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence
      (fun y => K * (Cg * ((1 + dist z y / Real.sqrt s) * G.p s z y)))
      (F := fun n y => |k n y - 0| * G.Gk s z y) (f := fun _ => (0 : ℝ))
      (fun n => (((hkm n).sub_const 0).abs.mul hGm).aestronglyMeasurable) hbi
      (fun n => by
        filter_upwards [hd, hn] with y hy hy0
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hy0), sub_zero]
        exact mul_le_mul (hK n y) hy hy0 ((abs_nonneg _).trans (hK n y)))
      (ae_of_all _ fun y => by
        have := (((hk0 y).sub_const 0).abs).mul_const (G.Gk s z y)
        simpa using this)
    simpa using this
  exact squeeze_zero (fun n => Real.sqrt_nonneg _) hz hI

/-- `P_t g ∈ 𝓕_loc(X)` for bounded Borel `g`, all `t > 0` (via `P_t = P_s P_{t-s}`, `Λs ≤ 1`). -/
theorem floc_P_all {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hgm : Measurable g) {K : ℝ} (hK : ∀ y, |g y| ≤ K) :
    G.Floc univ (fun z => ∫ y, G.p t z y * g y ∂G.μ) := by
  obtain ⟨s, hs0, hst, hΛs⟩ : ∃ s, 0 < s ∧ s < t ∧ Λ * s ≤ 1 := by
    refine ⟨t / (2 * (Λ * t + 1)), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_nonneg hΛ (mul_self_nonneg t), ht]
    · rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith
  have h := G.floc_P hA hΛ hδ hθ hθ4 hθA hLY hs0 hΛs (G.P_meas (sub_pos.2 hst) hgm)
    (G.P_bound (sub_pos.2 hst) hK)
  have e : (fun z => ∫ y, G.p s z y * (∫ w, G.p (t - s) y w * g w ∂G.μ) ∂G.μ) =
      fun z => ∫ y, G.p t z y * g y ∂G.μ := by
    funext z; rw [G.P_semigroup hs0 (sub_pos.2 hst) hgm hK z, show s + (t - s) = t by ring]
  rwa [e] at h

/-- `√Γ(P_t k_n) → 0` a.e. for all `t > 0`, if `k_n → 0` boundedly. -/
theorem bounded_data_c_all {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {k : ℕ → X → ℝ} (hkm : ∀ n, Measurable (k n))
    {K : ℝ} (hK : ∀ n y, |k n y| ≤ K) (hk0 : ∀ y, Tendsto (fun n => k n y) atTop (𝓝 0)) :
    ∀ᵐ z ∂G.μ, Tendsto (fun n => Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * k n y ∂G.μ) z))
      atTop (𝓝 0) := by
  obtain ⟨s, hs0, hst, hΛs⟩ : ∃ s, 0 < s ∧ s < t ∧ Λ * s ≤ 1 := by
    refine ⟨t / (2 * (Λ * t + 1)), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_nonneg hΛ (mul_self_nonneg t), ht]
    · rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith
  have hts := sub_pos.2 hst
  have h := G.bounded_data_c hA hΛ hδ hθ hθ4 hθA hLY hs0 hΛs
    (k := fun n y => ∫ w, G.p (t - s) y w * k n w ∂G.μ) (fun n => G.P_meas hts (hkm n))
    (K := K) (fun n y => G.P_bound hts (hK n) y)
    (fun y => by simpa using G.tendsto_P hts y hkm hK hk0)
  have e : ∀ n, (fun z => ∫ y, G.p s z y * (∫ w, G.p (t - s) y w * k n w ∂G.μ) ∂G.μ) =
      fun z => ∫ y, G.p t z y * k n y ∂G.μ := fun n => by
    funext z; rw [G.P_semigroup hs0 hts (hkm n) (hK n) z, show s + (t - s) = t by ring]
  simpa only [e] using h

end TKernel

end LiYau
