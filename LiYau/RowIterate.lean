import LiYau.RowNear

/-! # Iterated short-time smoothing with no input supremum in the final bound -/
open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t s M : ℝ} {x y : X} {n : ℕ}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
    {f : X → ℝ}

theorem row_smoothing (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C) (L : G.rowLip R C)
    (hR : 0 < R) :
    ∃ A : ℝ, ∀ (u : ℝ → X → ℝ) (M : ℝ), 0 ≤ M →
      (∀ t > 0, ∀ x, 0 ≤ u t x ∧ u t x ≤ M) →
      (∀ t > 0, Measurable (u t)) → (∀ t > 0, Integrable (u t) G.μ) →
      (∀ t > 0, ∫ y, u t y ∂G.μ ≤ 1) →
      (∀ t > 0, ∀ x, (∫ y, G.p t x y * u t y ∂G.μ) = u (2*t) x) →
      ∀ t > 0, t ≤ R^2 → ∀ x, u t x ≤ A * G.rowWeight t x := by
  obtain ⟨n,hn,a⟩ := rowTail_small hc hC
  obtain ⟨k,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    ).eventually (eventually_ge_atTop (4*C*c^(n+2))) |>.exists
  let A := 2*c^(k+1)
  have cp : 0 ≤ c := by linarith
  have ap : 0 ≤ A := by unfold A; positivity
  refine ⟨A,?_⟩
  intro u M hm b i r l e
  have y (t) (ht : 0 < t) (x) : Integrable (fun z => G.p t x z * u t z) G.μ := by
    apply ((G.integrable _ ht x).mul_const M).mono'
      ((G.integrable _ ht x).aestronglyMeasurable.mul (i t ht).aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (G.pos t ht x z).le (b t ht z).1)]
    exact mul_le_mul_of_nonneg_left (b t ht z).2 (G.pos t ht x z).le
  have q (m : ℕ) (t : ℝ) (ht : 0 < t) (j : t ≤ R^2) (x : X) :
      u t x ≤ (A + M/2^m) * G.rowWeight t x := by
    induction m generalizing t x with
    | zero =>
      rw [pow_zero,div_one]
      exact (b t ht x).2.trans ((le_add_of_nonneg_left ap).trans
        (le_mul_of_one_le_right (add_nonneg ap hm) (G.rowWeight_one t x)))
    | succ m ih =>
      have p := half_pos ht
      have z := (half_le_self ht.le).trans j
      have w := G.row_step hc D hC L hR p z (show 0 ≤ A + M/2^m by positivity)
        (ih _ p z) (fun x => (b _ p x).1) (i _ p) hk hn a (r _ ht) (l _ ht)
        (fun x => by rw [e _ p,two_mul,add_halves]) (y _ p) x
      rw [two_mul (t/2),add_halves] at w
      exact w.trans_eq (by unfold A; rw [pow_succ]; ring)
  intro t ht j x
  have z : Tendsto (fun m : ℕ => M/2^m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have p := (z.const_add A).mul_const (G.rowWeight t x)
  rw [add_zero] at p
  exact ge_of_tendsto' p fun m => q m t ht j x

end ShortTimeKernel
end
end LiYau
