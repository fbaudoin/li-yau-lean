import LiYau.IntervalFourier

/-! # A one-sided semigroup criterion for membership in the Neumann form -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

lemma truncation_pair (u : H) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (v : H) :
    inner ℝ (P t (form.j (truncation u N))) v =
      ∑ n ∈ Finset.range N, coefficient u n * decay n t * inner ℝ (form.j (mode n)) v := by
  simp only [truncation,map_sum,map_smul,sum_inner]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [P_mode ht,real_inner_smul_left,real_inner_smul_left,mul_assoc]

lemma truncation_loss (u : H) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let a := form.j (truncation u N)
    ‖a‖^2 - inner ℝ (P t a) a ≤ ‖u‖^2 - inner ℝ (P t u) u := by
  let a := form.j (truncation u N)
  have e (s : ℝ) (hs : 0 ≤ s) : inner ℝ (P s a) u = inner ℝ (P s a) a := by
    unfold a
    rw [truncation_pair u N hs,truncation_pair u N hs]
    exact Finset.sum_congr rfl fun n hn => by rw [truncation_coeff u (Finset.mem_range.mp hn)]
  have l := e 0 le_rfl
  rw [P_zero,real_inner_self_eq_norm_sq] at l
  have b : inner ℝ (P t (a-u)) (a-u) ≤ ‖a-u‖^2 := by
    refine (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) (P t (a-u)) (a-u)).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (P_norm_le _ _) (norm_nonneg _)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,e t ht,
    ← symmetric_P u a ht,real_inner_comm (P t a) u,e t ht,norm_sub_sq_real,l] at b
  change ‖a‖^2 - inner ℝ (P t a) a ≤ _
  linarith

lemma truncation_energy (u : H) (N : ℕ) (v : F) :
    form.energy (truncation u N) v =
      ∑ n ∈ Finset.range N, coefficient u n * rate n * inner ℝ (form.j (mode n)) (form.j v) := by
  change form.energy.flip v (truncation u N) = _
  simp only [truncation,map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mode_eigen,mul_assoc]
  change _ * (_ * inner ℝ (form.j v) (form.j (mode n))) = _
  rw [real_inner_comm (form.j v)]

lemma truncation_limit (u : H) (N : ℕ) :
    let a := truncation u N
    Tendsto (fun t => (‖form.j a‖^2 - inner ℝ (P t (form.j a)) (form.j a)) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (form.energy a a)) := by
  let a := truncation u N
  let g := fun t => ∑ n ∈ Finset.range N,
    coefficient u n * decay n t * inner ℝ (form.j (mode n)) (form.j a)
  have e (t : ℝ) (ht : 0 ≤ t) : inner ℝ (P t (form.j a)) (form.j a) = g t :=
    truncation_pair u N ht _
  have l := e 0 le_rfl
  rw [P_zero,real_inner_self_eq_norm_sq] at l
  have d : HasDerivAt g (-form.energy a a) 0 := by
    rw [show form.energy a a = _ from truncation_energy u N a,← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro n _
    have c : HasDerivAt (decay n) (-rate n) 0 := by
      unfold decay
      simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (-rate n)).exp
    convert (c.const_mul (coefficient u n)).mul_const (inner ℝ (form.j (mode n)) (form.j a))
      using 1
    ring
  have b := d.neg.tendsto_slope_zero_right
  rw [neg_neg] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ∈ Ioi (0:ℝ) at ht
  change t⁻¹ • (-g (0+t) - -g 0) = (‖form.j a‖^2 - inner ℝ (P t (form.j a)) (form.j a)) / t
  rw [zero_add,smul_eq_mul,l,e t (le_of_lt ht)]
  ring

/-- Only a sequence of positive steps tending to zero is needed. -/
theorem form_of_heat_loss (u : H) {C : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0))
    (h : ∀ n, ‖u‖^2 - inner ℝ (P (s n) u) u ≤ s n * C) :
    ∃ a : F, form.j a = u ∧ form.energy a a ≤ C := by
  have hb (N : ℕ) : ‖truncation u N‖^2 ≤ ‖u‖^2 + C := by
    rw [graph_norm]
    apply add_le_add
    · let a := form.j (truncation u N)
      have e : inner ℝ a u = inner ℝ a a := by
        have d (v : H) := truncation_pair u N (t := 0) le_rfl v
        simp only [P_zero] at d
        unfold a
        rw [d,d]
        exact Finset.sum_congr rfl fun n hn => by rw [truncation_coeff u (Finset.mem_range.mp hn)]
      have b := sq_nonneg ‖a-u‖
      rw [norm_sub_sq_real,e,real_inner_self_eq_norm_sq] at b
      change ‖a‖^2 ≤ _
      linarith
    apply le_of_tendsto ((truncation_limit u N).comp hs)
    filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn
    have hp : 0 < s n := hn
    apply (div_le_iff₀ hp).mpr
    rw [mul_comm C]
    exact (truncation_loss u N hp.le).trans (h n)
  obtain ⟨a,e,b⟩ := form_of_truncations u hb
  rw [graph_norm,e] at b
  exact ⟨a,e,by linarith⟩

end LiYau.Interval
