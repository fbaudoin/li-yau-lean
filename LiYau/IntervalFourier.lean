import LiYau.IntervalSpectrum

/-! # Recovering the form domain from bounded cosine truncations -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval
noncomputable section

def coefficient (u : H) (n : ℕ) := inner ℝ (form.j (mode n)) u / form.mass (mode n) (mode n)

def truncation (u : H) (N : ℕ) : F := ∑ n ∈ Finset.range N, coefficient u n • mode n

lemma truncation_coeff (u : H) {m N : ℕ} (hm : m < N) :
    inner ℝ (form.j (mode m)) (form.j (truncation u N)) = inner ℝ (form.j (mode m)) u := by
  simp only [truncation,map_sum,map_smul,inner_sum,real_inner_smul_right]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
  · exact div_mul_cancel₀ _ (show form.mass (mode m) (mode m) ≠ 0 by rw [mode_norm]; split <;> norm_num)
  intro n _ h
  rw [show inner ℝ (form.j (mode m)) (form.j (mode n)) = 0 from mode_orthogonal h,mul_zero]

lemma graph_inner (a b : F) :
    inner ℝ a b = inner ℝ (form.j a) (form.j b) + form.energy a b := by
  have g := graph_norm (a-b)
  rw [map_sub,energy_self,map_sub,norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real] at g
  have h := graph_norm a
  have k := graph_norm b
  rw [energy_self] at h k
  rw [energy_eq]
  linarith

lemma mode_inner (n : ℕ) (b : F) :
    inner ℝ (mode n) b = (1 + rate n) * inner ℝ (form.j (mode n)) (form.j b) := by
  rw [graph_inner,mode_eigen,add_mul,one_mul]
  change _ + rate n * inner ℝ (form.j b) (form.j (mode n)) = _
  rw [real_inner_comm (form.j b)]

lemma truncation_inner (u : H) {N : ℕ} (a : F)
    (h : ∀ n < N, inner ℝ (form.j (mode n)) (form.j a) = inner ℝ (form.j (mode n)) u) :
    inner ℝ (truncation u N) a = ‖truncation u N‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [truncation]
  conv_rhs => lhs; rw [truncation]
  rw [sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun n hn => ?_
  have l := Finset.mem_range.mp hn
  have lmul (v : F) : inner ℝ (coefficient u n • mode n) v = coefficient u n * inner ℝ (mode n) v :=
    real_inner_smul_left (mode n) v (coefficient u n)
  rw [lmul,lmul,mode_inner,mode_inner,h n l,truncation_coeff u l]

lemma truncation_diff (u : H) {m n : ℕ} (h : m ≤ n) :
    ‖truncation u m - truncation u n‖^2 = ‖truncation u n‖^2 - ‖truncation u m‖^2 := by
  rw [norm_sub_sq_real,truncation_inner u _ (fun i hi => truncation_coeff u (hi.trans_le h))]
  ring

lemma truncation_cauchy (u : H) {B : ℝ} (hb : ∀ n, ‖truncation u n‖^2 ≤ B) :
    CauchySeq (truncation u) := by
  let f := fun n => ‖truncation u n‖^2
  have hm : Monotone f := fun _ _ h => sub_nonneg.mp
    ((truncation_diff u h) ▸ sq_nonneg _)
  have bd : BddAbove (range f) := ⟨B,forall_mem_range.mpr hb⟩
  let A := ⨆ n, f n
  have h (m n N : ℕ) (hn : N ≤ m) (hl : m ≤ n) :
      dist (truncation u m) (truncation u n) ≤ √(A - f N) := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),truncation_diff u hl]
    exact sqrt_le_sqrt (sub_le_sub (le_ciSup bd n) (hm hn))
  apply cauchySeq_of_le_tendsto_0 (fun N => √(A - f N))
  · intro m n N hm hn
    rcases le_total m n with l|l
    · exact h m n N hm l
    rw [dist_comm]
    exact h n m N hn l
  simpa only [A,sub_self,sqrt_zero] using ((tendsto_atTop_ciSup hm bd).const_sub A).sqrt

lemma truncation_identify {u : H} {a : F}
    (ha : Tendsto (truncation u) atTop (𝓝 a)) : form.j a = u := by
  by_contra e
  obtain ⟨n,hn⟩ := has_mode (sub_ne_zero.mpr e)
  have l := (form.j.continuous.tendsto a).comp ha
  have p := tendsto_const_nhds (x := form.j (mode n)) |>.inner (𝕜 := ℝ) l
  have d : inner ℝ (form.j (mode n)) (form.j a) = inner ℝ (form.j (mode n)) u :=
    tendsto_nhds_unique p (tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun _ i =>
      (truncation_coeff u i).symm))
  rw [inner_sub_right,d,sub_self] at hn
  exact hn rfl

theorem form_of_truncations (u : H) {B : ℝ} (hb : ∀ n, ‖truncation u n‖^2 ≤ B) :
    ∃ a : F, form.j a = u ∧ ‖a‖^2 ≤ B := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (truncation_cauchy u hb)
  refine ⟨a,truncation_identify ha,le_of_tendsto' (ha.norm.pow 2) hb⟩

end
end LiYau.Interval
