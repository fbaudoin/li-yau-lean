import LiYau.FormTimeSmooth

/-! # Interior estimates of arbitrary order in time -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]

omit [MeasurableSpace X] [ProperSpace X] in
lemma cyl_nested {s t r d : ℝ} {z y : X} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h : (t,y) ∈ cyl s z d) : cyl t y r ⊆ cyl s z (r+d) := by
  rintro ⟨l,x⟩ ⟨⟨hl,hl'⟩,hx⟩
  obtain ⟨⟨ht,ht'⟩,hy⟩ := h
  exact ⟨⟨by dsimp at *; nlinarith [mul_nonneg hr hd],hl'.trans ht'⟩,
    mem_closedBall.mpr ((dist_triangle x y z).trans (add_le_add (mem_closedBall.mp hx)
      (mem_closedBall.mp hy)))⟩

theorem SolClass.tower_bound (S : SolClass X) {r₀ C : ℝ} (hphi : S.PHI r₀ C)
    (hC : 1 ≤ C) {K : Set (ℝ × X)} {w : ℕ → ℝ → X → ℝ}
    (hw : ∀ k, S.Sol K (w k) (w (k+1))) {M : ℝ} (hm : ∀ q ∈ K, |w 0 q.1 q.2| ≤ M)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ r₀) (k : ℕ) {s : ℝ} {z : X}
    (hs : cyl s z (k*d) ⊆ K) : |w k s z| ≤ (8 * theta0 3 C / d^2)^k * M := by
  induction k generalizing s z with
  | zero =>
    rw [pow_zero,one_mul]
    exact hm (s,z) (hs (mem_cyl_self (by positivity)))
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hs
    have H := hs
    have hsub : cyl s z d ⊆ K :=
      (cyl_mono hd.le (le_add_of_nonneg_left (by positivity))).trans H
    rw [pow_succ',mul_assoc]
    apply S.dt_bound hphi hC hd hd' (S.sol_mono (hw k) hsub) _ (mem_cyl_self (by positivity))
    rintro ⟨t,y⟩ hy
    exact ih ((cyl_nested (by positivity) hd.le hy).trans hs)

theorem SolClass.limit_bound (S : SolClass X) {r₀ C : ℝ} (hphi : S.PHI r₀ C)
    (hC : 1 ≤ C) {O : Set (ℝ × X)} (ho : IsOpen O)
    {w : ℕ → ℕ → ℝ → X → ℝ} {f : ℕ → ℝ × X → ℝ}
    (hreg : ∀ s z r, 0 < r → cyl s z r ⊆ O →
      ∀ᶠ n in atTop, ∀ k, S.Sol (cyl s z r) (w n k) (w n (k+1)))
    (hl : ∀ k, TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n k q.1 q.2)
      (f k) atTop O) {s r M : ℝ} {z : X} (hr : 0 < r) (hr' : r ≤ r₀)
    (hs : cyl s z r ⊆ O) (hm : ∀ q ∈ cyl s z r, |f 0 q| ≤ M)
    (k : ℕ) (hk : 0 < k) :
    |f k (s,z)| ≤ (8 * theta0 3 C * (k:ℝ)^2 / r^2)^k * M := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let d := r/(k:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ r₀ := (div_le_self hr.le hk').trans hr'
  have e : (k:ℝ)*d = r := by unfold d; field_simp
  rw [show 8 * theta0 3 C * (k:ℝ)^2 / r^2 = 8 * theta0 3 C / d^2 by
    unfold d; rw [div_pow,div_div_eq_mul_div]]
  have hk0 : IsCompact (cyl s z r) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp (hl 0) _ hs hk0
  have H (ε : ℝ) (he : 0 < ε) : |f k (s,z)| ≤ (8 * theta0 3 C / d^2)^k * (M+ε) := by
    apply le_of_tendsto ((hl k).tendsto_at (hs (mem_cyl_self hr.le))).abs
    filter_upwards [hreg s z r hr hs,Metric.tendstoUniformlyOn_iff.mp hU ε he] with n hn hn'
    apply S.tower_bound hphi hC hn _ hd hd' k (by rw [e])
    intro q hq
    have h := hn' q hq
    rw [Real.dist_eq] at h
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hm q hq),abs_lt.mp h])
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [add_zero] using ge_of_tendsto
    ((ht.const_add M).const_mul ((8 * theta0 3 C / d^2)^k))
    (Eventually.mono self_mem_nhdsWithin H)

end LiYau
