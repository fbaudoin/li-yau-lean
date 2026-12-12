import LiYau.IntervalTimeRegularity

/-! # Uniform interior bounds of Gevrey order two in time -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

lemma factorial_growth {B : ℝ} (hb : 0 ≤ B) (k : ℕ) :
    (B * (k:ℝ)^2)^k ≤ (B * Real.exp 1 ^ 2)^k * (k.factorial:ℝ)^2 := by
  have H := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp k (by positivity) k)
  have e : Real.exp (k:ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul,mul_one]
  rw [e] at H
  calc
    _ = B^k * ((k:ℝ)^k)^2 := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ B^k * (Real.exp 1 ^ k * (k.factorial:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H 2) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm]; ring

/-- One bound on a closed cylinder controls all orders on the half-cylinder.
The constants are uniform in space, including at the physical endpoints. -/
theorem time_gevrey {I : Set ℝ} {U : Set X} {u v : ℝ → X → ℝ}
    (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
      u q.1 q.2 = v q.1 q.2)
    {s r M : ℝ} {z : X} (hr : 0 < r) (hs : cyl s z r ⊆ I ×ˢ U)
    (hm : ∀ q ∈ cyl s z r, |v q.1 q.2| ≤ M)
    (k : ℕ) {t : ℝ} {x : X} (hx : (t,x) ∈ cyl s z (r/2)) :
    |iteratedDeriv k (fun l => v l x) t| ≤
      (32 * theta0 3 (Real.exp 2162) / r^2 * Real.exp 1 ^ 2)^k * (k.factorial:ℝ)^2 * M := by
  have hsub : cyl t x (r/2) ⊆ cyl s z r := by
    simpa only [add_halves] using cyl_nested (r := r/2) (by positivity) (half_pos hr).le hx
  have h0 := hm (t,x) (hsub (mem_cyl_self (by positivity)))
  rcases k.eq_zero_or_pos with rfl|hk
  · simpa using h0
  have H := (time_regular hi ho hw hv he).2.2 t x (r/2) M (half_pos hr) (hsub.trans hs)
    (fun q hq => hm q (hsub hq)) k hk
  have hn := theta0_nonneg (b := 3) (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2162))
  rw [show 8 * theta0 3 (Real.exp 2162) * (k:ℝ)^2 / (r/2)^2 =
    32 * theta0 3 (Real.exp 2162) / r^2 * (k:ℝ)^2 by ring] at H
  exact H.trans (mul_le_mul_of_nonneg_right (factorial_growth (by positivity) k)
    ((abs_nonneg _).trans h0))

open scoped ContDiff

/-- Starting with the integrated equation and almost-everywhere nonnegativity,
choose one nonnegative version for every order and every interior cylinder. -/
theorem gevrey_version {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}
    (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hp : ∀ᵐ y ∂(volume : Measure ℝ).prod (volume : Measure X),
      y ∈ I ×ˢ U → 0 ≤ u y.1 y.2) :
    ∃ v : ℝ → X → ℝ, form.Weak I U v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
        u q.1 q.2 = v q.1 q.2) ∧
      (∀ q ∈ I ×ˢ U, 0 ≤ v q.1 q.2) ∧
      (∀ x ∈ U, ContDiffOn ℝ ∞ (fun t => v t x) I) ∧
      (∀ k : ℕ, ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun t => v t q.2) q.1)
        (I ×ˢ U)) ∧
      ∀ (s : ℝ) (z : X) (r : ℝ), 0 < r → cyl s z r ⊆ I ×ˢ U →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∀ q ∈ cyl s z (r/2),
          |iteratedDeriv k (fun t => v t q.2) q.1| ≤
            (32 * theta0 3 (Real.exp 2162) / r^2 * Real.exp 1 ^ 2)^k *
              (k.factorial:ℝ)^2 * M := by
  classical
  obtain ⟨f,hf,he⟩ := continuous_version hi ho hw hp
  let v := fun t x => |f t x|
  have H := (hi.prod ho).measurableSet
  have hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U) := hf.abs
  have eq : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
      u q.1 q.2 = v q.1 q.2 := by
    filter_upwards [he,ae_restrict_of_ae hp,ae_restrict_mem H] with q e h hq
    unfold v
    rw [← e,abs_of_nonneg (h hq)]
  have hv : form.Weak I U v := hw.congr (by
    convert hc.measurable_piecewise (continuousOn_const (c := (0:ℝ))) H using 1
    ext q
    by_cases h : q ∈ I ×ˢ U <;> simp [Set.piecewise,h]) ((ae_restrict_iff' H).mp eq)
  obtain ⟨hs,hj,_⟩ := time_regular hi ho hw hc eq
  refine ⟨v,hv,eq,fun _ _ => abs_nonneg _,hs,hj,?_⟩
  intro s z r hr hsub
  have hk : IsCompact (cyl s z r) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (hc.mono hsub)
  simp only [Real.norm_eq_abs] at hm
  exact ⟨M,(abs_nonneg _).trans (hm (s,z) (mem_cyl_self hr.le)),fun k q hq =>
    time_gevrey hi ho hw hc eq hr hsub hm k hq⟩

end LiYau.Interval
