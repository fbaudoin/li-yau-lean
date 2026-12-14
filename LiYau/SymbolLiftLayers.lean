import LiYau.SymbolLiftHeight

/-! # First-order criteria on disjoint level bands -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)

variable {A} {Z : DiffusionSymbol I X} {r B C : ℝ}


open LiYau.Interval

/-- The levels may have gaps. Only the sum of widths divided by
the square root of the lift cost has to diverge. -/
theorem lift_of_layers {a W d : ℕ → ℝ} (h : CMDiff ∞ f)
    (k : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (p : ∀ n, 0 < W n) (q : ∀ n, 0 < d n)
    (z : ∀ m n, m < n → a m + W m < a n) (r : ∀ x, ∃ n, f x ≤ a n)
    (l : ∀ b : ℝ, ∃ n : ℕ, b < ∑ i ∈ Finset.range n, W i / d i)
    (t : ∀ n, {x | a n < f x ∧ f x < a n + W n} ⊆
      closure {x | A.LiftCost Z f x 1 (d n ^ 2)}) : A.LiftHeight Z := by
  obtain ⟨B,_,b,_⟩ := transition_bounds
  let v := fun n => W n / d n
  let η := fun n => (d n / W n)^2
  have P (n) : 0 < v n := div_pos (p n) (q n)
  have J (n) : 0 < η n := pow_pos (div_pos (q n) (p n)) _
  have E (n) : η n * W n ^ 2 = d n ^ 2 := by
    unfold η
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (p n).ne')]
  choose g c u m zero one y using fun n => lift_band (A:=A) (Z:=Z) (p n) (J n)
    h (k (a n + W n)) b (by rw [E]; exact t n)
  let w := fun n => v n • g n
  have Y : Shells w v := by
    refine ⟨P,fun n => (u n).smul_left,?_,?_,?_,l⟩
    · intro n x
      exact ⟨mul_nonneg (P n).le (m n x).1,mul_le_of_le_one_right (P n).le (m n x).2⟩
    · intro i j ij x hx
      have U : tsupport (w i) ⊆ {x | f x ≤ a i + W i} := by
        apply closure_minimal _ (k _).isClosed
        intro x hx
        change f x ≤ a i + W i
        exact le_of_not_gt fun H => hx (by simp [w,zero i x H.le])
      have L := lt_of_le_of_lt (show f x ≤ a i + W i from U hx) (z i j ij)
      filter_upwards [h.continuous.continuousAt.eventually (gt_mem_nhds L)] with y hy
      simp [w,one j y (le_of_lt hy)]
    intro x
    obtain ⟨n,i⟩ := r x
    exact ⟨n,subset_tsupport _ (show w n x ≠ 0 by simp [w,one n x i,(P n).ne'])⟩
  apply Y.liftHeight (fun n => contMDiff_const.mul (c n)) (B:=B^2)
  intro n
  apply (y n).mono
  intro x hx
  apply LiftCost.rescale hx (scaled_differential (c n) (v n) x)
  have := p n
  have := q n
  unfold v η
  exact le_of_eq (by field_simp)

/-- A single logarithmic reparametrization permits quadratic cost growth. -/
theorem lift_of_quadratic (h : CMDiff ∞ f) (j : ∀ x, 0 < f x)
    (k : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (b : Dense {x | A.LiftCost Z f x 1 (B*f x^2)}) : A.LiftHeight Z := by
  have c : CMDiff ∞ (Real.log ∘ f) := fun x =>
    (Real.contDiffAt_log.mpr (j x).ne').contMDiffAt.comp x (h x)
  refine ⟨_,B,c,fun r => ?_,b.mono ?_⟩
  · simpa only [Function.comp_apply,Real.log_le_iff_le_exp (j _)] using k (exp r)
  intro x hx
  apply LiftCost.rescale hx (scalar_differential h (Real.differentiableAt_log (j x).ne'))
  rw [Real.deriv_log]
  have := j x
  exact le_of_eq (by field_simp)
end DiffusionSymbol
end
end LiYau
