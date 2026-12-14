import LiYau.SymbolStairs

/-! # Cutoffs with nonuniform derivative bounds -/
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
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless]

/-- The derivative costs may grow as long as their reciprocals have
unbounded partial sums. The two costs are Lχ and √Γ(χ). -/
theorem height_of_shells {u : ℕ → X → ℝ} (h : Shells u (fun _ => 1))
    (j : ∀ n, CMDiff ∞ (u n)) {d : ℕ → ℝ} (p : ∀ n, 0 < d n)
    (l : ∀ r : ℝ, ∃ n : ℕ, r < ∑ i ∈ Finset.range n, 1 / d i)
    {C : ℝ} (b : ∀ n x, A.operator s (u n) x ≤ C*d n ∧
      A.pair (u n) (u n) x ≤ C*(d n)^2) :
    A.HasHeight s := by
  let v := fun n => (1 / d n) • u n
  have P (n) : 0 < 1 / d n := one_div_pos.mpr (p n)
  have E (n) : tsupport (v n) = tsupport (u n) := by
    unfold tsupport
    congr 1
    ext x
    simp [v,Function.mem_support,(p n).ne']
  have T : Shells v (fun n => 1 / d n) := by
    refine ⟨P,fun n => ?_,?_,?_,?_,l⟩
    · change IsCompact (tsupport (v n))
      rw [E]
      exact (h.compact n).isCompact
    · intro n x
      exact ⟨mul_nonneg (P n).le (h.bounds n x).1,
        mul_le_of_le_one_right (P n).le (h.bounds n x).2⟩
    · intro m n e x hx
      rw [E] at hx
      filter_upwards [h.nested m n e x hx] with y hy
      simp [v,hy]
    intro x
    simp_rw [E]
    exact h.cover x
  have J (n) : CMDiff ∞ (v n) := contMDiff_const.mul (j n)
  apply T.height s J (B:=C)
  intro n x
  unfold v
  rw [A.op_scale s _ (j n),Pi.smul_apply,smul_eq_mul,
    A.pair_scale (J n) (j n),A.pair_comm _ (u n),A.pair_scale (j n) (j n)]
  have := p n
  constructor
  · apply (mul_le_mul_of_nonneg_left (b n x).1 (P n).le).trans
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b n x).2 (P n).le) (P n).le).trans
  exact le_of_eq (by field_simp)

variable [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include j cd n y k

theorem analytic_iff_height :
    (A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)) ↔ A.HasHeight s := by
  rw [analytic_iff_bumps s d q K j cd n y k]
  exact ⟨fun ⟨_,b⟩ => b.height s,fun h => h.bumps s⟩

theorem linear_shells_analytic {u : ℕ → X → ℝ} (h : Shells u (fun _ => 1))
    (w : ∀ m, CMDiff ∞ (u m)) {C : ℝ} (b : ∀ (m : ℕ) x,
      A.operator s (u m) x ≤ C*(m+1:ℝ) ∧ A.pair (u m) (u m) x ≤ C*(m+1:ℝ)^2) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  apply (analytic_iff_height s d q K j cd n y k).mpr
  exact height_of_shells s h w (d:=fun m => (m+1:ℝ)) (fun _ => by positivity)
    (fun r => (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop r)).exists) b
end DiffusionSymbol
end
end LiYau
