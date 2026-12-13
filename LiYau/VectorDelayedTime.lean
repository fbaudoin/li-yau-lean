import LiYau.VectorOrbitSmooth

/-! # Sharp exponential decay of the time derivative on positive-time tails -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
include B K

omit B K in
theorem shift_deriv {f g : ℝ → ℝ} {a d : ℝ} (p : 0 < s) (h : HasDerivAt g d s)
    (e : ∀ u > 0, f (u+t) = g u + a) : HasDerivAt f d (s+t) := by
  have c : HasDerivAt (fun z => g z + a) d (s+t-t) := by rw [add_sub_cancel_right]; exact h.add_const a
  have b := c.comp_sub_const (s+t) t
  apply b.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by linarith : t < s+t)] with z hz
  exact (congrArg f (sub_add_cancel z t)).symm.trans (e (z-t) (sub_pos.mpr hz))

theorem time_test (w : SubunitDistance V) (j : 0 < s) {a : ℝ} {g v : H₂}
    (h : 0 < t) (e : ⇑g =ᵐ[μ] fun x => (D₁).heat t v x - a) (x : X) :
    HasDerivAt (fun z => ∫ y, p z x y * v y ∂μ) (inner ℝ g (K.rowD 1 s x)) (s+t) := by
  have b := K.pair_derivative j x (v := g) EventuallyEq.rfl
  rw [K.j_formRow _ j] at b
  apply shift_deriv (g := fun z => ∫ y, p z x y * g y ∂μ) (a := a) j b
  intro u l
  rw [shifted_pair B K w l (Lp.memLp _) e, split_pair B K l h, sub_add_cancel]


theorem delayed_time [Nontrivial X] (w : SubunitDistance V)
    (l : IsLeast (form μ V).positiveSpectrum r) (j : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 2*s, ∀ v : H₂, ∀ x, ∃ d : ℝ,
      HasDerivAt (fun z => ∫ y, p z x y * v y ∂μ) d t ∧
        |d| ≤ C * exp (-(r*t)) * ∫ z, |v z| ∂μ := by
  obtain ⟨D,d,b⟩ := heat_lone B K j
  have c : Continuous (K.rowD 1 s) := continuous_iff_continuousAt.mpr fun _ =>
    K.rowD_joint 1 continuousAt_const continuousAt_id j
  obtain ⟨C,m⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  refine ⟨|C| * D * exp (r*(2*s)),by positivity,fun t h v x => ?_⟩
  have z : ‖(D₁).heat s v‖ ≤ D * (∫ z, |v z| ∂μ) := by
    simpa using b _ (Lp.memLp v)
  have p₁ : 0 < t-2*s := sub_pos.mpr h
  obtain ⟨g,u,n,t₁⟩ := centered_decay B K w l p₁ ((D₁).heat s v)
  rw [← (D₁).heat_add p₁.le j.le] at t₁
  have a := time_test B K w j (add_pos p₁ j) t₁ x
  rw [show s + (t - 2*s + s) = t by ring] at a
  refine ⟨_,a,(abs_real_inner_le_norm _ _).trans ?_⟩
  refine (mul_le_mul (n.trans (mul_le_mul_of_nonneg_left z (exp_pos _).le))
    ((m x (mem_univ _)).trans (le_abs_self C)) (norm_nonneg _)
      (by have : 0 ≤ ∫ z, |v z| ∂μ := integral_nonneg (fun _ => abs_nonneg _)
          positivity)).trans_eq ?_
  rw [show -(r*(t-2*s)) = r*(2*s) + -(r*t) by ring,exp_add]
  ring

end
end LiYau.VectorForm
