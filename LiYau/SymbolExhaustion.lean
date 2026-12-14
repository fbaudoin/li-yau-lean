import LiYau.SymbolCutoffIff

/-! # One-sided spatial criterion for generalized curvature-dimension -/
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
open LiYau.Interval

/-- A smooth exhaustion with a lower bound for its Laplacian. Only the
horizontal symbol occurs, and the bounds may grow with the exhaustion. -/
theorem bumps_of_exhaustion {C : ℝ} (p : 0 ≤ C) (h : CMDiff ∞ f)
    (k : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (w : ∀ x, 0 ≤ f x ∧ -(C*f x) ≤ A.operator s f x ∧ A.pair f f x ≤ C*(f x)^2) :
    ∃ B, A.Bumps s B := by
  obtain ⟨a,b,j,l⟩ := transition_bounds
  refine ⟨max (C*a+C*b) (C*a^2),fun D d => ?_⟩
  obtain ⟨M,m⟩ := d.exists_bound_of_continuousOn h.continuous.continuousOn
  let r := 4*|M|+1
  have P : 0 < r := by unfold r; positivity
  let g := fun x => ((-1/r) • f) x + 1
  have E (x) : g x = -1/r*f x + 1 := rfl
  have F : CMDiff ∞ ((-1/r) • f) := contMDiff_const.mul h
  have G : CMDiff ∞ g := F.add contMDiff_const
  have O (x) (i : r < f x) : transition (g x) = 0 := by
    apply transition_zero
    rw [E]
    field_simp
    linarith
  have U := threshold_smooth.contMDiff.comp G
  refine ⟨transition ∘ g,U,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (k r)
    intro x hx
    exact le_of_not_gt fun i => hx (O x i)
  · intro x hx
    apply transition_one
    have H := (le_abs_self (f x)).trans ((m x hx).trans (le_abs_self _))
    rw [E]
    field_simp
    unfold r
    linarith
  intro x
  refine ⟨smoothTransition.nonneg _,smoothTransition.le_one _,?_⟩
  by_cases i : f x ≤ r
  · obtain ⟨n,L,V⟩ := w x
    apply threshold_bounds s G p _ _ j l
    · unfold g
      rw [A.op_translate s F,A.op_scale s _ h,Pi.smul_apply,smul_eq_mul]
      field_simp
      linarith only [L,mul_le_mul_of_nonneg_left i p]
    unfold g
    rw [A.shift_energy F,A.pair_scale F h,A.pair_comm _ f,A.pair_scale h h]
    field_simp
    linarith only [V,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n i 2) p]
  have z : transition ∘ g =ᶠ[𝓝 x] fun _ => 0 :=
    (h.continuous.continuousAt.eventually (lt_mem_nhds (not_le.mp i))).mono O
  rw [A.op_congr s U contMDiff_const z,Comparison.op_const,A.pair_congr z]
  have Q : A.pair (fun _ => 0) (fun _ => 0) x = 0 := by
    change VectorForm.horizontal (A.grad (contMDiff_const (c:=(0:ℝ)))) (fun _ => 0) x = _
    simp [VectorForm.horizontal,mvfderiv_const]
  rw [Q,Pi.zero_apply]
  exact ⟨le_max_of_le_right (by positivity),le_max_of_le_right (by positivity)⟩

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
theorem analytic_iff_bumps :
    (A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)) ↔
      ∃ B, A.Bumps s B := by
  constructor
  · intro u
    obtain ⟨_,_,_,a,b,c,L⟩ := (analytic_iff_ly s d q K j cd n y k).mp u
    exact ly_bumps s d q K a b c L
  rintro ⟨B,h⟩
  exact cutoff_analytic s d q K j cd n y k (h.cutoffs s)

theorem exhaustion_analytic {C : ℝ} (u : 0 ≤ C) (h : CMDiff ∞ f)
    (g : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (w : ∀ x, 0 ≤ f x ∧ -(C*f x) ≤ A.operator s f x ∧ A.pair f f x ≤ C*(f x)^2) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  (analytic_iff_bumps s d q K j cd n y k).mpr (bumps_of_exhaustion s u h g w)
end DiffusionSymbol
end
end LiYau
