import LiYau.SymbolWeightedTime

/-! # Auxiliary energy from upper bounds on cutoff Laplacians -/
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

open Curvature
variable [I.Boundaryless]

def LaplaceCutoffs (A : DiffusionSymbol I X) (s : SmoothDensity I μ ν) : Prop :=
  ∀ D : Set X, IsCompact D → ∀ ε : ℝ, 0 < ε →
    ∃ g, A.CDTest s g ∧ (∀ x ∈ D, g x = 1) ∧ ∀ x, A.operator s g x ≤ ε

variable [IsLocallyFiniteMeasure μ] {Z : DiffusionSymbol I X} {ρ κ R N : ℝ}
include s
omit [I.Boundaryless] in
theorem test_exhaustion (d : A.LaplaceCutoffs s) {B : ℝ}
    (j : Continuous f) (z : ∀ x, 0 ≤ f x)
    (w : ∀ g, A.CDTest s g → (∫ x, f x * (g*g) x ∂μ) ≤ B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  let U := CompactExhaustion.choice X
  have C : AECover μ atTop U := by
    refine ⟨Eventually.of_forall fun x => ?_,fun n => (U.isCompact n).measurableSet⟩
    obtain ⟨n,h⟩ := U.exists_mem x
    exact (eventually_ge_atTop n).mono fun _ i => U.subset i h
  have i (n : ℕ) := j.continuousOn.integrableOn_compact (μ:=μ) (U.isCompact n)
  have L : ∀ᶠ n in atTop, (∫ x in U n, f x ∂μ) ≤ B := by
    filter_upwards with n
    obtain ⟨g,b,e,_⟩ := d _ (U.isCompact n) 1 one_pos
    rw [← integral_indicator (U.isCompact n).measurableSet]
    apply le_trans _ (w g b)
    apply integral_mono ((i n).integrable_indicator (U.isCompact n).measurableSet)
      ((j.mul (b.1.mul b.1).continuous).integrable_of_hasCompactSupport b.2.1.mul_right.mul_left)
    intro x
    by_cases h : x ∈ U n
    · simp [h,e x h]
    rw [indicator_of_notMem h]
    exact mul_nonneg (z x) (mul_self_nonneg _)
  have m := C.integrable_of_integral_bounded_of_nonneg_ae _ i (ae_of_all _ z) L
  exact ⟨m,le_of_tendsto (C.integral_tendsto_of_countably_generated m) L⟩

theorem vertical_cutoffs {p : ℝ → X → X → ℝ} (q : SmoothKernel I p)
    (K : (A.dirichlet s).Kernel p) (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (k : 0 ≤ κ) (y : 0 < ρ) (d : A.LaplaceCutoffs s) :
    Z.VerticalEnergy μ p := by
  intro f j l a T i h
  let c := ρ/(2+T)
  have P := i.trans h
  have m : 0 < c := by unfold c; positivity
  have e : c*(2+T) ≤ 2*ρ := by
    rw [show c*(2+T) = ρ from div_mul_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨B,b⟩ := finite_horizontal s K q j l (a/2) T (half_pos i) ((half_lt_self i).trans h)
  let u := evolve μ p f
  have S := evolve_smooth (μ:=μ) q j.continuous l
  refine ⟨(1+T+2*|R| *T+2*κ/c)*B / (c*(a/2)),fun t ht => ?_⟩
  have H := S.slice (i.trans_le ht.1)
  apply test_exhaustion s d (Z.pair_reg H H).continuous (Z.pair_nonneg _)
  intro g G
  have J := weighted_time s cd n k m e S (fun _ => evolve_equation s K q j l) G
    (half_pos i) ((half_lt_self i).trans_le ht.1) ht.2 b
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ J
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [ht.1]) m.le)
    (integral_nonneg (fun x => mul_nonneg (Z.pair_nonneg _ _) (mul_self_nonneg _)))
end DiffusionSymbol
end
end LiYau
