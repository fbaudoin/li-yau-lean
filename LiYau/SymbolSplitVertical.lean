import LiYau.SymbolSplitTime
import LiYau.SymbolFirstCut

/-! # Auxiliary energy from bounded overlap and completeness -/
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

variable [IsLocallyFiniteMeasure μ] {Z : DiffusionSymbol I X} {ρ κ R N : ℝ}
omit [I.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compact_energy {B : ℝ} (j : Continuous f) (z : ∀ x, 0 ≤ f x)
    (w : ∀ D, IsCompact D → (∫ x in D, f x ∂μ) ≤ B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  let U := CompactExhaustion.choice X
  have C : AECover μ atTop U := by
    refine ⟨Eventually.of_forall fun x => ?_,fun n => (U.isCompact n).measurableSet⟩
    obtain ⟨n,h⟩ := U.exists_mem x
    exact (eventually_ge_atTop n).mono fun _ i => U.subset i h
  have i (n : ℕ) := j.continuousOn.integrableOn_compact (μ:=μ) (U.isCompact n)
  have L : ∀ᶠ n in atTop, (∫ x in U n, f x ∂μ) ≤ B := by
    exact Eventually.of_forall fun n => w _ (U.isCompact n)
  have m := C.integrable_of_integral_bounded_of_nonneg_ae _ i (ae_of_all _ z) L
  exact ⟨m,le_of_tendsto (C.integral_tendsto_of_countably_generated m) L⟩

variable [CompleteSpace X] [μ.Regular]
include s
theorem split_vertical (d : A.SubunitDistance) {Λ : ℝ} (tr : A.BoundedOverlap Z Λ) (lΛ : 0 ≤ Λ)
    (co : (A.calculus s Z).Commutes) {p : ℝ → X → X → ℝ} (q : SmoothKernel I p)
    (K : (A.dirichlet s).Kernel p) (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (k : 0 ≤ κ) (y : 0 < ρ) :
    Z.VerticalEnergy μ p := by
  intro f j l a T i h
  let c := min (ρ/(2+1000*T)) (1/(1+T*Λ))
  have P := i.trans h
  have m : 0 < c := by unfold c; positivity
  have e : c*(2+1000*T) ≤ 2*ρ := by
    apply le_trans _ (show ρ ≤ 2*ρ by linarith)
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have MΛ : c*T*Λ ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 1+T*Λ)).mp (show c ≤ 1/(1+T*Λ) from min_le_right _ _)
    linarith only [H,m]
  obtain ⟨B,b⟩ := finite_horizontal s K q j l (a/2) T (half_pos i) ((half_lt_self i).trans h)
  let u := evolve μ p f
  have S := evolve_smooth (μ:=μ) q j.continuous l
  refine ⟨((1+1000*T+2*|R| *T+4*κ/c)*B+1) / (c*(a/2)) + 1,fun t ht => ?_⟩
  have H := S.slice (i.trans_le ht.1)
  rcases isEmpty_or_nonempty X with hX|hX
  · have := b a ⟨(half_lt_self i).le,h.le⟩
    have BB : 0 ≤ B := (integral_nonneg (A.pair_nonneg _)).trans this.2
    refine ⟨?_,by rw [integral_of_isEmpty]; positivity⟩
    dsimp only
    rw [show Z.pair (evolve μ p f t) (evolve μ p f t) = 0 from funext (fun x => isEmptyElim x)]
    exact integrable_zero _ _ _
  apply compact_energy (Z.pair_reg H H).continuous (Z.pair_nonneg _)
  intro D kD
  have C : ContinuousOn (fun r => splitWeight A Z T c (u r)).uncurry (Icc (a/2) t ×ˢ univ) := by
    intro x hx
    have L := (half_pos i).trans_le hx.1.1
    exact ((continuousAt_const.mul (A.pair_smooth isOpen_Ioi S _ L _).continuousAt).add
      (continuousAt_const.mul (Z.pair_smooth isOpen_Ioi S _ L _).continuousAt)).continuousWithinAt
  obtain ⟨g,Dg,kg,w,L,E,mE,bE,e₀⟩ := first_cut s d kD (Z.pair_reg H H).continuous
    (Z.pair_nonneg _) one_pos C
  apply L.trans
  refine add_le_add ?_ le_rfl
  have J := split_time s tr lΛ co cd n k m e MΛ S (fun _ => evolve_equation s K q j l) Dg kg w mE bE e₀
    (half_pos i) ((half_lt_self i).trans_le ht.1) ht.2 b
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ J
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [ht.1]) m.le)
    (integral_nonneg (fun x => mul_nonneg (Z.pair_nonneg _ _) (mul_self_nonneg _)))
end DiffusionSymbol
end
end LiYau
