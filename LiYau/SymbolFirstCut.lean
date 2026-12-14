import LiYau.SymbolLocalizedCut
import LiYau.SymbolThreshold

/-! # Approximating intrinsic cutoffs within a fixed compact set -/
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
variable {A} [BorelSpace X] [μ.Regular] [CompleteSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open FormData FormData.IsDirichlet
open Comparison
variable [I.Boundaryless] (d : A.SubunitDistance) {R B M : ℝ}
include d
open LiYau.Interval
variable [IsLocallyFiniteMeasure μ]

omit [MeasurableSpace X] [BorelSpace X] d s [CompleteSpace X] [I.Boundaryless] [LocallyCompactSpace X]
    [SecondCountableTopology X] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem transition_energy (c : CMDiff ∞ f) {b : ℝ} (u : ∀ t, |deriv transition t| ≤ b) :
    A.pair (transition ∘ f) (transition ∘ f) x ≤ A.pair f f x * b^2 := by
  have d := threshold_smooth.contMDiff.comp c
  change VectorForm.horizontal (A.grad d) (transition ∘ f) x ≤ _
  rw [VectorForm.chain _ c threshold_smooth]
  change A.pair (transition ∘ f) f x * _ ≤ _
  rw [A.pair_comm]
  change VectorForm.horizontal (A.grad c) (transition ∘ f) x * _ ≤ _
  rw [VectorForm.chain _ c threshold_smooth,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((u _).trans (le_abs_self _))) (A.pair_nonneg _ _)

set_option maxHeartbeats 1000000 in
/-- A single compact test captures the integral on D up to ε. Its excess
horizontal energy above ε, multiplied by any fixed continuous space-time
weight, admits a time-independent majorant of integral at most ε.
The weight may have arbitrary growth outside compact sets. -/
theorem first_cut [Nonempty X] {D : Set X} (k : IsCompact D) {φ : X → ℝ}
    (l : Continuous φ) (z : ∀ x, 0 ≤ φ x) {a t ε : ℝ} (p : 0 < ε)
    {w : ℝ → X → ℝ} (c : ContinuousOn w.uncurry (Icc a t ×ˢ univ)) :
    ∃ g : X → ℝ, CMDiff ∞ g ∧ HasCompactSupport g ∧ (∀ x, g x ^ 2 ≤ 1) ∧
      (∫ x in D, φ x ∂μ) ≤ (∫ x, φ x * ((g*g)*(g*g)) x ∂μ) + ε ∧
      ∃ E : X → ℝ, Integrable E μ ∧ (∫ x, E x ∂μ) ≤ ε ∧
        ∀ r ∈ Icc a t, ∀ x, w r x * max (A.pair g g x - ε) 0 ≤ E x := by
  obtain ⟨b,_,u,_⟩ := transition_bounds
  have L₀ : Tendsto (fun r : ℝ => 2*r^2*b^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 2*r^2*b^2) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨R,r,B⟩ := (eventually_mem_nhdsWithin.and (L₀.eventually (gt_mem_nhds p))).exists
  let x := Classical.arbitrary X
  obtain ⟨y,Y⟩ := k.isBounded.subset_ball x
  obtain ⟨v,U,h,K,H,e,i,L⟩ := cutoff_seq_radius s d x (by positivity : 0 < |y|+1) r
  let G := (A.dirichlet s).formSlope (A.isClosure s).dominant
  obtain ⟨M,m⟩ := (isCompact_Icc.prod K).exists_bound_of_continuousOn
    (c.mono (prod_mono_right (subset_univ _)))
  obtain ⟨N,n⟩ := k.exists_bound_of_continuousOn l.continuousOn
  have l₁ : Tendsto (fun n => ‖G (h n) - G v‖^2) atTop (𝓝 0) := by
    simpa [G] using ((((A.dirichlet s).formSlope_lipschitz
      (A.isClosure s).dominant).continuous.tendsto v).comp L
      |>.sub (tendsto_const_nhds (x:=G v))).norm.pow 2
  have l₂ : Tendsto (fun n => ‖(A.form μ).j v - (A.form μ).j (h n)‖^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(A.form μ).j v)).sub
      (((A.form μ).j.continuous.tendsto v).comp L)).norm.pow 2
  obtain ⟨j,J,Q⟩ := (((l₁.const_mul (2*|M| *b^2)).eventually
    (gt_mem_nhds (by simpa using p : 2*|M| *b^2*0 < ε))).and
      ((l₂.const_mul (16*|N|)).eventually (gt_mem_nhds (by simpa using p : 16*|N| *0 < ε)))).exists
  let f := h j
  let g := transition ∘ f.val
  have C : CMDiff ∞ g := threshold_smooth.contMDiff.comp f.smooth
  have S : tsupport g ⊆ tsupport f.val := by
    apply closure_mono
    intro x hx P
    exact hx (transition_zero (by change f.val x = 0 at P; linarith))
  have F : HasCompactSupport g := f.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) S
  refine ⟨g,C,F,fun x => ?_,?_,?_⟩
  · have u : 0 ≤ g x := smoothTransition.nonneg _
    have v : g x ≤ 1 := smoothTransition.le_one _
    simpa using pow_le_pow_left₀ u v 2
  · obtain ⟨I,T⟩ := FormData.sq_L2 ((A.form μ).j v - (A.form μ).j f)
      ((Lp.coeFn_sub _ _).trans (e.sub f.ae))
    have Z := (l.mul ((C.mul C).mul (C.mul C)).continuous).integrable_of_hasCompactSupport
      (μ:=μ) F.mul_right.mul_right.mul_left
    apply le_trans _ (add_le_add le_rfl (le_of_lt Q))
    rw [← integral_indicator k.measurableSet]
    change _ ≤ _ + 16*|N| * ‖(A.form μ).j v - (A.form μ).j f‖^2
    rw [← T,← integral_const_mul]
    erw [← integral_add Z (I.const_mul _)]
    apply integral_mono ((l.continuousOn.integrableOn_compact k).integrable_indicator k.measurableSet)
      (Z.add (I.const_mul _))
    intro a
    have H₀ := mul_nonneg (z a) (mul_self_nonneg (g a*g a))
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    by_cases A : a ∈ D
    · rw [indicator_of_mem A,show LiYau.cutoff x (|y|+1) R⁻¹ a = 1 from
        cutoff_one (ball_subset_ball (by linarith [le_abs_self y]) (Y A))]
      by_cases W : 3/4 ≤ f.val a
      · rw [show g a = 1 from transition_one W]
        simp only [mul_one]
        exact le_add_of_nonneg_right (by positivity)
      have V : φ a ≤ |N| := (le_abs_self _).trans ((n a A).trans (le_abs_self _))
      linarith only [V,H₀,mul_le_mul_of_nonneg_left
        (show 1 ≤ 16*(1-f.val a)^2 by nlinarith) (abs_nonneg N)]
    rw [indicator_of_notMem A]
    exact add_nonneg H₀ (by positivity)
  let E := fun x => |M| * max (A.pair g g x - ε) 0
  have off' (x) (hx : x ∉ tsupport g) : max (A.pair g g x - ε) 0 = 0 := by
    rw [show A.pair g g x = 0 from off (A.grad C) hx,max_eq_right (by linarith)]
  have I : Integrable E μ := by
    apply (continuous_const.mul (((A.pair_reg C C).continuous.sub continuous_const).max
      continuous_const)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact F.isCompact
    intro x hx
    by_contra P
    exact hx (by simp [off' x P])
  refine ⟨E,I,?_,fun a ha x => ?_⟩
  · have D := (A.isClosure s).gamma_smooth f.smooth
    have W : A.pair f.val f.val =ᵐ[μ] (A.dirichlet s).formGamma (A.isClosure s).dominant f :=
      D.symm.trans ((A.dirichlet s).localGamma_global (A.isClosure s).dominant f.ae)
    obtain ⟨O,T⟩ := FormData.sq_L2 (G f - G v) (Lp.coeFn_sub _ _)
    apply le_trans _ (le_of_lt J)
    change _ ≤ 2*|M| *b^2 * ‖G f - G v‖^2
    rw [← T,← integral_const_mul]
    apply integral_mono_ae I (O.const_mul _)
    filter_upwards [W,i] with x hx hy
    change A.pair f.val f.val x = (G f x)^2 at hx
    change (G v x)^2 ≤ R^2 at hy
    have T : A.pair g g x ≤ (G f x)^2*b^2 := hx ▸ transition_energy (A:=A) f.smooth u
    change |M| * _ ≤ 2*|M| *b^2*(G f x-G v x)^2
    rw [show 2*|M| *b^2*(G f x-G v x)^2 = |M| *(2*b^2*(G f x-G v x)^2) by ring]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply max_le _ (by positivity)
    linarith only [T,B,mul_le_mul_of_nonneg_right hy (sq_nonneg b),
      mul_nonneg (sq_nonneg (G f x-2*G v x)) (sq_nonneg b)]
  by_cases P : x ∈ tsupport g
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      ((m (a,x) ⟨ha,subset_closure (H _ (S P))⟩).trans (le_abs_self _))) (le_max_right _ _)
  simp [E,off' x P]
end DiffusionSymbol
end
end LiYau
