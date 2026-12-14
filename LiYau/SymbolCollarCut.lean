import LiYau.SymbolCollarSeq

/-! # An exact plateau with a small weighted gradient excess -/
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


/-- The reference slope scales linearly with Λ on every compact collar.
The excess integral can be made arbitrarily small for each continuous weight. -/
def CollarTests (A : DiffusionSymbol I X) (μ : Measure X) (K U : Set X) (Λ : ℝ) : Prop :=
  ∀ {a t ε : ℝ}, 0 < ε → ∀ w : ℝ → X → ℝ,
    ContinuousOn w.uncurry (Icc a t ×ˢ univ) →
    ∃ g : X → ℝ, CMDiff ∞ g ∧ HasCompactSupport g ∧ (∀ x, g x ^ 2 ≤ 1) ∧
      (∀ x ∈ K, g x = 1) ∧ (∀ x ∉ U, x ∉ K → g x = 0) ∧
      (∀ x ∉ U, A.pair g g x = 0) ∧
      ∃ E : X → ℝ, Integrable E μ ∧ (∫ x, E x ∂μ) ≤ ε ∧
        ∀ r ∈ Icc a t, ∀ x, w r x * max (A.pair g g x - Λ^2) 0 ≤ E x

omit [CompleteSpace X] in
set_option maxHeartbeats 800000 in
theorem collar_tests :
    ∃ R : ℝ, 0 < R ∧ ∀ {Λ : ℝ}, 0 < Λ → ∀ {K U : Set X}, IsCompact K → IsOpen U → IsCompact (closure U) →
      Disjoint K U → ∀ χ : X → ℝ, LipschitzWith (Real.toNNReal (R*Λ)) χ →
      (∀ x ∈ K, χ =ᶠ[𝓝 x] 1) → (∀ x ∉ U, x ∉ K → χ =ᶠ[𝓝 x] 0) → A.CollarTests μ K U Λ := by
  obtain ⟨b,_,u,_⟩ := transition_bounds
  have L₀ : Tendsto (fun r : ℝ => 2*r^2*b^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 2*r^2*b^2) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨R₀,r₀,B₀⟩ := (eventually_mem_nhdsWithin.and (L₀.eventually (gt_mem_nhds one_pos))).exists
  refine ⟨R₀,r₀,?_⟩
  intro Λ hΛ
  let R := R₀*Λ
  have r : 0 < R := mul_pos r₀ hΛ
  have B : 2*R^2*b^2 < Λ^2 := by
    unfold R
    linarith only [mul_lt_mul_of_pos_right B₀ (pow_pos hΛ 2)]
  intro K U k o j D χ l e z a t ε p w c
  obtain ⟨v,h,H₁,H₀,i,L⟩ := collar_seq s d k o j r l e z
  let G := (A.dirichlet s).formSlope (A.isClosure s).dominant
  obtain ⟨M,m⟩ := (isCompact_Icc.prod j).exists_bound_of_continuousOn
    (c.mono (prod_mono_right (subset_univ _)))
  have l₁ : Tendsto (fun n => ‖G (h n) - G v‖^2) atTop (𝓝 0) := by
    simpa [G] using ((((A.dirichlet s).formSlope_lipschitz
      (A.isClosure s).dominant).continuous.tendsto v).comp L
      |>.sub (tendsto_const_nhds (x:=G v))).norm.pow 2
  obtain ⟨n,J⟩ := ((l₁.const_mul (2*|M| *b^2)).eventually
    (gt_mem_nhds (by simpa using p : 2*|M| *b^2*0 < ε))).exists
  let f := h n
  let g := transition ∘ f.val
  have C : CMDiff ∞ g := threshold_smooth.contMDiff.comp f.smooth
  have S : tsupport g ⊆ tsupport f.val := by
    apply closure_mono
    intro x hx P
    exact hx (transition_zero (by change f.val x = 0 at P; linarith))
  have F : HasCompactSupport g := f.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) S
  have one (x) (hx : x ∈ K) : g =ᶠ[𝓝 x] 1 := by
    filter_upwards [H₁ n x hx (Set.disjoint_left.mp D hx)] with y hy
    change transition ((h n).val y) = 1
    rw [hy,Pi.one_apply]
    exact transition_one (by norm_num)
  have zero (x) (hx : x ∉ U) (hy : x ∉ K) : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [H₀ n x hx hy] with y H
    change transition ((h n).val y) = 0
    rw [H,Pi.zero_apply]
    exact transition_zero (by norm_num)
  have flat (x) (hx : x ∉ U) : A.pair g g x = 0 := by
    by_cases J : x ∈ K
    · rw [A.pair_congr (one x J)]
      change A.pair (fun _ => 1) (fun _ => 1) x = 0
      simp [pair,mvfderiv_const]
    rw [A.pair_congr (zero x hx J)]
    simp [pair,mvfderiv_zero]
  refine ⟨g,C,F,fun x => ?_,fun x hx => (one x hx).self_of_nhds,
    fun x hx hy => (zero x hx hy).self_of_nhds,flat,?_⟩
  · have u : 0 ≤ g x := smoothTransition.nonneg _
    have v : g x ≤ 1 := smoothTransition.le_one _
    simpa using pow_le_pow_left₀ u v 2
  let E := fun x => |M| * max (A.pair g g x - Λ^2) 0
  have off' (x) (hx : x ∉ tsupport g) : max (A.pair g g x - Λ^2) 0 = 0 := by
    rw [show A.pair g g x = 0 from off (A.grad C) hx,max_eq_right (by linarith [sq_nonneg Λ])]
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
  by_cases P : x ∈ U
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      ((m (a,x) ⟨ha,subset_closure P⟩).trans (le_abs_self _))) (le_max_right _ _)
  simp [E,flat x P,sq_nonneg]
end DiffusionSymbol
end
end LiYau
