import LiYau.SymbolFirstTest

/-! # Comparison with only first derivatives of distance cutoffs -/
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

namespace Comparison
variable [IsLocallyFiniteMeasure μ] {a t B : ℝ} {u : ℝ → X → ℝ}
include s
variable [CompleteSpace X] [μ.Regular]
theorem first_comparison (d : A.SubunitDistance) (c : Smooth I (Ioi 0) u)
    (i : 0 < a) (p : a ≤ t) (z : ∀ x, u a x ≤ 0)
    {W₀ : ℝ → X → ℝ} (C₀ : ContinuousOn W₀.uncurry (Icc a t ×ˢ univ))
    (P₀ : ∀ r ∈ Icc a t, ∀ x, 0 ≤ W₀ r x)
    (l : ∀ r ∈ Ioo a t, ∀ g : X → ℝ, CMDiff ∞ g → (∀ x, g x ^ 2 ≤ 1) → ∀ x,
      g x ^ 2 * (timeD u r x - A.operator s (u r) x) - A.pair (u r) (g*g) x ≤
        W₀ r x * A.pair g g x)
    (b : ∀ r ∈ Icc a t, Integrable (W₀ r) μ ∧ (∫ x, W₀ r x ∂μ) ≤ B) (x : X) : u t x ≤ 0 := by
  have := s.full
  have : Nonempty X := ⟨x⟩
  let v := fun r => soft ∘ u r
  have S : Smooth I (Ioi 0) v := fun r hr y =>
    soft_smooth.contMDiff.contMDiffAt.comp (r,y) (c r hr y)
  obtain ⟨D,k,h⟩ := exists_compact_mem_nhds x
  have C := (S.slice (i.trans_le p)).continuous
  have H : ∀ ε : ℝ, 0 < ε → (∫ y in D, v t y ∂μ) ≤ (ε*B+ε)*(t-a)+ε := by
    intro ε j
    obtain ⟨g,G,K,U,Q,E,mE,bE,e⟩ := first_cut s d k C (fun _ => (soft_bounds _).1) j C₀
    let F := fun r => (∫ y, v r y * (g*g) y ∂μ) - (ε*B+ε)*(r-a)
    let W := fun r => (∫ y, timeD v r y * (g*g) y ∂μ) - (ε*B+ε)
    have T (r) (m : r ∈ Icc a t) : HasDerivAt F (W r) r := by
      simpa only [mul_one] using! (compact_time (μ:=μ) S (i.trans_le m.1) (G.mul G).continuous K.mul_right).sub
        (((hasDerivAt_id' r).sub_const a).const_mul (ε*B+ε))
    have L : AntitoneOn F (Icc a t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=W) (convex_Icc _ _)
        (fun r hr => (T r hr).continuousAt.continuousWithinAt)
        (fun r hr => (T r (interior_subset hr)).hasDerivWithinAt)
      intro r hr
      have m := interior_subset hr
      have w := i.trans_le m.1
      have U₁ : timeD v r = fun y => smoothTransition (u r y)*timeD u r y :=
        funext fun y => ((soft_has _).comp r (timeD_has (c r w y))).deriv
      apply sub_nonpos.mpr
      rw [U₁]
      have I := (b r m).1.const_mul ε
      have P (x) : 0 ≤ ε * W₀ r x + E x := by
        have := P₀ r m x
        exact add_nonneg (by positivity)
          ((mul_nonneg this (le_max_right _ _)).trans (e r m x))
      refine (first_test (A:=A) s (c.slice w) G K (c.time.slice w).continuous (I.add mE) P ?_).trans ?_
      · intro x
        rw [interior_Icc] at hr
        apply (l r hr g G U x).trans
        change _ ≤ ε * W₀ r x + E x
        linarith only [e r m x,mul_le_mul_of_nonneg_left
          (le_max_left (A.pair g g x - ε) 0) (P₀ r m x)]
      erw [integral_add I mE,integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (b r m).2 j.le) bE
    have J := L (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
    have Y : F a = 0 := by simp [F,v,soft_zero (z _)]
    rw [Y] at J
    refine Q.trans (add_le_add (le_trans ?_ (sub_nonpos.mp J)) le_rfl)
    apply integral_mono ((C.mul ((G.mul G).mul (G.mul G)).continuous).integrable_of_hasCompactSupport
      K.mul_right.mul_right.mul_left)
      ((C.mul (G.mul G).continuous).integrable_of_hasCompactSupport K.mul_right.mul_left)
    intro y
    apply mul_le_mul_of_nonneg_left _ (soft_bounds _).1
    change g y * g y * (g y * g y) ≤ g y * g y
    exact mul_le_of_le_one_right (mul_self_nonneg _) (by simpa only [sq] using U y)
  have N : (∫ y in D, v t y ∂μ) ≤ 0 := by
    have L : Tendsto (fun ε : ℝ => (ε*B+ε)*(t-a)+ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun ε : ℝ => (ε*B+ε)*(t-a)+ε) by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    apply ge_of_tendsto L
    filter_upwards [self_mem_nhdsWithin] with ε hε using H ε hε
  have Z (y) : 0 ≤ v t y := (soft_bounds _).1
  have J := (integral_eq_zero_iff_of_nonneg Z (C.continuousOn.integrableOn_compact k)).mp
    (le_antisymm N (integral_nonneg Z))
  have U : v t x = 0 := Measure.eqOn_of_ae_eq (ae_mono (Measure.restrict_mono_set _ interior_subset) J) C.continuousOn continuousOn_const
    (s:=interior D) (by rw [isOpen_interior.interior_eq]; exact subset_closure) (mem_interior_iff_mem_nhds.mpr h)
  exact le_of_not_gt fun r => (soft_pos r).ne' U
end Comparison
end DiffusionSymbol
end
end LiYau
