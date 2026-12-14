import LiYau.SymbolFirstTest
import LiYau.SymbolBandTests

/-! # Comparison using cutoffs with small integrated cost -/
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
omit [I.Boundaryless] in
theorem tested_comparison {Z : DiffusionSymbol I X} {V T : ℝ} (c : Smooth I (Ioi 0) u)
    (i : 0 < a) (p : a ≤ t) (ht : t ≤ T) (z : ∀ x, u a x ≤ 0)
    {W₀ : ℝ → X → ℝ} (P₀ : ∀ r ∈ Icc a t, ∀ x, 0 ≤ W₀ r x)
    (l : ∀ r ∈ Ioo a t, ∀ {g : X → ℝ} {J : X → ℝ}, A.LiftControl Z g V J →
      CMDiff ∞ g → (∀ x, g x ^ 2 ≤ 1) → ∀ x,
      g x ^ 2 * (timeD u r x - A.operator s (u r) x) - A.pair (u r) (g*g) x ≤
        W₀ r x * (J x))
    (b : ∀ {D}, IsCompact D → ∀ {ε}, 0 < ε → A.EnergyTest Z μ V D univ W₀ a T 0 ε)
    (x : X) : u t x ≤ 0 := by
  have := s.full
  let v := fun r => soft ∘ u r
  have S : Smooth I (Ioi 0) v := fun r hr y =>
    soft_smooth.contMDiff.contMDiffAt.comp (r,y) (c r hr y)
  obtain ⟨D,k,h⟩ := exists_compact_mem_nhds x
  have C := (S.slice (i.trans_le p)).continuous
  have H : ∀ ε : ℝ, 0 < ε → (∫ y in D, v t y ∂μ) ≤ ε*(t-a) := by
    intro ε j
    obtain ⟨g,J,G,K,U,Q,_,tr,cost⟩ := b k j
    let F := fun r => (∫ y, v r y * (g*g) y ∂μ) - ε*(r-a)
    let W := fun r => (∫ y, timeD v r y * (g*g) y ∂μ) - ε
    have T (r) (m : r ∈ Icc a t) : HasDerivAt F (W r) r := by
      simpa only [mul_one] using! (compact_time (μ:=μ) S (i.trans_le m.1) (G.mul G).continuous K.mul_right).sub
        (((hasDerivAt_id' r).sub_const a).const_mul ε)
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
      obtain ⟨E,mE,bE,e⟩ := cost r ⟨m.1,m.2.trans ht⟩
      simp only [sub_zero] at e
      have P (x) : 0 ≤ E x :=
        (mul_nonneg (P₀ r m x) (le_max_right _ _)).trans (e x)
      refine (first_test (A:=A) s (c.slice w) G K (c.time.slice w).continuous mE P ?_).trans bE
      intro x
      rw [interior_Icc] at hr
      exact (l r hr tr G U x).trans ((mul_le_mul_of_nonneg_left (le_max_left _ _)
        (P₀ r m x)).trans (e x))
    have J := L (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
    have Y : F a = 0 := by simp [F,v,soft_zero (z _)]
    rw [Y] at J
    apply le_trans _ (sub_nonpos.mp J)
    rw [← integral_indicator k.measurableSet]
    apply integral_mono ((C.continuousOn.integrableOn_compact k).integrable_indicator k.measurableSet)
      ((C.mul (G.mul G).continuous).integrable_of_hasCompactSupport K.mul_right.mul_left)
    intro y
    by_cases m : y ∈ D
    · simp [m,Q y m]
    rw [indicator_of_notMem m]
    exact mul_nonneg (soft_bounds _).1 (mul_self_nonneg _)
  have N : (∫ y in D, v t y ∂μ) ≤ 0 := by
    have L : Tendsto (fun ε : ℝ => ε*(t-a)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun ε : ℝ => ε*(t-a)) by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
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
