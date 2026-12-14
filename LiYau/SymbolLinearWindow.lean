import LiYau.SymbolLinearTest

/-! # Comparison for subsolutions with integrable positive part -/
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
theorem linear_comparison (d : A.LaplaceCutoffs s) (c : Smooth I (Ioi 0) u)
    (i : 0 < a) (p : a ≤ t) (z : ∀ x, u a x ≤ 0)
    (l : ∀ r ∈ Icc a t, ∀ x, timeD u r x ≤ A.operator s (u r) x)
    (b : ∀ r ∈ Icc a t, Integrable (fun x => max (u r x) 0) μ ∧
      (∫ x, max (u r x) 0 ∂μ) ≤ B) (x : X) : u t x ≤ 0 := by
  have := s.full
  let v := fun r => soft ∘ u r
  have S : Smooth I (Ioi 0) v := fun r hr y =>
    soft_smooth.contMDiff.contMDiffAt.comp (r,y) (c r hr y)
  obtain ⟨D,k,h⟩ := exists_compact_mem_nhds x
  have C := (S.slice (i.trans_le p)).continuous
  have H : ∀ ε : ℝ, 0 < ε → (∫ y in D, v t y ∂μ) ≤ ε*B*(t-a) := by
    intro ε j
    obtain ⟨g,G,E,Q⟩ := d D k ε j
    let F := fun r => (∫ y, v r y * g y ∂μ) - ε*B*(r-a)
    let W := fun r => (∫ y, timeD v r y * g y ∂μ) - ε*B
    have T (r) (m : r ∈ Icc a t) : HasDerivAt F (W r) r := by
      simpa only [mul_one] using! (compact_time (μ:=μ) S (i.trans_le m.1) G.1.continuous G.2.1).sub
        (((hasDerivAt_id' r).sub_const a).const_mul (ε*B))
    have L : AntitoneOn F (Icc a t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=W) (convex_Icc _ _)
        (fun r hr => (T r hr).continuousAt.continuousWithinAt)
        (fun r hr => (T r (interior_subset hr)).hasDerivWithinAt)
      intro r hr
      have m := interior_subset hr
      have w := i.trans_le m.1
      have U : timeD v r = fun y => smoothTransition (u r y)*timeD u r y :=
        funext fun y => ((soft_has _).comp r (timeD_has (c r w y))).deriv
      apply sub_nonpos.mpr
      rw [U]
      apply (soft_test s (c.slice w) G.1 G.2.1 (fun y => (G.2.2 y).1)
        (c.time.slice w).continuous (l _ m)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (b r m).2 j.le)
      rw [← integral_const_mul]
      apply integral_mono (((S.slice w).continuous.mul (A.op_smooth s G.1).continuous).integrable_of_hasCompactSupport
        (A.op_compact s G.1 G.2.1).mul_left) ((b r m).1.const_mul _)
      intro y
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (Q y) (soft_bounds _).1).trans
        (mul_le_mul_of_nonneg_left (soft_bounds _).2 j.le)
    have J := L (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
    have Y : F a = 0 := by simp [F,v,soft_zero (z _)]
    rw [Y] at J
    apply le_trans _ (sub_nonpos.mp J)
    rw [← integral_indicator k.measurableSet]
    apply integral_mono ((C.continuousOn.integrableOn_compact k).integrable_indicator k.measurableSet)
      ((C.mul G.1.continuous).integrable_of_hasCompactSupport G.2.1.mul_left)
    intro y
    by_cases m : y ∈ D
    · simp [m,E y m]
    rw [indicator_of_notMem m]
    exact mul_nonneg (soft_bounds _).1 (G.2.2 y).1
  have N : (∫ y in D, v t y ∂μ) ≤ 0 := by
    have L : Tendsto (fun ε : ℝ => ε*B*(t-a)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun ε : ℝ => ε*B*(t-a)) by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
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
