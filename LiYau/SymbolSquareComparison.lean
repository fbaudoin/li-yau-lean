import LiYau.SymbolSquareWindow

/-! # A comparison theorem without boundedness or stochastic completeness -/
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
open Curvature
variable {u : ℝ → X → ℝ} {a t : ℝ} {J : Set ℝ}
  (o : IsOpen J) (c : Smooth I J u) (j : Icc a t ⊆ J)
  (p : a ≤ t) (z : ∀ x, u a x ≤ 0)
  (l : ∀ r ∈ Icc a t, ∀ x, timeD u r x ≤ A.operator s (u r) x)
  (b : ∀ r ∈ Icc a t, Integrable (fun x => (max (u r x) 0)^2) μ ∧
    (∫ x, (max (u r x) 0)^2 ∂μ) ≤ B)
include o c j p z b

include l

omit l in
theorem square_comparison_positive (l : ∀ r ∈ Icc a t, ∀ x, 0 < u r x → timeD u r x ≤ A.operator s (u r) x) (x : X) : u t x ≤ 0 := by
  have := s.full
  have e := A.isClosure s
  let := (A.dirichlet s).intrinsic_proper e.dominant (e.intrinsic s d)
  let φ := potential ∘ u t
  have h : Continuous φ := potential_cont.comp (c.slice (j (right_mem_Icc.mpr p))).continuous
  have y (x) : 0 ≤ φ x := potential_nonneg _
  have r : (∫ y in ball x 1, φ y ∂μ) ≤ 0 := by
    have H : Tendsto (fun r : ℝ => 2*(2*B*r^2*(t-a))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun r : ℝ => 2*(2*B*r^2*(t-a))) by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
    apply ge_of_tendsto H
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact square_window_positive s d o c j p z b l x hr
  have i : IntegrableOn φ (ball x 1) μ :=
    (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have q := (integral_eq_zero_iff_of_nonneg y i).mp (le_antisymm r (integral_nonneg y))
  have a' : φ x = 0 := Measure.eqOn_of_ae_eq q h.continuousOn continuousOn_const
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) (mem_ball_self one_pos)
  exact le_of_not_gt fun j => (potential_pos j).ne' a'
theorem square_comparison (x : X) : u t x ≤ 0 :=
  square_comparison_positive s d o c j p z b (fun r hr y _ => l r hr y) x

end DiffusionSymbol
end
end LiYau
