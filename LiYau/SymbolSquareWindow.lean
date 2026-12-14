import LiYau.SymbolLocalWeight
import LiYau.SymbolWindow

/-! # Comparison for subsolutions whose positive parts are uniformly in L² -/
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
theorem square_window_positive (l : ∀ r ∈ Icc a t, ∀ x, 0 < u r x → timeD u r x ≤ A.operator s (u r) x) (x : X) (r : 0 < R) :
    (∫ y in ball x 1, potential (u t y) ∂μ) ≤ 2*(2*B*R^2*(t-a)) := by
  obtain ⟨v,U,w,k,h,e,i,L⟩ := cutoff_seq s d x r
  let G := (A.dirichlet s).formSlope (A.isClosure s).dominant
  have C : ContinuousOn u.uncurry (Icc a t ×ˢ closure U) :=
    fun z hz => (c _ (j hz.1) _).continuousAt.continuousWithinAt
  obtain ⟨M,m⟩ := (isCompact_Icc.prod k).exists_bound_of_continuousOn C
  have := s.full
  let H := A.dirichlet s
  have P := A.isClosure s
  let := H.intrinsic_proper P.dominant (P.intrinsic s d)
  let φ := potential ∘ u t
  have y : Continuous φ := potential_cont.comp (c.slice (j (right_mem_Icc.mpr p))).continuous
  obtain ⟨N,n⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn y.continuousOn
  have l₁ : Tendsto (fun n => ‖G (w n) - G v‖^2) atTop (𝓝 0) := by
    simpa [G,H,P] using (((H.formSlope_lipschitz P.dominant).continuous.tendsto v).comp L
      |>.sub (tendsto_const_nhds (x:=G v))).norm.pow 2
  have l₂ : Tendsto (fun n => ‖(A.form μ).j v - (A.form μ).j (w n)‖^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(A.form μ).j v)).sub (((A.form μ).j.continuous.tendsto v).comp L)).norm.pow 2
  have L' := (((((l₁.const_mul (2*M^2)).const_add (2*B*R^2)).mul_const (t-a)).const_mul 2).add
    (l₂.const_mul (2*|N|)))
  simp only [mul_zero,add_zero] at L'
  apply ge_of_tendsto L'
  filter_upwards with n'
  have T := local_potential (w n') v e φ y (fun _ => potential_nonneg _) (abs_nonneg N)
    (fun z hz => (le_abs_self _).trans ((n z (ball_subset_closedBall hz)).trans (le_abs_self _)))
  refine T.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  apply window_positive A s o c j p z l (w n').smooth (w n').compact
  intro r hr
  have D := (c.slice (j hr)).continuous.max (continuous_const (y:=(0:ℝ)))
  refine ⟨_,D,fun _ => le_max_left _ _,?_⟩
  have Q (x) (hx : x ∈ tsupport (w n').val) : max (u r x) 0 ≤ |M| :=
    max_le ((le_abs_self _).trans ((m (r,x) ⟨hr,subset_closure (h _ hx)⟩).trans
      (le_abs_self _))) (abs_nonneg _)
  simpa only [sq_abs] using local_weight s (w n') v i _ D
    (fun _ => le_max_right _ _) (abs_nonneg M) Q (b _ hr).1 (b _ hr).2
theorem square_window (x : X) (r : 0 < R) :
    (∫ y in ball x 1, potential (u t y) ∂μ) ≤ 2*(2*B*R^2*(t-a)) :=
  square_window_positive s d o c j p z b (fun r hr y _ => l r hr y) x r

end DiffusionSymbol
end
end LiYau
