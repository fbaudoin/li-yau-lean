import LiYau.SymbolAnalyticIff
import LiYau.SymbolUncoupled

/-! # Testing a smooth evolution against a compact spatial weight -/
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
include s in
theorem compact_symmetry (c : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g) :
    (∫ x, A.operator s f x * g x ∂μ) = ∫ x, f x * A.operator s g x ∂μ := by
  obtain ⟨φ,U,q,l,o,m,n⟩ := FormData.IsDirichlet.HorizontalForm.smooth_bump I k.isCompact
  have E : EqOn f (φ*f) U := fun y hy => by
    rw [Pi.mul_apply,show φ y = 1 from n hy,one_mul]
  have P := A.op_parts s (q.mul c) d k
  simp_rw [A.pair_comm (φ*f) g] at P
  rw [A.op_parts s d (q.mul c) l.mul_right,neg_inj] at P
  refine Eq.trans ?_ (P.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ tsupport g
    · rw [A.op_congr s c (q.mul c) (E.eventuallyEq_of_mem (o.mem_nhds (m h)))]
    rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ tsupport g
  · rw [E (m h),mul_comm]
  rw [A.op_congr s d (contMDiff_const (c:=(0:ℝ))) (notMem_tsupport_iff_eventuallyEq.mp h),
    Comparison.op_const]
  simp

variable [IsLocallyFiniteMeasure μ] {u : ℝ → X → ℝ} {t : ℝ}
omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem compact_time (c : Smooth I (Ioi 0) u) (j : 0 < t)
    (d : Continuous g) (k : HasCompactSupport g) :
    HasDerivAt (fun s => ∫ x, u s x * g x ∂μ)
      (∫ x, timeD u t x * g x ∂μ) t := by
  let F := fun s x => u s x * g x
  let D := fun s x => timeD u s x * g x
  obtain ⟨δ,p,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioi.mem_nhds (show t ∈ Ioi 0 from j))
  let U := closedBall t δ
  have C (s) (m : s ∈ U) : Continuous (F s) := (c.slice (l m)).continuous.mul d
  have w : ContinuousOn D.uncurry (U ×ˢ tsupport g) := by
    rintro ⟨s,x⟩ h
    exact ((c.time _ (l h.1) x).continuousAt.mul (d.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨M,b⟩ := ((isCompact_closedBall t δ).prod k.isCompact).exists_bound_of_continuousOn w
  have h : U ∈ 𝓝 t := closedBall_mem_nhds t p
  have E : Continuous (D t) := (c.time.slice j).continuous.mul d
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=(tsupport g).indicator (fun _ => M)) h
    (Eventually.mono h fun s hs => (C s hs).aestronglyMeasurable)
    ((C _ (mem_of_mem_nhds h)).integrable_of_hasCompactSupport k.mul_left)
    E.aestronglyMeasurable (ae_of_all _ fun x s hs => ?_)
    ((integrableOn_const k.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport _).measurableSet)
    (ae_of_all _ fun x s hs => (timeD_has (c s (l hs) x)).mul_const (g x))).2
  by_cases i : x ∈ tsupport g
  · rw [indicator_of_mem i]
    exact b (s,x) ⟨hs,i⟩
  simp [D,i,image_eq_zero_of_notMem_tsupport i]
end DiffusionSymbol
end
end LiYau
