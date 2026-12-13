import LiYau.SymbolPartial

/-! # Values and time derivatives of smooth heat averages converging to the heat kernel -/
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
variable [MeasurableSpace X] {μ : Measure X} [BorelSpace X]
  [IsFiniteMeasureOnCompacts μ] {o : X} {f : ℕ → X → ℝ}

variable {p : ℝ → X → X → ℝ} {t : ℝ} (a : Shrinking I μ o f)
  (q : SmoothKernel I p)
include a q

omit [IsManifold I ∞ X] in
theorem Shrinking.value (i : 0 < t) (x : X) :
    Tendsto (fun n => evolve μ p (f n) t x) atTop (𝓝 (p t x o)) := by
  have c : Continuous (p t x) :=
    continuous_iff_continuousAt.mpr fun z => by
      have j : ContinuousAt (fun y => (t,x,y)) z := by fun_prop
      exact (q _ i x z).continuousAt.comp (f:=fun y => (t,x,y)) j
  simpa only [smul_eq_mul,mul_comm,evolve] using a.average c

theorem Shrinking.time (i : 0 < t) (x : X) :
    Tendsto (fun n => deriv (fun s => evolve μ p (f n) s x) t) atTop
      (𝓝 (deriv (fun s => p s x o) t)) := by
  have h := a.partial (g:=fun s z => p s x z) isOpen_Ioi (show t ∈ Ioi 0 from i)
    (fun s j z => (q s j x z).comp (s,z)
      (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd)))
  have e : Continuous (fun L : ℝ →L[ℝ] ℝ => L 1) := by fun_prop
  exact (e.tendsto _).comp h
end DiffusionSymbol
end
end LiYau
