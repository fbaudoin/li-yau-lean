import LiYau.SymbolTimeLimit
import LiYau.SymbolLog

/-! # Spatial differentials of smooth approximations to kernel columns -/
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

variable [I.Boundaryless]

omit [IsManifold I ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem model_differential {u : X → ℝ} (c : CMDiff ∞ u) (x : X) :
    mvfderiv I u x = (fderiv ℝ (u ∘ (extChartAt I x).symm) (extChartAt I x x)) ∘L
      (tangentSpaceCastModel I x).toContinuousLinearMap := by
  rw [mvfderiv,mfderiv,ite_eq_left ((c x).mdifferentiableAt (by simp)),I.range_eq_univ,
    fderivWithin_univ]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id]
  rfl

variable {p : ℝ → X → X → ℝ} {t : ℝ} (a : Shrinking I μ o f)
  (q : SmoothKernel I p)
include a q

theorem Shrinking.spatial (i : 0 < t) (x : X) :
    Tendsto (fun n => mvfderiv I (evolve μ p (f n) t) x) atTop
      (𝓝 (mvfderiv I (fun z => p t z o) x)) := by
  let e := extChartAt I x
  have b : ContMDiff (I.prod I) 𝓘(ℝ,ℝ) ∞ (fun z : X × X => p t z.1 z.2) :=
    fun z => (q _ i z.1 z.2).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have c : CMDiff ∞ (fun z => p t z o) := b.comp (contMDiff_id.prodMk contMDiff_const)
  have l (n) : CMDiff ∞ (evolve μ p (f n) t) :=
    q.heat_compact i (a.smooth n).continuous (a.compact n)
  simp_rw [model_differential c,model_differential (l _)]
  have h : Continuous (fun L : E →L[ℝ] ℝ => L ∘L
      (tangentSpaceCastModel I x).toContinuousLinearMap) := by fun_prop
  refine (h.tendsto _).comp (a.partial (g:=fun z y => p t (e.symm z) y)
    (isOpen_extChartAt_target (I:=I) x) (mem_extChartAt_target x) ?_)
  intro z hz y
  have j : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target (I:=I) x).mem_nhds hz)
  exact (b _).comp (z,y) ((j.comp (z,y) contMDiffAt_fst).prodMk contMDiffAt_snd)
end DiffusionSymbol
end
end LiYau
