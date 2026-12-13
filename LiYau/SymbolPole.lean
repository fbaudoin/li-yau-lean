import LiYau.SymbolDomination

/-! # Continuity of a kernel derivative as the pole varies -/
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
variable {Z : DiffusionSymbol I X} {t α β weight : ℝ} {u : ℝ → X → ℝ}
variable {p : ℝ → X → X → ℝ}

theorem pole_derivative [I.Boundaryless] (q : SmoothKernel I p)
    (i : 0 < t) (f : X → ℝ) (x : X) :
    Continuous (fun y => A.pair f (p t y) x) := by
  let e := extChartAt I x
  let g := fun z y => p t y (e.symm z)
  have b : ContMDiff (I.prod I) 𝓘(ℝ,ℝ) ∞ (fun z : X × X => p t z.1 z.2) :=
    fun z => (q _ i z.1 z.2).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have c (y) : CMDiff ∞ (p t y) := fun z => (q.rows y _ i z).space
  have j : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target (I:=I) x).mem_nhds (mem_extChartAt_target _))
  have a (y) : ContMDiffAt (𝓘(ℝ,E).prod I) 𝓘(ℝ,ℝ) ∞ g.uncurry (e x,y) :=
    (b _).comp (e x,y) (contMDiffAt_snd.prodMk (j.comp (e x,y) contMDiffAt_fst))
  have d : Continuous (fun y => fderiv ℝ (fun z => g z y) (e x)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (smooth_partial (a y)).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  unfold pair
  simp_rw [model_differential (c _)]
  exact d.clm_apply continuous_const
end DiffusionSymbol
end
end LiYau
