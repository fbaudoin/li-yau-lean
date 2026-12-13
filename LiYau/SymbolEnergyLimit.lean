import LiYau.SymbolSpatialLimit

/-! # Convergence of both logarithmic gradients for smooth kernel approximations -/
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
variable [I.Boundaryless]

theorem Shrinking.energy (i : 0 < t) (x : X) (A : DiffusionSymbol I X)
    (u : ∀ n z, 0 < evolve μ p (f n) t z) (v : ∀ z, 0 < p t z o) :
    Tendsto (fun n => A.pair (log ∘ evolve μ p (f n) t) (log ∘ evolve μ p (f n) t) x)
      atTop (𝓝 (A.pair (fun z => log (p t z o)) (fun z => log (p t z o)) x)) := by
  have b : ContMDiff (I.prod I) 𝓘(ℝ,ℝ) ∞ (fun z : X × X => p t z.1 z.2) :=
    fun z => (q _ i z.1 z.2).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have c : CMDiff ∞ (fun z => p t z o) := b.comp (contMDiff_id.prodMk contMDiff_const)
  have l (n) : CMDiff ∞ (evolve μ p (f n) t) :=
    q.heat_compact i (a.smooth n).continuous (a.compact n)
  have r : Continuous (fun L : TangentSpace I x →L[ℝ] ℝ => L (A.map x L)) := by fun_prop
  change Tendsto _ _ (𝓝 (A.pair (log ∘ (fun z => p t z o)) (log ∘ (fun z => p t z o)) x))
  simp_rw [A.log_energy c v,A.log_energy (l _) (u _)]
  exact ((r.tendsto _).comp (a.spatial q i x)).div ((a.value q i x).pow 2) (pow_ne_zero _ (v x).ne')

theorem Shrinking.log_time (i : 0 < t) (x : X)
    (u : ∀ n, 0 < evolve μ p (f n) t x) (v : 0 < p t x o) :
    Tendsto (fun n => deriv (fun s => log (evolve μ p (f n) s x)) t) atTop
      (𝓝 (deriv (fun s => log (p s x o)) t)) := by
  have l (n) : DifferentiableAt ℝ (fun s => evolve μ p (f n) s x) t := by
    have d := evolve_smooth (μ:=μ) q (a.smooth n).continuous (a.compact n)
    have b : ContMDiffAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod I) ∞ (fun s => (s,x)) t :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have h := (d t i x).comp t b
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have e (n) := ((l n).hasDerivAt.log (u n).ne').deriv
  simp_rw [e,((q.rows x t i o).time.log v.ne').deriv]
  exact (a.time q i x).div (a.value q i x) v.ne'
end DiffusionSymbol
end
end LiYau
