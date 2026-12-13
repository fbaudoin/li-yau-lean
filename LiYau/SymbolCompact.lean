import LiYau.SymbolEquation
import LiYau.SymbolCalculus
import LiYau.SymbolCurvature
import LiYau.CDKernel

/-! # Direct compact curvature-dimension theorem for a smooth diffusion symbol -/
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
include s
variable [I.Boundaryless] [CompactSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothRows I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ : ℝ} (j : (A.calculus s Z).Commutes)
  (cd : (A.calculus s Z).CD R ρ κ N) (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include j cd n y k

/-- The compact case of cor:BG-LY by the maximum principle, with curvature
lower bound -R. No semigroup gradient estimate is assumed. -/
theorem compact_cd :
    let b := dimensionFactor κ ρ
    A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 R) (BG.delta b) := by
  have := s.locallyFinite
  have := s.full
  have e := A.isClosure s
  apply (pointwise_iff K e q).mpr
  exact BG.compact_LY (B:=A.calculus s Z) _ _ K (e.intrinsic s d)
    (fun x t ht z => (q x _ ht z).self_of_nhds)
    (fun x _ ht => kernel_equation s K q x ht)
    (fun _ c => e.gamma_smooth c) j cd n y k

theorem compact_poincare {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let b := dimensionFactor κ ρ
    let C := ballConstant (BG.A b N) (BG.delta b) (thetaA (BG.A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(BG.A b N * max 0 R) * r)) * ∫ x in ball o r, √(A.pair f f x) ∂μ := by
  have := s.locallyFinite
  have := s.full
  have e := A.isClosure s
  obtain ⟨i,a⟩ := e.near_compact isClosed_closure.isCompact c
  refine (BG.compact_poincare (B:=A.calculus s Z) _ _ K (e.intrinsic s d)
    (fun x t ht z => (q x _ ht z).self_of_nhds)
    (fun x _ ht => kernel_equation s K q x ht)
    (fun _ m => e.gamma_smooth m) j cd n y k hr i).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae a,ae_restrict_mem measurableSet_ball] with x hx hy
  rw [hx (subset_closure hy)]

end DiffusionSymbol
end
end LiYau
