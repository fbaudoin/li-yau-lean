import LiYau.SymbolWindowTests

/-! # Heat properties from comparison on distant annuli -/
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
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
variable {o : X} {T : ℝ} (tr : A.BandAt Z o T) (P : 0 < T)
include cd n y k tr j P

omit y in
theorem BandAt.windows : A.WindowTests Z μ p ρ T := by
  have := s.locallyFinite
  intro f h l c m e L a i _ M b D jD ε r
  exact band_test s d tr j cd n k m e L (evolve_smooth q h.continuous l)
    (fun _ => evolve_equation s K q h l) i P (heat_tail s d q K h l o (half_pos i)) b jD r

theorem band_short :
    letI := s.locallyFinite
    A.ShortBounds Z μ p :=
  window_short s q K j cd n y k (BandAt.windows s d q K j cd n k tr P) P

theorem band_estimates :
    A.GradientBounds Z μ p ∧ Z.VerticalEnergy μ p := by
  have := s.locallyFinite
  exact ShortBounds.global s K q (band_short s d q K j cd n y k tr P)

theorem band_analytic :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  obtain ⟨w,v⟩ := band_estimates s d q K j cd n y k tr P
  exact ⟨w,conservative_of_energy s d q K j cd n y k w v⟩

theorem band_height : A.HasHeight s :=
  (analytic_iff_height s d q K j cd n y k).mp (band_analytic s d q K j cd n y k tr P)

theorem band_li_yau :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  obtain ⟨w,mass⟩ := band_analytic s d q K j cd n y k tr P
  exact cd_li_yau s d q K mass j cd n y k w
end DiffusionSymbol
end
end LiYau
