import LiYau.SymbolExteriorScalar
import LiYau.SymbolSplitAnalytic

/-! # Generalized CD with exterior scalar overlap -/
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
include j cd n y k

variable {a : X → ℝ} {D : Set X}

theorem scalar_analytic (m : IsCompact D) (c : ContinuousOn a Dᶜ)
    (h : ∀ x ∉ D, A.ScalarAt Z a x) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  rcases isEmpty_or_nonempty X with i|i
  · have H : A.CommonBound Z 0 := fun x => isEmptyElim x
    exact split_analytic s d q K j cd n y k (H.bounded le_rfl) le_rfl
  exact gaussian_analytic s d q K j cd n y k (scalar_exterior_overlap s j d (Classical.choice i) m c h)

theorem scalar_sum_analytic (B : DiffusionSymbol I X) (m : IsCompact D) (c : ContinuousOn a Dᶜ)
    (t : ∀ x ∉ D, Disjoint (LinearMap.range (A.map x).toLinearMap)
      (LinearMap.range (B.map x).toLinearMap))
    (e : ∀ x ∉ D, ∀ ξ : TangentSpace I x →L[ℝ] ℝ, Z.map x ξ = B.map x ξ + a x • A.map x ξ) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  scalar_analytic s d q K j cd n y k m c
    (fun x hx => scalar_at_transverse (t x hx) (e x hx))
end DiffusionSymbol
end
end LiYau
