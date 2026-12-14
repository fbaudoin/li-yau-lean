import LiYau.SymbolScalarRatio
import LiYau.SymbolScalarAnalytic

/-! # Dense scalar comparison with no factor prescribed -/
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

variable {D : Set X}

/-- The factor, its sign and its regularity are not hypotheses. A
transverse summand may be present. -/
theorem dense_sum_analytic (B : DiffusionSymbol I X) (m : IsCompact D)
    (t : ∀ x ∉ D, Disjoint (LinearMap.range (A.map x).toLinearMap)
      (LinearMap.range (B.map x).toLinearMap))
    (h : Dᶜ ⊆ closure {x | ∃ r : ℝ, ∀ f : X → ℝ, CMDiff ∞ f →
      Z.pair f f x = B.pair f f x + r*A.pair f f x}) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  rcases subsingleton_or_nontrivial X with i|i
  · exact scalar_analytic s d q K j cd n y k (a:=fun _ => 0)
      isCompact_univ continuousOn_const (fun x hx => (hx (mem_univ x)).elim)
  obtain ⟨a,c,e⟩ := d.ratio h
  exact scalar_sum_analytic s d q K j cd n y k B m c t e

theorem dense_proportional_analytic (m : IsCompact D)
    (h : Dᶜ ⊆ closure {x | ∃ r : ℝ, ∀ f : X → ℝ, CMDiff ∞ f →
      Z.pair f f x = r*A.pair f f x}) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  let B := A.weightedSymbol (contMDiff_const (c:=(0:ℝ))) (fun _ => le_rfl)
  apply dense_sum_analytic s d q K j cd n y k B m
  · intro x _
    apply Submodule.disjoint_def.mpr
    rintro _ _ ⟨ξ,rfl⟩
    change (0:ℝ) • A.map x ξ = 0
    rw [zero_smul]
  apply h.trans
  apply closure_mono
  rintro x ⟨r,l⟩
  refine ⟨r,fun f c => ?_⟩
  have E : B.pair f f x = 0 := by
    change mvfderiv I f x ((0:ℝ) • A.map x (mvfderiv I f x)) = 0
    rw [zero_smul,map_zero]
  rw [E,zero_add,l f c]
end DiffusionSymbol
end
end LiYau
