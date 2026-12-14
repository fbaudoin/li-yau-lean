import LiYau.SymbolLiftCubic
import LiYau.SymbolLiftLayers
import LiYau.SymbolLiftAnalytic

/-! # Comparison along one exhaustion differential -/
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
variable {A} {Z : DiffusionSymbol I X} {C : ℝ}

/-- The auxiliary symbol may be large in other directions. Even the
eigenvalue here need not be bounded if the horizontal energy decays. -/
theorem cubic_of_eigen {ξ : TangentSpace I x →L[ℝ] ℝ} {r : ℝ}
    (e : Z.map x ξ = r • A.map x ξ)
    (b : ξ (A.map x ξ) ≤ C) (d : r^3*ξ (A.map x ξ) ≤ C) : A.CubicBound Z x ξ C := by
  refine ⟨b,ξ,r • ξ,rfl,by rw [map_smul,e],?_⟩
  rw [map_smul,e,smul_apply,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  linarith only [d]

variable [MeasurableSpace X] {μ : Measure X}
variable [BorelSpace X]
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
variable {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include j cd n y k

theorem directional_analytic (h : CMDiff ∞ f) (p₀ : ∀ x, 0 < f x)
    (l : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (b : Dense {x | A.CubicBound Z x (mvfderiv I f x) (C*f x^2)}) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  lift_analytic s d q K j cd n y k (lift_of_quadratic h p₀ l
    (B:=C) (A:=A) (Z:=Z) (b.mono (fun _ hx => cubic_iff_lift.mp hx))).tests

theorem eigen_analytic (h : CMDiff ∞ f) (p₀ : ∀ x, 0 < f x)
    (l : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (b : Dense {x | ∃ r : ℝ, Z.map x (mvfderiv I f x) = r • A.map x (mvfderiv I f x) ∧
      A.pair f f x ≤ C*f x^2 ∧ r^3*A.pair f f x ≤ C*f x^2}) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  apply directional_analytic s d q K j cd n y k h p₀ l (C:=C)
  apply b.mono
  rintro x ⟨r,e,i,u⟩
  exact cubic_of_eigen e i u

theorem layers_analytic {a W D : ℕ → ℝ} (h : CMDiff ∞ f)
    (m : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (w : ∀ i, 0 < W i) (v : ∀ i, 0 < D i)
    (z : ∀ i j, i < j → a i + W i < a j) (r : ∀ x, ∃ i, f x ≤ a i)
    (l : ∀ b : ℝ, ∃ n : ℕ, b < ∑ i ∈ Finset.range n, W i / D i)
    (t : ∀ i, {x | a i < f x ∧ f x < a i + W i} ⊆
      closure {x | A.CubicBound Z x (mvfderiv I f x) (D i ^ 2)}) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  lift_analytic s d q K j cd n y k (lift_of_layers (A:=A) (Z:=Z) h m w v z r l
    (fun i => (t i).trans (closure_mono fun _ hx => cubic_iff_lift.mp hx))).tests
end DiffusionSymbol
end
end LiYau
