import LiYau.SymbolEnergyLimit
import LiYau.SymbolCorollaries

/-! # The two-gradient estimate for the heat kernel, at every positive time -/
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
  (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
  (w : A.GradientBounds Z μ p)
include mass j cd n y k w

omit k in
theorem kernel_two {t : ℝ} (i : 0 < t) (o x : X) :
    let g := log ∘ p t o
    let r := dimensionFactor κ ρ
    A.pair g g x + (2*ρ/3)*t * Z.pair g g x ≤
      BG.coeff r (-ρ₁) t * deriv (fun s => log (p s o x)) t + BG.errorTerm r N (-ρ₁) t := by
  have := s.locallyFinite
  have := s.full
  obtain ⟨u,a⟩ := shrinking I μ o
  have h (m) (z) : 0 < evolve μ p (u m) t z :=
    average_pos K i (a.smooth m).continuous (a.compact m) (a.nonneg m) (a.mass m) z
  have l := a.energy q i x A h (fun z => K.pos t i z o)
  have v := a.energy q i x Z h (fun z => K.pos t i z o)
  have r := a.log_time q i x (fun m => h m x) (K.pos t i x o)
  rw [show (fun z => log (p t z o)) = log ∘ p t o from
    funext fun z => congrArg log (K.symm t i z o)] at l v
  have e : (fun s => log (p s x o)) =ᶠ[𝓝 t] (fun s => log (p s o x)) :=
    (lt_mem_nhds i).mono fun u j => congrArg log (K.symm u j x o)
  rw [e.deriv_eq] at r
  exact le_of_tendsto_of_tendsto (l.add (tendsto_const_nhds.mul v))
    ((tendsto_const_nhds.mul r).add tendsto_const_nhds) (Eventually.of_forall fun m =>
      bg_two s d q K mass j cd n y w (a.smooth m) (a.compact m) (a.nonneg m) (a.mass m) i x)
end DiffusionSymbol
end
end LiYau
