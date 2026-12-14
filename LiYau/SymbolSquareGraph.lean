import LiYau.SymbolFourthGradient
import LiYau.SymbolBakry

/-! # Time-independent estimates for the iterated generator -/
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

/-- Uniform L² and supremum bounds, expressed without choosing representatives. -/
def GraphSize (μ : Measure X) (B : ℝ) (u : X → ℝ) : Prop :=
  (∀ x, |u x| ≤ B) ∧ Integrable (fun x => (u x)^2) μ ∧ (∫ x, (u x)^2 ∂μ) ≤ B

/-- A static regularity condition on the iterated generator. It involves
only smooth functions, the two divergence operators and the density. -/
def SquareGraph (A Z : DiffusionSymbol I X) (s : SmoothDensity I μ ν) : Prop :=
  ∀ B : ℝ, ∃ M : ℝ, ∀ u : X → ℝ, CMDiff ∞ u →
    GraphSize μ B u → GraphSize μ B (A.operator s u) →
    GraphSize μ B (A.operator s (A.operator s u)) →
    ∀ v ∈ ({u, u*u} : Set (X → ℝ)),
      Integrable (fun x => (Z.operator s v x)^2) μ ∧ (∫ x, (Z.operator s v x)^2 ∂μ) ≤ M

omit d q [CompleteSpace X] in
theorem evolve_size (c : CMDiff ∞ f) (l : HasCompactSupport f) :
    ∃ B, ∀ t > 0, GraphSize μ B (evolve μ p f t) := by
  have := s.locallyFinite
  obtain ⟨B,h⟩ := data_bound s K c l
  obtain ⟨v,_,b,_,_⟩ := A.generator s c l
  let w := (A.form μ).j v
  refine ⟨max B (‖w‖^2),fun t i => ?_⟩
  have H := A.dirichlet s
  have e : ⇑(H.heat t w) =ᵐ[μ] evolve μ p f t :=
    (K.heat_version i _).trans (Eventually.of_forall fun z => (K.pair_eq i z b).symm)
  obtain ⟨j,r⟩ := FormData.sq_L2 _ e
  exact ⟨fun x => (h t i x).1.trans (le_max_left _ _),j,
    (r.le.trans (pow_le_pow_left₀ (norm_nonneg _) (H.heat_contract t w) 2)).trans (le_max_right _ _)⟩

omit d [CompleteSpace X] in
theorem evolve_graph (c : CMDiff ∞ f) (l : HasCompactSupport f) :
    ∃ B, ∀ t > 0, let u := evolve μ p f t
      GraphSize μ B u ∧ GraphSize μ B (A.operator s u) ∧
        GraphSize μ B (A.operator s (A.operator s u)) := by
  have := s.locallyFinite
  have c' := A.op_smooth s c
  have l' := A.op_compact s c l
  obtain ⟨B,h⟩ := evolve_size s K c l
  obtain ⟨C,j⟩ := evolve_size s K c' l'
  obtain ⟨D,k⟩ := evolve_size s K (A.op_smooth s c') (A.op_compact s c' l')
  have mono {u : X → ℝ} {a b : ℝ} (m : a ≤ b) (p : GraphSize μ a u) : GraphSize μ b u :=
    ⟨fun x => (p.1 x).trans m,p.2.1,p.2.2.trans m⟩
  refine ⟨max B (max C D),fun t i => ?_⟩
  dsimp only
  rw [← evolve_equation s K q c l i,evolve_time s K c l i,
    ← evolve_equation s K q c' l' i,evolve_time s K c' l' i]
  exact ⟨mono (le_max_left _ _) (h t i),
    mono ((le_max_left _ _).trans (le_max_right _ _)) (j t i),
    mono ((le_max_right _ _).trans (le_max_right _ _)) (k t i)⟩

end DiffusionSymbol
end
end LiYau
