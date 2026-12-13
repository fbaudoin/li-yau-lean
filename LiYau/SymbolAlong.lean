import LiYau.SymbolPole

/-! # Differentiating a heat potential along symbol gradient flows -/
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
variable [MeasurableSpace X] {τ : Measure X}
variable {A} [I.Boundaryless] [BorelSpace X]
  (h : A.DominatedAt p τ t f x) (q : SmoothKernel I p) (i : 0 < t)
include h q i

theorem DominatedAt.integrable :
    Integrable (fun y => A.pair f (p t y) x) τ := by
  obtain ⟨b,a,e⟩ := h
  exact a.mono' (A.pole_derivative q i f x).aestronglyMeasurable
    (ae_of_all _ fun y => e.self_of_nhds y)

theorem DominatedAt.along (m : ∀ x y, p t x y = p t y x) (j : Integrable (p t x) τ) :
    A.Along f (fun z => ∫ y, p t z y ∂τ) x (∫ y, A.pair f (p t y) x ∂τ) := by
  rintro γ ⟨rfl,v⟩
  obtain ⟨b,a,e⟩ := h
  let F := fun s y => p t (γ s) y
  let D := fun s y => A.pair f (p t y) (γ s)
  have c (z) : CMDiff ∞ (p t z) := fun y => (q.rows z t i y).space
  have E := v.and (v.self_of_nhds.continuousAt.eventually e)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=b) (s:={s | _}) E
    (Eventually.of_forall fun s => (c (γ s)).continuous.aestronglyMeasurable) j
    (A.pole_derivative q i f (γ 0)).aestronglyMeasurable
    (ae_of_all _ fun y s hs => hs.2 y) a (ae_of_all _ fun y s hs => ?_)).2
  have l := A.flow_derivative hs.1 (c y)
  exact l.congr_of_eventuallyEq (Eventually.of_forall fun r => m (γ r) y)

theorem DominatedAt.log_along (m : ∀ x y, p t x y = p t y x) (j : Integrable (p t x) τ)
    (l : 0 < ∫ y, p t x y ∂τ) :
    A.Along f (log ∘ fun z => ∫ y, p t z y ∂τ) x
      ((∫ y, A.pair f (p t y) x ∂τ) / (∫ y, p t x y ∂τ)) := by
  intro γ v
  have b := h.along q i m j γ v
  have a : 0 < ((fun z => ∫ y, p t z y ∂τ) ∘ γ) 0 := by simpa [v.1] using l
  have d := b.log a.ne'
  simp only [Function.comp_apply,v.1] at d
  exact d
end DiffusionSymbol
end
end LiYau
