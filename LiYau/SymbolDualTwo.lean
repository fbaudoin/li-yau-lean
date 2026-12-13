import LiYau.SymbolKernelTwo

/-! # The dual two-gradient bound, tested along smooth gradient flows -/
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

def FlowLine (f : X → ℝ) (x : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ ∀ᶠ s in 𝓝 (0:ℝ), HasMFDerivAt 𝓘(ℝ,ℝ) I γ s
    ((1 : ℝ →L[ℝ] ℝ).smulRight (A.map (γ s) (mvfderiv I f (γ s))))

def Along (f v : X → ℝ) (x : X) (D : ℝ) : Prop :=
  ∀ γ, A.FlowLine f x γ → HasDerivAt (v ∘ γ) D 0

/-- Dual formulation of the two-gradient bound, meaningful even for potentials
whose full spatial differentiability has not been established. -/
def TwoAt (Z : DiffusionSymbol I X) (u : ℝ → X → ℝ) (t weight α β : ℝ) (x : X) : Prop :=
  ∀ f g : X → ℝ, CMDiff ∞ f → CMDiff ∞ g →
    ∃ D E : ℝ, A.Along f (log ∘ u t) x D ∧ Z.Along g (log ∘ u t) x E ∧
      (2*D - A.pair f f x) + weight * (2*E - Z.pair g g x) ≤
        α * deriv (fun s => log (u s x)) t + β

theorem flow_exists [FiniteDimensional ℝ E] [I.Boundaryless] (c : CMDiff ∞ f) (x : X) :
    ∃ γ, A.FlowLine f x γ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have j := (A.grad c).property.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (j x)

theorem flow_derivative {γ : ℝ → X}
    (b : HasMFDerivAt 𝓘(ℝ,ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (A.map (γ t) (mvfderiv I f (γ t)))))
    (c : CMDiff ∞ g) :
    HasDerivAt (g ∘ γ) (A.pair f g (γ t)) t := by
  have h := ((c (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have l := ((h.comp t b).hasFDerivAt).hasDerivAt
  convert l using 1 <;> try rfl
  change _ = mvfderiv I g (γ t) ((1:ℝ) • _)
  rw [one_smul]
  rfl

theorem smooth_along (f : X → ℝ) (c : CMDiff ∞ g) (x : X) :
    A.Along f g x (A.pair f g x) := by
  rintro γ ⟨rfl,h⟩
  exact A.flow_derivative h.self_of_nhds c

theorem young (f g : X → ℝ) (x : X) :
    2 * |A.pair f g x| ≤ A.pair f f x + A.pair g g x := by
  have b := A.nonneg x (mvfderiv I f x + mvfderiv I g x)
  have c := A.nonneg x (mvfderiv I f x - mvfderiv I g x)
  simp only [map_add,map_sub,add_apply,sub_apply,A.symm x (mvfderiv I f x) (mvfderiv I g x)] at b c
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul,abs_le]
  unfold pair
  constructor <;> linarith
theorem two_iff [FiniteDimensional ℝ E] [I.Boundaryless]
    (c : CMDiff ∞ (log ∘ u t)) (w : 0 ≤ weight) :
    A.TwoAt Z u t weight α β x ↔
      A.pair (log ∘ u t) (log ∘ u t) x + weight * Z.pair (log ∘ u t) (log ∘ u t) x ≤
        α * deriv (fun s => log (u s x)) t + β := by
  constructor
  · intro l
    obtain ⟨D,F,b,d,e⟩ := l _ _ c c
    obtain ⟨γ,h⟩ := A.flow_exists c x
    obtain ⟨δ,j⟩ := Z.flow_exists c x
    rw [(b γ h).unique (A.smooth_along _ c x γ h),
      (d δ j).unique (Z.smooth_along _ c x δ j)] at e
    simpa only [two_mul,add_sub_cancel_right] using e
  intro l f g _ _
  refine ⟨_,_,A.smooth_along f c x,Z.smooth_along g c x,le_trans ?_ l⟩
  have b (B : DiffusionSymbol I X) (v : X → ℝ) :
      2 * B.pair v (log ∘ u t) x - B.pair v v x ≤ B.pair (log ∘ u t) (log ∘ u t) x := by
    linarith [B.young v (log ∘ u t) x,le_abs_self (B.pair v (log ∘ u t) x)]
  exact add_le_add (b A f) (mul_le_mul_of_nonneg_left (b Z g) w)

end DiffusionSymbol
end
end LiYau
