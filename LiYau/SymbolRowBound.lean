import LiYau.SymbolDualTwo

/-! # A linear bound on kernel directional derivatives suitable for integration -/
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

def RowBound (Z : DiffusionSymbol I X) (p : ℝ → X → X → ℝ) (t weight α β : ℝ) : Prop :=
  ∀ (x y : X) (f g : X → ℝ), CMDiff ∞ f → CMDiff ∞ g →
    2 * |A.pair f (p t y) x| + weight * (2 * |Z.pair g (p t y) x|) ≤
      α * deriv (fun s => p s x y) t +
        (β + A.pair f f x + weight * Z.pair g g x) * p t x y

theorem young_log (c : CMDiff ∞ f) (b : CMDiff ∞ g) (i : 0 < g x) :
    2 * |A.pair f g x| ≤
      (A.pair f f x + A.pair (log ∘ g) (log ∘ g) x) * g x := by
  apply (div_le_iff₀ i).mp
  rw [mul_div_assoc,← abs_of_pos i,← abs_div]
  have e : A.pair f (log ∘ g) x = A.pair f g x / g x := horizontal_log (A.grad c) (b x) i
  rw [← e]
  exact A.young _ _ _

theorem row_bound (q : SmoothKernel I p) (j : 0 < t)
    (v : ∀ s > 0, ∀ x y, 0 < p s x y) (m : ∀ s > 0, ∀ x y, p s x y = p s y x)
    (w : 0 ≤ weight)
    (l : ∀ y x, let g := log ∘ p t y
      A.pair g g x + weight * Z.pair g g x ≤ α * deriv (fun s => log (p s y x)) t + β) :
    A.RowBound Z p t weight α β := by
  intro x y f g c d
  have i := v _ j y x
  have a : CMDiff ∞ (p t y) := fun z => (q.rows y _ j z).space
  have h := l y x
  dsimp only at h
  rw [((q.rows y _ j x).time.log i.ne').deriv] at h
  have b := mul_le_mul_of_nonneg_right h i.le
  unfold dt at b
  rw [add_mul _ β,mul_assoc α,div_mul_cancel₀ _ i.ne'] at b
  have e : (fun s => p s x y) =ᶠ[𝓝 t] (fun s => p s y x) :=
    (lt_mem_nhds j).mono fun u k => m u k x y
  rw [e.deriv_eq,m _ j x y]
  linarith only [b,A.young_log c a i,mul_le_mul_of_nonneg_left (Z.young_log d a i) w]
end DiffusionSymbol
end
end LiYau
