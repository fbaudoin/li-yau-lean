import LiYau.SymbolAlong

/-! # Integrating the two-gradient estimate against a positive measure -/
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
  (h : A.RowBound Z p t weight α β) (q : SmoothKernel I p) (i : 0 < t)
include h q i

theorem RowBound.potential (w : 0 < weight) (m : ∀ x y, p t x y = p t y x)
    (j : JetBound p τ t x) (l : 0 < ∫ y, p t x y ∂τ)
    (b : Integrable (p t x) τ)
    (a : Integrable (fun y => deriv (fun s => p s x y) t) τ)
    (d : HasDerivAt (fun s => ∫ y, p s x y ∂τ)
      (∫ y, deriv (fun s => p s x y) t ∂τ) t) :
    A.TwoAt Z (fun s z => ∫ y, p s z y ∂τ) t weight α β x := by
  intro f g c e
  obtain ⟨r,v⟩ := h.dominated w j c e
  refine ⟨_,_,r.log_along q i m b l,v.log_along q i m b l,?_⟩
  let C := β + A.pair f f x + weight * Z.pair g g x
  have H := integral_mono (((r.integrable q i).const_mul 2).add
      (((v.integrable q i).const_mul 2).const_mul weight))
    ((a.const_mul α).add (b.const_mul C)) (fun y =>
      le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)) w.le))
        (h x y f g c e))
  simp only [Pi.add_apply] at H
  rw [integral_add ((r.integrable q i).const_mul 2)
      (((v.integrable q i).const_mul 2).const_mul weight),
    integral_add (a.const_mul α) (b.const_mul C)] at H
  simp only [integral_const_mul,C] at H
  dsimp only
  rw [(d.log l.ne').deriv]
  field_simp
  linarith only [H]
end DiffusionSymbol
end
end LiYau
