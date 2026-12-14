import LiYau.SymbolUpper
import LiYau.SymbolLog
import LiYau.SymbolBEProduct
import LiYau.SymbolDrift

/-! # An invariant zero set along subunit paths -/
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
variable {y : X} {γ : ℝ → X} {σ : ℝ → ℝ} {a b u w t r : ℝ}

variable {A}

theorem ACPath.scalar_ac (p : A.ACPath γ σ a b) (h : CMDiff ∞ f) :
    AbsolutelyContinuousOnInterval (f ∘ γ) a b := by
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ)) := toEuclidean
  have H := p.ac _ (e ∘ f) (e.toContinuousLinearMap.contMDiff.comp h)
  simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
    e.symm.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval H

/-- Apply the speed bound to the regularized logarithm, uniformly in
the regularization parameter. -/
theorem ACPath.no_escape (p : A.ACPath γ σ a b) (h : CMDiff ∞ f) (q : ∀ y, 0 ≤ f y)
    (e : f (γ a) = 0) {B : ℝ} (j : 0 < B)
    (l : ∀ t ∈ Icc a b, A.pair f f (γ t) ≤ B^2 * f (γ t)^2) : f (γ b) = 0 := by
  by_contra v
  have w := lt_of_le_of_ne (q (γ b)) (Ne.symm v)
  let R := ∫ t in a..b, σ t
  let ε := f (γ b) / exp (B*R+1)
  have i : 0 < ε := by unfold ε; positivity
  let g := fun y => f y + ε
  have G : CMDiff ∞ g := h.add contMDiff_const
  have P (y) : 0 < g y := add_pos_of_nonneg_of_pos (q _) i
  have L : CMDiff ∞ (log ∘ g) := fun y =>
    (Real.contDiffAt_log.mpr (P y).ne').contMDiffAt.comp y (G y)
  let u := (-1/B) • (log ∘ g)
  have U : CMDiff ∞ u := contMDiff_const.mul L
  have M : u (γ a) - u (γ b) ≤ R := by
    apply p.compare (p.scalar_ac U)
    intro z hz
    refine ⟨u,U,?_,by rw [sub_self]; exact Eventually.of_forall fun _ => le_rfl⟩
    unfold u
    rw [A.pair_scale U L,A.pair_comm _ (log ∘ g),A.pair_scale L L,A.log_energy G P,
      A.shift_energy h]
    have X := (l z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (q _) (le_add_of_nonneg_right i.le) 2) (sq_nonneg B))
    have := P (γ z)
    change A.pair f f (γ z) ≤ B^2*g (γ z)^2 at X
    field_simp
    linarith only [X]
  simp only [u,Pi.smul_apply,smul_eq_mul,Function.comp_apply,g,e,zero_add] at M
  have E : log ε = log (f (γ b)) - (B*R+1) := by
    unfold ε
    rw [log_div w.ne' (exp_pos _).ne',log_exp]
  have F := Real.log_le_log w (le_add_of_nonneg_right i.le)
  field_simp at M
  linarith
end DiffusionSymbol
end
end LiYau
