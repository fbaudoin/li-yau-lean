import LiYau.BookTraceFlux
import LiYau.BookProduct

/-! # Green's identity on the compact Lipschitz core -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
variable {G : Point N d → Flat d} {F φ : Flat d → ℝ} {D₀ : Flat d → Flat d}
local notation "τ" => (volume : Measure (Flat d))
local notation "σ" => (volume : Measure (Base d))
variable {T : Base d → ℝ}

theorem lip_flux (l : LipschitzWith K F) (k : HasCompactSupport F)
    (m : LipschitzWith L φ) (p : HasCompactSupport φ) (v : Flat d) :
    (∫ x, φ x * inner ℝ (gradient F x) v ∂half d) +
    (∫ x, F x * inner ℝ (gradient φ x) v ∂half d) =
      -v.snd * ∫ z, φ (edge z) * F (edge z) := by
  obtain ⟨C,c⟩ := lip_mul_any m p l k
  have a : MemLp F 2 (half d) := l.continuous.memLp_of_hasCompactSupport k
  have b : MemLp φ 2 (half d) := m.continuous.memLp_of_hasCompactSupport p
  have g := ((Euclidean.gradient_mem l k).restrict (upper d)).inner_const (𝕜 := ℝ) v
  have h := ((Euclidean.gradient_mem m p).restrict (upper d)).inner_const (𝕜 := ℝ) v
  refine Eq.trans ?_ (line_flux c k.mul_left v)
  refine Eq.trans (integral_add (b.integrable_mul g) (a.integrable_mul h)).symm ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae l.ae_differentiableAt,
    ae_restrict_of_ae m.ae_differentiableAt] with x u w
  simp only [Pi.mul_apply]
  rw [grad_line u,grad_line w,u.lineDeriv_eq_fderiv,w.lineDeriv_eq_fderiv,
    (w.mul u).lineDeriv_eq_fderiv,fderiv_mul w u]
  rfl

theorem lip_trace (l : LipschitzWith K F) (k : HasCompactSupport F) :
    HasTrace F (gradient F) (F ∘ edge) := by
  refine ⟨l.continuous.memLp_of_hasCompactSupport k,
    (Euclidean.gradient_mem l k).restrict _,(l.continuous.comp (edge_isometry d).continuous
      ).memLp_of_hasCompactSupport (compact_slice (edge_isometry d) k),?_⟩
  intro φ c p v
  obtain ⟨L,m⟩ := c.lipschitzWith_of_hasCompactSupport p (by simp)
  have e := lip_flux l k m p v
  have b : (∫ x, fderiv ℝ φ x (-v) * F x ∂half d) =
      -(∫ x, F x * inner ℝ (gradient φ x) v ∂half d) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have q := c.differentiable (by simp) x
    rw [grad_line q,q.lineDeriv_eq_fderiv,map_neg]
    ring
  simp only [Function.comp_apply,b]
  linarith


theorem normal_norm (d : ℕ) : ‖normal d‖ = 1 := by
  rw [← dist_zero_right,prod_dist_eq_of_L2]
  simp [normal]

theorem trace_bound (l : LipschitzWith K F) (k : HasCompactSupport F) :
    (∫ z, ‖F (edge z)‖^2) ≤ (∫ x, ‖F x‖^2 ∂half d) +
      (∫ x, ‖gradient F x‖^2 ∂half d) := by
  have e := lip_flux l k l k (normal d)
  have a := (lip_trace l k).value.norm.integrable_sq
  have b := (lip_trace l k).gradient.norm.integrable_sq
  have c := (lip_trace l k).value.integrable_mul
    ((lip_trace l k).gradient.inner_const (𝕜 := ℝ) (normal d))
  have p : -(∫ x, F x * inner ℝ (gradient F x) (normal d) ∂half d) +
      -(∫ x, F x * inner ℝ (gradient F x) (normal d) ∂half d) ≤
      (∫ x, ‖F x‖^2 ∂half d) + ∫ x, ‖gradient F x‖^2 ∂half d := by
    refine le_trans (le_of_eq ?_) (le_trans (integral_mono (c.neg.add c.neg) (a.add b) ?_)
      (integral_add a b).le)
    · simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
      rw [← integral_neg,integral_add (show Integrable (fun x => -(F x * inner ℝ (gradient F x) (normal d))) (half d) from c.neg) (by exact c.neg)]
    intro x
    have q := abs_real_inner_le_norm (gradient F x) (normal d)
    rw [normal_norm,mul_one] at q
    have r := mul_self_le_mul_self (abs_nonneg _) q
    rw [← sq,sq_abs] at r
    simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg (F x + inner ℝ (gradient F x) (normal d))]
  rw [show (normal d).snd = 1 from rfl,neg_one_mul] at e
  conv_lhs => simp only [Real.norm_eq_abs,sq_abs]
  simp_rw [← sq] at e
  linarith

end
end LiYau.Book
