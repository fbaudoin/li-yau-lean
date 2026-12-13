import LiYau.SymbolRootSub

/-! # The excess over the initial Bernstein bound has finite L² norm -/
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
variable {v : X → ℝ}
local notation "G" => A.pair
variable {B a t r : ℝ} {u : ℝ → X → ℝ}
open Curvature

def excess (a B : ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  A.root a B u t x + -√(5*B^2+1)

theorem excess_square (v : |u t x| ≤ B) (a : ℝ) :
    (max (A.excess a B u t x) 0)^2 ≤ (t-a)^2 * G (u t) (u t) x := by
  have P := A.pair_nonneg (u t) x
  rcases le_total (A.excess a B u t x) 0 with j|j
  · rw [max_eq_right j,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left j]
  have z := Real.sq_sqrt (A.bern_pos a B u t x).le
  change A.root a B u t x ^ 2 = (t-a)^2 * G (u t) (u t) x +
    u t x * u t x + (4*B^2+1) at z
  have h := mul_nonneg j (Real.sqrt_nonneg (5*B^2+1))
  unfold excess at h ⊢
  linarith only [h,z,sq_le_sq.mpr (v.trans (le_abs_self B)),
    Real.sq_sqrt (show 0 ≤ 5*B^2+1 by positivity)]

theorem excess_nonpos (v : |u a x| ≤ B) : A.excess a B u a x ≤ 0 := by
  have h := A.excess_square v a
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  exact le_trans (le_max_left _ _) (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))).le

theorem gradient_of_excess (p : A.excess a B u t x ≤ 0) :
    (t-a)^2 * G (u t) (u t) x ≤ B^2 := by
  have h := pow_le_pow_left₀ (show 0 ≤ A.root a B u t x from Real.sqrt_nonneg _)
    (show A.root a B u t x ≤ √(5*B^2+1) from sub_nonpos.mp p) 2
  rw [root,Real.sq_sqrt (A.bern_pos _ _ _ _ _).le,Real.sq_sqrt (by positivity)] at h
  change (t-a)^2 * G (u t) (u t) x + u t x * u t x + (4*B^2+1) ≤ _ at h
  linarith only [h,sq_nonneg (u t x)]
end DiffusionSymbol
end
end LiYau
