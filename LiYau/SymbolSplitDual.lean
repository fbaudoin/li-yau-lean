import LiYau.SymbolMixedVariation

/-! # Directional Bochner estimate for two possibly overlapping symbols -/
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
variable (A)
include s
variable [I.Boundaryless]
local notation "G" => A.pair
local notation "L" => A.operator s
variable (Z : DiffusionSymbol I X)
local notation "V" => Z.pair
variable {ρ κ R N : ℝ} (j : (A.calculus s Z).Commutes)
  (cd : (A.calculus s Z).CD (-R) ρ κ N) (n : 0 < N)
include j cd n

theorem dual_normal (c : CMDiff ∞ f) (d : CMDiff ∞ g) (i : f x = 0)
    (w : g x = 1) {v : ℝ} (p : 0 < v) :
    (R-κ/v)*G f f x + ρ*V f f x ≤
      L (G f f) x / 2 - G f (L f) x + 2*G g (G f f) x + 4*G f f x * G g g x +
      v * (L (V f f) x / 2 - V f (L f) x + G g (V f f) x + V g (G f f) x + 2*V f f x * G g g x + 2*G f f x*V g g x) := by
  have B := cd _ (c.mul d) x v p
  simp only [calculus,Curvature.Calculus.iter,neg_neg] at B
  rw [A.op_product_energy s c d i w,A.pair_op_product s c d i w,
    A.op_mixed_energy s Z c d i w,A.pair_mixed_op s Z c d i w,
    A.product_energy c d,Z.product_energy c d] at B
  have E := A.polarized_commutes s Z j c d x
  have U : 2*G f g x*V f g x ≤ V f f x*G g g x + G f f x*V g g x := by
    have H := mul_le_mul (A.mixed_square f g x) (Z.mixed_square f g x) (sq_nonneg _)
      (mul_nonneg (A.pair_nonneg _ _) (A.pair_nonneg _ _))
    by_contra! h
    have M := pow_lt_pow_left₀ h (add_nonneg
      (mul_nonneg (Z.pair_nonneg _ _) (A.pair_nonneg _ _))
      (mul_nonneg (A.pair_nonneg _ _) (Z.pair_nonneg _ _))) (by decide : 2 ≠ 0)
    linarith only [M,H,sq_nonneg (V f f x*G g g x - G f f x*V g g x)]
  simp only [Pi.mul_apply,Pi.add_apply,i,w,mul_zero,zero_mul,add_zero,one_mul] at B
  linarith only [B,congrArg (v * ·) E,A.mixed_square f g x,mul_le_mul_of_nonneg_left U p.le,
    div_nonneg (sq_nonneg (L (f*g) x)) n.le]

theorem dual_direction (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X)
    {v : ℝ} (p : 0 < v) (r : ℝ) :
    (R-κ/v)*G f f x + ρ*V f f x ≤
      L (G f f) x / 2 - G f (L f) x + 2*r*G g (G f f) x + 4*r^2*G f f x * G g g x +
      v * (L (V f f) x / 2 - V f (L f) x + r*G g (V f f) x + r*V g (G f f) x + 2*r^2*V f f x * G g g x + 2*r^2*G f f x*V g g x) := by
  let F := fun y => f y + -f x
  let W := fun y => (r • g) y + (1 - (r • g) x)
  have C : CMDiff ∞ F := c.add contMDiff_const
  have J : CMDiff ∞ (r • g) := contMDiff_const.mul d
  have D : CMDiff ∞ W := J.add contMDiff_const
  have B := A.dual_normal s Z j cd n C D (x:=x) (by simp [F]) (by simp [W]) p
  have E (T : DiffusionSymbol I X) : T.pair F F = T.pair f f := funext (T.shift_energy c _)
  have Q (T : DiffusionSymbol I X) : T.pair W W x = r*(r * T.pair g g x) := by
    rw [T.shift_energy J,T.pair_scale J d,T.pair_comm (r • g),T.pair_scale d d]
  have Y (S T : DiffusionSymbol I X) : S.pair W (T.pair f f) x = r * S.pair g (T.pair f f) x := by
    rw [S.pair_comm,S.pair_translate J,S.pair_scale (T.pair_reg c c) d,S.pair_comm g]
  have P (T : DiffusionSymbol I X) : T.pair F (L F) x = T.pair f (L f) x := by
    rw [A.op_translate s c,T.pair_comm,T.pair_translate c,T.pair_comm]
  rw [E A,E Z,Q A,Q Z,Y A A,Y A Z,Y Z A,P A,P Z] at B
  linarith only [B]
end DiffusionSymbol
end
end LiYau
