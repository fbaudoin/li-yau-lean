import LiYau.SymbolCutoffAnalytic

/-! # Two-symbol Bochner variation and polarized commutation -/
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

omit s [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem cubic_expand (c : CMDiff ∞ f) (d : CMDiff ∞ g) (r : ℝ) (x : X) :
    G (f + r • g) (V (f + r • g) (f + r • g)) x =
    G f (V f f) x + r * (G g (V f f) x + 2 * G f (V f g) x) +
    r^2 * (G f (V g g) x + 2 * G g (V f g) x) + r^3 * G g (V g g) x := by
  have P : CMDiff ∞ (r • g) := contMDiff_const.mul d
  have h : V (f + r • g) (f + r • g) = V f f + (2*r) • V f g + (r^2) • V g g := by
    ext y
    rw [Z.pair_plus (c.add P) c P,Z.pair_comm _ f,Z.pair_comm _ (r • g),
      Z.pair_plus c c P,Z.pair_plus P c P,Z.pair_scale c d,Z.pair_scale P d,
      Z.pair_comm (r • g) f,Z.pair_comm (r • g) g,Z.pair_scale c d,Z.pair_scale d d]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have Q : CMDiff ∞ ((2*r) • V f g) := contMDiff_const.mul (Z.pair_reg c d)
  have R : CMDiff ∞ ((r^2) • V g g) := contMDiff_const.mul (Z.pair_reg d d)
  have E {v : X → ℝ} (k : CMDiff ∞ v) :
      G (f + r • g) v x = G f v x + r * G g v x := by
    rw [A.pair_comm,A.pair_plus k c P,A.pair_scale k d,A.pair_comm v f,A.pair_comm v g]
  rw [h,E (((Z.pair_reg c c).add Q).add R),A.pair_plus c ((Z.pair_reg c c).add Q) R,
    A.pair_plus d ((Z.pair_reg c c).add Q) R,A.pair_plus c (Z.pair_reg c c) Q,
    A.pair_plus d (Z.pair_reg c c) Q,A.pair_scale c (Z.pair_reg c d),
    A.pair_scale d (Z.pair_reg c d),A.pair_scale c (Z.pair_reg d d),
    A.pair_scale d (Z.pair_reg d d)]
  ring

theorem polarized_commutes (j : (A.calculus s Z).Commutes)
    (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    G g (V f f) x + 2*G f (V f g) x = V g (G f f) x + 2*V f (G f g) x := by
  have E (r : ℝ) := congrFun (j _ (c.add (show CMDiff ∞ (r • g) from contMDiff_const.mul d))) x
  have F := E 1
  have H := E (-1)
  have T := congrFun (j g d) x
  simp only [calculus,cubic_expand _ _ c d] at F H T
  linarith only [F,H,T]

theorem op_mixed_energy (c : CMDiff ∞ f) (d : CMDiff ∞ g) (i : f x = 0) (j : g x = 1) :
    L (V (f*g) (f*g)) x =
      L (V f f) x + 2 * (L g x) * V f f x + 2 * V f f x * G g g x + 2 * G f f x * V g g x +
      4 * G g (V f f) x + 2 * L f x * V f g x + 4 * G f g x * V f g x +
      4 * G f (V f g) x := by
  have a := (d.mul d).mul (Z.pair_reg c c)
  have b := (c.mul d).mul (Z.pair_reg c d)
  have e := (c.mul c).mul (Z.pair_reg d d)
  have v {w : X → ℝ} (l : CMDiff ∞ w) {u v : X → ℝ} (h : CMDiff ∞ u) (k : CMDiff ∞ v) :
      G (u*v) w x = u x * G v w x + v x * G u w x := by
    rw [A.pair_comm,A.pair_leibniz l h k,A.pair_comm w v,A.pair_comm w u]
  rw [Z.product_energy c d,A.op_add s ((a.add b).add b) e,A.op_add s (a.add b) b,
    A.op_add s a b]
  simp only [Pi.add_apply,A.op_product s (d.mul d) (Z.pair_reg c c),
    A.op_product s (c.mul d) (Z.pair_reg c d),A.op_product s (c.mul c) (Z.pair_reg d d),
    A.op_product s c d,A.op_product s c c,A.op_product s d d,
    v (Z.pair_reg c c) d d,v (Z.pair_reg c d) c d,v (Z.pair_reg d d) c c,Pi.mul_apply,i,j]
  ring

omit [I.Boundaryless] in
theorem pair_mixed_op (c : CMDiff ∞ f) (d : CMDiff ∞ g) (i : f x = 0) (j : g x = 1) :
    V (f*g) (L (f*g)) x =
      V f (L f) x + L g x * V f f x + L f x * V f g x + 2 * V f (G f g) x := by
  rw [Z.pair_comm,Z.pair_leibniz (A.op_smooth s (c.mul d)) c d,i,j,zero_mul,one_mul,
    zero_add,Z.pair_comm]
  have e : L (f*g) = f * L g + g * L f + (2:ℝ) • G f g := funext (A.op_product s c d)
  have a := c.mul (A.op_smooth s d)
  have b := d.mul (A.op_smooth s c)
  rw [e,Z.pair_plus c (a.add b) (show CMDiff ∞ ((2:ℝ) • G f g) from
    contMDiff_const.mul (A.pair_reg c d)),Z.pair_plus c a b,Z.pair_scale c (A.pair_reg c d),
    Z.pair_leibniz c c (A.op_smooth s d),Z.pair_leibniz c d (A.op_smooth s c),i,j]
  ring
end DiffusionSymbol
end
end LiYau
