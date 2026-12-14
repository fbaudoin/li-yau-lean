import LiYau.SymbolLiftCost

/-! # Mixing the two curvature parameters for first-order localization -/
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

open Curvature
variable [I.Boundaryless]

variable {Z : DiffusionSymbol I X} {ρ κ R N : ℝ}
  (j : (A.calculus s Z).Commutes)
  (cd : (A.calculus s Z).CD (-R) ρ κ N) (n : 0 < N)
include s j cd n
local notation "G" => A.pair
local notation "V" => Z.pair
local notation "L" => A.operator s

theorem split_direction (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X)
    {v : ℝ} (p : 0 < v) (a : ℝ) :
    a^2*((R-κ/v)*G f f x + ρ*V f f x) ≤
      a^2*(L (G f f) x / 2 - G f (L f) x) + 2*a*G g (G f f) x + 4*G f f x * G g g x +
      v * (a^2*(L (V f f) x / 2 - V f (L f) x) + a*G g (V f f) x + a*V g (G f f) x + 2*V f f x * G g g x + 2*G f f x*V g g x) := by
  by_cases h : a = 0
  · rw [h]
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add]
    have := A.pair_nonneg f x
    have := Z.pair_nonneg f x
    have := A.pair_nonneg g x
    have := Z.pair_nonneg g x
    positivity
  have H := A.dual_direction s Z j cd n c d x p (1/a)
  have U := mul_le_mul_of_nonneg_left H (sq_nonneg a)
  apply U.trans
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 2000000 in
/-- Mixing two CD parameters for the differential of a single test. -/
theorem cost_mix {V₀ : ℝ} {Φ : X → ℝ} (t : A.LiftControl Z g V₀ Φ) (k : 0 ≤ κ) (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X)
    {v : ℝ} (p : 0 < v) (l : v ≤ V₀) (a : ℝ) {b : ℝ} (i : b = 1 ∨ b = 2) :
    a^2*((R-2*κ/v)*G f f x + ρ*V f f x) ≤
      a^2*(L (G f f) x / 2 - G f (L f) x) + a*G g (G f f) x +
      v * (a^2*(L (V f f) x / 2 - V f (L f) x) + b*a*G g (V f f) x) +
      500*(G f f x + v*V f f x)*(Φ x) := by
  let lhs₀ := fun x => a^2*((R-2*κ/v)*G f f x + ρ*V f f x)
  let rhs₀ := fun x => a^2*(L (G f f) x / 2 - G f (L f) x) + a*G g (G f f) x +
      v * (a^2*(L (V f f) x / 2 - V f (L f) x) + b*a*G g (V f f) x) +
      500*(G f f x + v*V f f x)*(Φ x)
  have P₀ : Continuous lhs₀ := by
    have := (A.pair_reg c c).continuous
    have := (Z.pair_reg c c).continuous
    unfold lhs₀
    fun_prop
  have Q₀ : Continuous rhs₀ := by
    have := (A.pair_reg c c).continuous
    have := (Z.pair_reg c c).continuous
    have := (A.pair_reg d d).continuous
    have := (A.op_smooth s (A.pair_reg c c)).continuous
    have := (A.op_smooth s (Z.pair_reg c c)).continuous
    have := (A.pair_reg c (A.op_smooth s c)).continuous
    have := (Z.pair_reg c (A.op_smooth s c)).continuous
    have := (A.pair_reg d (A.pair_reg c c)).continuous
    have := (A.pair_reg d (Z.pair_reg c c)).continuous
    have := t.1
    unfold rhs₀
    fun_prop
  -- Neither the minimizing lift nor the correction has to vary smoothly.
  -- All terms that survive the pointwise calculation are continuous.
  refine closure_minimal (s:={x | ∀ z, 0 < z → z ≤ V₀ → A.LiftCost Z g x z (Φ x)}) ?_ (isClosed_le P₀ Q₀) (t.2.2 x)
  intro x hx
  change lhs₀ x ≤ rhs₀ x
  unfold lhs₀ rhs₀
  obtain ⟨_,w,y,dw,dy,E₁,E₂,E₃,E₄,E₅,E₆⟩ := hx v p l
  have P := A.pair_nonneg f x
  have H := Z.pair_nonneg f x
  have D := (A.pair_nonneg g x).trans (t.2.1 x)
  let D₀ := Φ x
  have B (n' : ℝ) (h : 0 < n') (o : n' ≤ 4*v) (r q : ℝ)
      (R₁ : r^2 ≤ 16) (Q₁ : q^2 ≤ 4) :
      a^2*((R-κ/n')*G f f x + ρ*V f f x) ≤
        a^2*(L (G f f) x / 2 - G f (L f) x) +
        2*a*(r*G g (G f f) x + q*v*V w (G f f) x) +
        n'*(a^2*(L (V f f) x / 2 - V f (L f) x) +
          a*(r*G g (V f f) x + q*v*V w (V f f) x) +
          a*(r*V w (G f f) x + q*v*V y (G f f) x)) +
        500*(G f f x + v*V f f x)*(Φ x) := by
    let u := r • w + (q*v) • y
    have du : CMDiff ∞ u := (contMDiff_const.mul dw).add (contMDiff_const.mul dy)
    have DA : G u u x ≤ 40*D₀ :=
      direction_cost one_pos zero_le_one (by norm_num) R₁ Q₁ D E₃
        (Y:=v^2*G y y x) (by simpa using E₅) (by
          unfold u
          linarith only [A.pair_cost dw dy r (q*v) x])
    have DZ : v*V u u x ≤ 40*D₀ :=
      direction_cost one_pos zero_le_one (by norm_num) R₁ Q₁ D E₄
        (Y:=v^3*V y y x) (by simpa using E₆) (by
          unfold u
          linarith only [mul_le_mul_of_nonneg_left (Z.pair_cost dw dy r (q*v) x) p.le])
    unfold D₀ at DA DZ
    have S := split_direction s j cd n c du x h a
    unfold u at S
    rw [A.pair_direction dw dy _ _ (A.pair_reg c c),A.pair_direction dw dy _ _ (Z.pair_reg c c),
      Z.pair_direction dw dy _ _ (A.pair_reg c c),E₁,E₁,E₂,E₂] at S
    have Y₁ : n'*G u u x ≤ 160*v*(Φ x) := by
      linarith only [mul_le_mul o DA (A.pair_nonneg _ _) (by positivity)]
    have Y₂ : n'*V u u x ≤ 160*(Φ x) := by
      linarith only [mul_le_mul_of_nonneg_right o (Z.pair_nonneg u x),DZ]
    unfold u at DA Y₁ Y₂
    linarith only [S,mul_le_mul_of_nonneg_left Y₁ H,mul_le_mul_of_nonneg_left Y₂ P,
      mul_le_mul_of_nonneg_left DA P,mul_nonneg P D,mul_nonneg (mul_nonneg p.le H) D]
  -- Average CD at 4v and v/2 with weights 1/7 and 6/7. In each
  -- perturbation r w + q v y the correction y satisfies Ay = Zw
  -- on differentials. The weighted means of r and q are 1/2 and
  -- -b/2, while their means weighted also by the CD parameter
  -- are bv and zero. Thus both unwanted auxiliary derivatives cancel.
  have Q := B (4*v) (by positivity) le_rfl
  have W := B (v/2) (half_pos p) (by linarith)
  have F : 0 ≤ a^2*(κ/v)*G f f x := by positivity
  have M : κ/(4*v) = (κ/v)/4 := by ring
  have U : κ/(v/2) = 2*(κ/v) := by ring
  have T : 2*κ/v = 2*(κ/v) := by ring
  simp only [M,U,T] at Q W ⊢
  rcases i with rfl|rfl
  · linarith only [Q (3/2) (1/2) (by norm_num) (by norm_num),W (1/3) (-2/3) (by norm_num) (by norm_num),F]
  linarith only [Q (7/2) 1 (by norm_num) (by norm_num),W 0 (-4/3) (by norm_num) (by norm_num),F]
variable {C : ℝ} (t : A.BoundedOverlap Z C) (k₀ : 0 ≤ C)
include t k₀
set_option maxHeartbeats 2000000 in
/-- Localize both iterated energies without differentiating a cutoff twice.
The coefficient b is 1 for the common squared cutoff and 2 when the
auxiliary term has a fourth power. Only the small parameters vC ≤ 1
are needed. The numerical constant 500 is a uniform upper bound. -/
theorem split_mix (k : 0 ≤ κ) (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X)
    {v : ℝ} (p : 0 < v) (l : v*C ≤ 1) (a : ℝ) {b : ℝ} (i : b = 1 ∨ b = 2) :
    a^2*((R-2*κ/v)*G f f x + ρ*V f f x) ≤
      a^2*(L (G f f) x / 2 - G f (L f) x) + a*G g (G f f) x +
      v * (a^2*(L (V f f) x / 2 - V f (L f) x) + b*a*G g (V f f) x) +
      500*(G f f x + v*V f f x)*G g g x := by
  simpa only [one_mul] using cost_mix s j cd n ((t.testCost k₀ d l).control d) k c d x p le_rfl a i
end DiffusionSymbol
end
end LiYau
