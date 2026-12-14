import LiYau.SymbolBEExpansion

/-! # Self-improvement of the ordinary Bochner inequality in dual form -/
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
variable {ρ₁ N : ℝ}
variable (h : A.BakryEmery s ρ₁ N) (n : 0 < N)
/-- The Bochner inequality evaluated at a single point. -/
def BakryAt (ρ₁ N : ℝ) (x : X) : Prop :=
  ∀ f : X → ℝ, CMDiff ∞ f →
    (L f x)^2/N + ρ₁ * G f f x ≤ L (G f f) x / 2 - G f (L f) x

include h n

omit h in
theorem bochner_product_at (c : CMDiff ∞ f) (d : CMDiff ∞ g) (i : f x = 0) (j : g x = 1) (H₀ : A.BakryAt s ρ₁ N x) :
    ρ₁ * G f f x ≤ L (G f f) x / 2 - G f (L f) x +
      2 * G g (G f f) x + 4 * G f f x * G g g x := by
  have B := H₀ _ (c.mul d)
  rw [A.op_product_energy s c d i j,A.pair_op_product s c d i j,A.product_energy c d] at B
  simp only [Pi.mul_apply,Pi.add_apply,i,j,mul_zero,zero_mul,add_zero,one_mul] at B
  linarith only [B,A.mixed_square f g x,div_nonneg (sq_nonneg (L (f*g) x)) n.le]

theorem bochner_product (c : CMDiff ∞ f) (d : CMDiff ∞ g) (i : f x = 0) (j : g x = 1) :
    ρ₁ * G f f x ≤ L (G f f) x / 2 - G f (L f) x +
      2 * G g (G f f) x + 4 * G f f x * G g g x :=
  A.bochner_product_at s n c d i j (fun f c => h f c x)

omit h in
theorem bochner_dual_at (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) (H₀ : A.BakryAt s ρ₁ N x) :
    G g (G f f) x ≤ L (G f f) x / 2 - G f (L f) x - ρ₁ * G f f x +
      G f f x * G g g x := by
  let F := fun y => f y + -f x
  let r : ℝ := -(1/2)
  let W := fun y => (r • g) y + (1 - (r • g) x)
  have C : CMDiff ∞ F := c.add contMDiff_const
  have J : CMDiff ∞ (r • g) := contMDiff_const.mul d
  have D : CMDiff ∞ W := J.add contMDiff_const
  have B := A.bochner_product_at s n C D (x:=x) (by simp [F]) (by simp [W]) H₀
  have E : G F F = G f f := funext (A.shift_energy c _)
  have Q : G W W x = r*(r * G g g x) := by
    rw [A.shift_energy J,A.pair_scale J d,A.pair_comm (r • g),A.pair_scale d d]
  have Y : G W (G f f) x = r * G g (G f f) x := by
    rw [A.pair_comm,A.pair_translate J,A.pair_scale (A.pair_reg c c) d,A.pair_comm g]
  have P : G F (L F) x = G f (L f) x := by
    rw [A.op_translate s c,A.pair_comm,A.pair_translate c,A.pair_comm]
  rw [E,Q,Y,P] at B
  unfold r at B
  linarith only [B]
theorem bochner_dual (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    G g (G f f) x ≤ L (G f f) x / 2 - G f (L f) x - ρ₁ * G f f x +
      G f f x * G g g x :=
  A.bochner_dual_at s n c d x (fun f c => h f c x)

end DiffusionSymbol
end
end LiYau
