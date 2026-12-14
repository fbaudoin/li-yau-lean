import LiYau.SymbolCompactTest
import LiYau.SymbolSplitMix

/-! # Localized curvature estimate with different weights on the two energies -/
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

set_option maxHeartbeats 800000 in
/-- Scalar estimate for both localization steps. With elapsed time r,
use parameter c r y. Taking y = g² and δ = 1 gives the integrated energy
estimate. Taking y = 1 and δ = g² gives the Bernstein estimate. -/
theorem split_scalar {a z l m v w r g h u D ρ κ R T c y b δ : ℝ}
    (i : 0 ≤ a) (j : 0 ≤ z) (p : 0 < c) (q : 0 < r) (t : r ≤ T)
    (e : g^2 ≤ 1) (d : 0 ≤ D) (K : 0 ≤ κ) (C : c*(2+1000*T) ≤ 2*ρ)
    (Y : y = 1 ∨ y = g^2) (S : y*δ = g^2)
    (cd : ∀ n : ℝ, 0 < n → n ≤ c*T → g^2*((R-2*κ/n)*a+ρ*z) ≤
      g^2*(l/2-v)+g*h+n*(g^2*(m/2-w)+b*g*u)+500*(a+n*z)*D) :
    a*g^2 + r*((2*v-l)*g^2-2*g*h) + 2*c*r*z*g^2*y +
      c*r^2*y*((2*w-m)*g^2-2*b*g*u) ≤
      (1+2*|R| *T)*a*g^2 + 4*κ/c*a*(if y = 1 then g^2 else 1) +
      1000*T*a*D + 1000*c*T^2*z*y*max (D-δ) 0 := by
  have P := q.trans_le t
  have U : 0 ≤ y := by rcases Y with rfl|rfl <;> positivity
  have F : -r*R ≤ T*|R| := by
    rw [neg_mul,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs R) q.le).trans
      (mul_le_mul_of_nonneg_right t (abs_nonneg _))
  have Z : 2*c*r*z*g^2*y + 1000*r*c*r*y*z*D ≤
      2*r*g^2*ρ*z + 1000*c*T^2*z*y*max (D-δ) 0 := by
    have B : y ≤ 1 := Y.elim (fun h => h.le) (fun h => h.trans_le e)
    have L : (2*c*y+1000*c*r) ≤ 2*ρ := calc
      _ ≤ c*(2+1000*r) := by linarith only [mul_le_mul_of_nonneg_left B p.le]
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left (by linarith only [t]) p.le) C
    have J : D ≤ δ + max (D-δ) 0 := by linarith only [le_max_left (D-δ) 0]
    linarith only [congrArg (fun a => 1000*r*c*r*z*a) S,mul_le_mul_of_nonneg_right L (show 0 ≤ r*g^2*z by positivity),
      mul_le_mul_of_nonneg_left J (show 0 ≤ 1000*r*c*r*y*z by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.le t 2)
        (show 0 ≤ 1000*c*z*y*max (D-δ) 0 by positivity)]
  rcases U.eq_or_lt with E|U
  · have G : g = 0 := by rcases Y with h|h <;> nlinarith
    rw [← E,G]
    simp
    positivity
  have B : 2*r*g^2*(2*κ/(c*r*y))*a = 4*κ/c*a*(if y = 1 then g^2 else 1) := by
    split_ifs with h
    · rw [h]; field_simp; ring
    rw [Y.resolve_left h] at U ⊢
    have : g ≠ 0 := by intro A; simp [A] at U
    field_simp; ring
  have D₀ : c*r*y ≤ c*T := (mul_le_of_le_one_right (by positivity)
    (Y.elim (fun h => h.le) (fun h => h.trans_le e))).trans (mul_le_mul_of_nonneg_left t p.le)
  linarith only [B,Z,mul_le_mul_of_nonneg_left (cd (c*r*y) (by positivity) D₀)
    (show 0 ≤ 2*r by positivity),mul_le_mul_of_nonneg_right F
      (show 0 ≤ a*g^2 by positivity),mul_le_mul_of_nonneg_right t
        (show 0 ≤ a*D by positivity)]
end DiffusionSymbol
end
end LiYau
