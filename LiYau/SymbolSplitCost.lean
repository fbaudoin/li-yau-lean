import LiYau.SymbolSplitProbe

/-! # Quadratic costs of the corrected test differentials -/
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

variable {Z : DiffusionSymbol I X} {v C r q : ℝ} {w y : X → ℝ}
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] [I.Boundaryless] in
theorem pair_direction (A : DiffusionSymbol I X) (a : CMDiff ∞ w) (b : CMDiff ∞ y)
    (r q : ℝ) (c : CMDiff ∞ f) (x : X) :
    A.pair (r • w + q • y) f x = r*A.pair w f x + q*A.pair y f x := by
  have P : CMDiff ∞ (r • w) := contMDiff_const.mul a
  have Q : CMDiff ∞ (q • y) := contMDiff_const.mul b
  rw [A.pair_comm,A.pair_plus c P Q,A.pair_scale c a,A.pair_scale c b,
    A.pair_comm w,A.pair_comm y]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] [I.Boundaryless] in
theorem pair_cost (A : DiffusionSymbol I X) (a : CMDiff ∞ w) (b : CMDiff ∞ y)
    (r q : ℝ) (x : X) :
    A.pair (r • w + q • y) (r • w + q • y) x ≤
      2*r^2*A.pair w w x + 2*q^2*A.pair y y x := by
  have D (r q : ℝ) : CMDiff ∞ (r • w + q • y) :=
    (contMDiff_const.mul a).add (contMDiff_const.mul b)
  have L (r q : ℝ) : A.pair (r • w + q • y) (r • w + q • y) x =
      r*(r*A.pair w w x+q*A.pair y w x)+q*(r*A.pair w y x+q*A.pair y y x) := by
    rw [A.pair_direction a b _ _ (D _ _),A.pair_comm w,A.pair_comm y (r • w + q • y),
      A.pair_direction a b _ _ a,A.pair_direction a b _ _ b]
  have H := A.pair_nonneg (r • w + (-q) • y) x
  rw [L] at H
  rw [L]
  linarith only [H]

theorem direction_cost {D W Y P : ℝ} (p : 0 < v) (k : 0 ≤ C) (l : v*C ≤ 1)
    (R : r^2 ≤ 16) (Q : q^2 ≤ 4) (d : 0 ≤ D)
    (i : W ≤ D) (j : Y ≤ C ^ 2 * D)
    (b : P ≤ 2*r^2*W + 2*(q*v)^2*Y) : P ≤ 40*D := by
  have L := pow_le_pow_left₀ (mul_nonneg p.le k) l 2
  have E := mul_le_mul_of_nonneg_right (mul_le_mul Q L (sq_nonneg _) (by norm_num)) d
  linarith only [b,E,mul_le_mul_of_nonneg_right R d,
    mul_le_mul_of_nonneg_left i (show 0 ≤ 2*r^2 by positivity),
    mul_le_mul_of_nonneg_left j (show 0 ≤ 2*(q*v)^2 by positivity)]
end DiffusionSymbol
end
end LiYau
