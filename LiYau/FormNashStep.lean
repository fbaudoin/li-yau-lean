import LiYau.FormNashData
import LiYau.FormNashSplit
import LiYau.NashParameters

/-! # The weighted Nash contraction from radius r/2 to r -/
open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

variable {n : ℕ} {l ε : ℝ} {φ : X → ℝ} {v : Lp ℝ 2 μ}

theorem nash_step (pε : 0 < ε) (u : ε ≤ 1) (hl : 1 ≤ l)
    (q : (exp (2*l*n)*(4*C*ε^2*c^3) + exp (8*l^2 - 2*l*((n:ℝ)-1)))*c ≤ 1/2)
    (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ A) (f : ∀ x, 0 ≤ φ x)
    (hr : 0 < r) (j : r ≤ R)
    (i : ∀ x ∈ ball o (n*r), φ x ≤ n*r)
    (y : ∀ x ∉ ball o (n*r), ((n:ℝ)-1)*r ≤ φ x)
    (I : Integrable (h.heat (r^2) v) μ) (L : (∫ y, |h.heat (r^2) v y| ∂μ) ≤ M)
    (z : weightedMass h v (r/2) l φ ≤ nashBase c l ε n * M^2/(μ (ball o (r/2))).toReal) :
    weightedMass h v r l φ ≤ nashBase c l ε n * M^2/(μ (ball o r)).toReal := by
  let G := K.intrinsicShort h d m
  have B := G.volume_double hc Dbl (half_pos hr) (by linarith) o
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at B
  have E := weighted_lower h d m v a b f (zero_le_one.trans hl) (half_pos hr)
  have H := K.local_nash (M:=M) h d m hc Dbl hC P pε u hr j n o (h.heatLift v (r^2))
  rw [h.j_heatLift _ (pow_pos hr 2)] at H
  exact nash_unroll hc hC pε q (G.V_pos o hr) (G.V_pos o (half_pos hr)) B
    ((sq_nonneg _).trans E) z ((h.heat_energy_step v hr).trans
      (mul_le_mul_of_nonneg_left E zero_le_two)) (H I L)
    (K.weighted_split h d m v a b (zero_le_one.trans hl) hr n i y)

end Kernel
end
end LiYau.FormData.IsDirichlet
