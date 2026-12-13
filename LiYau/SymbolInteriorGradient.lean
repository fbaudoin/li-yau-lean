import LiYau.SymbolBernsteinWindow

/-! # Interior gradient boundedness for bounded heat solutions of finite energy -/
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
include h n
open Curvature
variable {u : ℝ → X → ℝ} {a B t : ℝ}
  (b : Smooth I (Ioi 0) u)
include b
variable (e : ∀ t > 0, timeD u t = A.operator s (u t))
include e
variable [CompleteSpace X] (d : A.SubunitDistance) (v : ∀ t > 0, ∀ x, |u t x| ≤ B)
  (z : FiniteSize μ (fun r => A.pair (u r) (u r)))
include d v z

theorem interior_gradient (a T : ℝ) (i : 0 < a) :
    ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x, G (u t) (u t) x ≤ M := by
  have C : Continuous (fun r : ℝ => 2*r - 2*ρ₁*r^2) := by fun_prop
  obtain ⟨ε,j,g⟩ := Metric.mem_nhds_iff.mp
    (C.continuousAt.eventually (gt_mem_nhds (show 2*(0:ℝ) - 2*ρ₁*0^2 < 1 by norm_num)))
  obtain ⟨r,k,l⟩ := exists_between (lt_min i j)
  refine ⟨B^2/r^2,fun t ht x => ?_⟩
  have q : ∀ s ∈ Icc (t-r) t, 2*(s-(t-r)) - 2*ρ₁*(s-(t-r))^2 ≤ 1 := by
    intro s hs
    apply le_of_lt
    apply g
    change s-(t-r) ∈ ball (0:ℝ) ε
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith only [hs.2,l.trans_le (min_le_right a ε)]
  have D := A.bernstein s h n b e d v z
    (sub_pos.mpr ((l.trans_le (min_le_left _ _)).trans_le ht.1)) (sub_lt_self t k) q x
  rw [sub_sub_cancel] at D
  exact (le_div_iff₀' (by positivity : 0 < r^2)).mpr D
end DiffusionSymbol
end
end LiYau
