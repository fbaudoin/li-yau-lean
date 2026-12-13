import LiYau.SymbolExcess
import LiYau.SymbolSquareComparison

/-! # The short-time Bernstein estimate from horizontal energy alone -/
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

theorem bernstein (i : 0 < a) (l : a < t)
    (j : ∀ r ∈ Icc a t, 2*(r-a)-2*ρ₁*(r-a)^2 ≤ 1) (x : X) :
    (t-a)^2 * G (u t) (u t) x ≤ B^2 := by
  have := s.locallyFinite
  obtain ⟨C,y⟩ := z a t i l
  have H := A.root_smooth a B b
  have c : Smooth I (Ioi 0) (A.excess a B u) := fun r hr x =>
    (H _ hr x).add contMDiffAt_const
  have I : Icc a t ⊆ Ioi 0 := fun _ h => i.trans_le h.1
  apply A.gradient_of_excess
  apply square_comparison s d isOpen_Ioi c I l.le (fun x => A.excess_nonpos (v a i x))
    (B:=(t-a)^2*C)
  · intro r hr y
    have q : 0 < r := I hr
    change timeD (shift (A.root a B u) (-√(5*B^2+1))) r y ≤
      L (fun x => A.root a B u r x + -√(5*B^2+1)) y
    rw [shift_time H _ q,A.op_translate s (H.slice q)]
    exact A.root_sub s h n b e q y (v r q y) (j r hr)
  intro r hr
  have E := (y r hr).1.const_mul ((t-a)^2)
  have D (x) : (max (A.excess a B u r x) 0)^2 ≤ (t-a)^2 * G (u r) (u r) x :=
    (A.excess_square (v r (I hr) x) a).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hr.1) (sub_le_sub_right hr.2 a) 2)
      (A.pair_nonneg _ _))
  have C' := ((c.slice (I hr)).continuous.max (continuous_const (y:=(0:ℝ)))).pow 2
  have F : Integrable (fun x => (max (A.excess a B u r x) 0)^2) μ :=
    E.mono' C'.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact D x)
  refine ⟨F,(integral_mono F E D).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (y r hr).2 (sq_nonneg _)
end DiffusionSymbol
end
end LiYau
