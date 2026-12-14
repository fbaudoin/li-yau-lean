import LiYau.SymbolBakry
import LiYau.SymbolSquareComparison

/-! # Bernstein comparison outside a compact region -/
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
variable {D : Set X} (h : ∀ x ∉ D, A.BakryAt s ρ₁ N x) (n : 0 < N)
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

theorem exterior_bernstein (i : 0 < a) (l : a < t)
    (j : ∀ r ∈ Icc a t, 2*(r-a)-2*ρ₁*(r-a)^2 ≤ 1)
    (control : ∀ r ∈ Icc a t, ∀ x ∈ D, (r-a)^2 * G (u r) (u r) x + (u r x)^2 ≤ B^2)
    (x : X) :
    (t-a)^2 * G (u t) (u t) x ≤ B^2 := by
  have := s.locallyFinite
  obtain ⟨C,y⟩ := z a t i l
  have H := A.root_smooth a B b
  have c : Smooth I (Ioi 0) (A.excess a B u) := fun r hr x =>
    (H _ hr x).add contMDiffAt_const
  have I : Icc a t ⊆ Ioi 0 := fun _ h => i.trans_le h.1
  apply A.gradient_of_excess
  refine square_comparison_positive s d isOpen_Ioi c I l.le
    (fun x => A.excess_nonpos (v a i x)) (B:=(t-a)^2*C) ?_ ?_ x
  swap
  · intro r hr y pos
    have out : y ∉ D := by
      intro hy
      have f := control r hr y hy
      have U : A.bern a B u r y ≤ 5*B^2+1 := by
        change (r-a)^2 * G (u r) (u r) y + u r y * u r y + (4*B^2+1) ≤ _
        linarith only [f]
      exact (not_lt_of_ge (Real.sqrt_le_sqrt U)) (sub_pos.mp pos)
    have q : 0 < r := I hr
    change timeD (shift (A.root a B u) (-√(5*B^2+1))) r y ≤
      L (fun x => A.root a B u r x + -√(5*B^2+1)) y
    rw [shift_time H _ q,A.op_translate s (H.slice q)]
    exact A.root_sub_at s n b e q y (v r q y) (j r hr) (h y out)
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
theorem exterior_gradient (compact : IsCompact D) (a T : ℝ) (i : 0 < a) :
    ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x, G (u t) (u t) x ≤ M := by
  have C : Continuous (fun r : ℝ => 2*r - 2*ρ₁*r^2) := by fun_prop
  obtain ⟨ε,j,g⟩ := Metric.mem_nhds_iff.mp
    (C.continuousAt.eventually (gt_mem_nhds (show 2*(0:ℝ) - 2*ρ₁*0^2 < 1 by norm_num)))
  obtain ⟨r,k,l⟩ := exists_between (lt_min i j)
  have ir := l.trans_le (min_le_left _ _)
  have V : ContinuousOn (fun z : ℝ × X => G (u z.1) (u z.1) z.2) (Icc (a-r) T ×ˢ D) :=
    fun z hz => (A.pair_smooth isOpen_Ioi b _ ((sub_pos.mpr ir).trans_le hz.1.1) _).continuousAt.continuousWithinAt
  obtain ⟨M,m⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn V
  let B₁ := √(r^2 * |M| + B^2)
  have V' (t) (ht : 0 < t) (x) : |u t x| ≤ B₁ := by
    apply (v t ht x).trans
    apply (le_abs_self B).trans
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  refine ⟨B₁^2/r^2,fun t ht x => ?_⟩
  have q : ∀ s ∈ Icc (t-r) t, 2*(s-(t-r)) - 2*ρ₁*(s-(t-r))^2 ≤ 1 := by
    intro s hs
    apply le_of_lt
    apply g
    change s-(t-r) ∈ ball (0:ℝ) ε
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith only [hs.2,l.trans_le (min_le_right a ε)]
  have D := A.exterior_bernstein s h n b e d V' z
    (sub_pos.mpr ((l.trans_le (min_le_left _ _)).trans_le ht.1)) (sub_lt_self t k) q (by
      intro w hw y hy
      have W : w ∈ Icc (a-r) T := ⟨(sub_le_sub_right ht.1 r).trans hw.1,hw.2.trans ht.2⟩
      have F : G (u w) (u w) y ≤ |M| :=
        (le_abs_self _).trans ((m (w,y) ⟨W,hy⟩).trans (le_abs_self _))
      unfold B₁
      rw [Real.sq_sqrt (by positivity)]
      exact add_le_add (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hw.1)
        (by linarith only [hw.2]) 2) F (A.pair_nonneg _ _) (sq_nonneg _))
        (sq_le_sq.mpr ((v w ((sub_pos.mpr ir).trans_le W.1) y).trans (le_abs_self _)))) x
  rw [sub_sub_cancel] at D
  exact (le_div_iff₀' (by positivity : 0 < r^2)).mpr D
end DiffusionSymbol
end
end LiYau
