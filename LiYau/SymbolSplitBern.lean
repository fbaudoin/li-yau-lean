import LiYau.SymbolDoubleBern
import LiYau.SymbolSplitCD
import LiYau.SymbolDrift

/-! # Two-gradient Bernstein subsolution under generalized CD -/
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

variable {Z : DiffusionSymbol I X} {ρ κ R N T c a t M B : ℝ} {u : ℝ → X → ℝ}
theorem cross_cost {g f H D L : ℝ} (h : 0 ≤ H) (d : 0 ≤ D) (b : L^2 ≤ H*D) :
    0 ≤ g^2*H + 4*g*f*L + 4*f^2*D := by
  by_contra! p
  have E : g^2*H + 4*f^2*D < -(4*g*f*L) := by linarith
  have F := pow_lt_pow_left₀ E (by positivity) (by decide : 2 ≠ 0)
  linarith only [F,sq_nonneg (g^2*H - 4*f^2*D),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 16*g^2*f^2 by positivity)]

def splitCost (A Z : DiffusionSymbol I X) (T c M : ℝ) (f : X → ℝ) (x : X) :=
  splitWeight A Z T c f x + 4*M*(f x)^2

include s
set_option maxHeartbeats 1500000 in
theorem cost_sub {Φ : X → ℝ} (tr : A.LiftControl Z g (c*T) Φ) (co : (A.calculus s Z).Commutes)
    (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (i : 0 < a) (l : a < t) (w : t ≤ T)
    (m : M = 1+2*|R| *T+4*κ/c) (B : ℝ) (d : CMDiff ∞ g) (y : ∀ x, g x ^ 2 ≤ 1) (x : X) :
    g x ^ 2 * (
    timeD (A.doubleBern Z u a c M B) t x - A.operator s (A.doubleBern Z u a c M B t) x) -
      A.pair (A.doubleBern Z u a c M B t) (g*g) x ≤
      splitCost A Z T c M (u t) x * (Φ x) := by
  have P := i.trans l
  have q := j.slice P
  have H := timeD_has (j t P x)
  have D := (hasDerivAt_id' t).sub_const a
  have L := ((((D.mul (A.pair_time isOpen_Ioi j P x)).add
    (((D.pow 2).const_mul c).mul (Z.pair_time isOpen_Ioi j P x))).add
      ((H.mul H).const_mul M)).add_const (-(M*B^2)))
  have E : timeD (A.doubleBern Z u a c M B) t x = _ := L.deriv
  have S (r : ℝ) (W : DiffusionSymbol I X) : CMDiff ∞ (r • W.pair (u t) (u t)) :=
    contMDiff_const.mul (W.pair_reg q q)
  have F : CMDiff ∞ (M • (u t * u t)) := contMDiff_const.mul (q.mul q)
  rw [E,e t P]
  unfold doubleBern
  rw [A.op_add s (((S _ A).add (S _ Z)).add F) contMDiff_const,Comparison.op_const,
    A.op_add s ((S _ A).add (S _ Z)) F,A.op_add s (S _ A) (S _ Z),
    A.op_scale s _ (A.pair_reg q q),A.op_scale s _ (Z.pair_reg q q),
    A.op_scale s _ (q.mul q)]
  have G := ((S (t-a) A).add (S (c*(t-a)^2) Z)).add F
  have O : A.pair g (_ + fun _ => -(M*B^2)) x = _ :=
    A.pair_translate (g:=g) G (-(M*B^2)) x
  rw [A.pair_leibniz (G.add contMDiff_const) d d,A.pair_comm _ g,O,
    A.pair_plus d ((S _ A).add (S _ Z)) F,A.pair_plus d (S _ A) (S _ Z),
    A.pair_scale d (A.pair_reg q q),A.pair_scale d (Z.pair_reg q q),
    A.pair_scale d (q.mul q),A.pair_leibniz d q q]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Pi.pow_apply,A.op_product s q q]
  norm_num
  have J := A.pair_nonneg (u t) x
  have P₁ := P.trans_le w
  have U : 0 ≤ M := by rw [m]; positivity
  have D := A.pair_nonneg g x
  have D₀ := D.trans (tr.2.1 x)
  have Y := split_scalar (b:=1) J (Z.pair_nonneg (u t) x) p (sub_pos.mpr l)
    ((sub_le_self t i.le).trans w) (y x) D₀ K C (Or.inl rfl) (one_mul _)
    (fun _ hv hv₁ => cost_mix s co cd n tr K q d x hv hv₁ (g x) (Or.inl rfl))
  rw [ite_eq_left rfl] at Y
  have V := cross_cost (g:=g x) (f:=u t x) J D (A.mixed_square g (u t) x |>.trans
    (le_of_eq (mul_comm _ _)))
  have L₁ : max (Φ x - g x ^ 2) 0 ≤ Φ x :=
    max_le (sub_le_self _ (sq_nonneg _)) D₀
  unfold splitCost splitWeight
  have Y₁ := mul_le_mul_of_nonneg_left L₁ (show 0 ≤ 1000*c*T^2*Z.pair (u t) (u t) x from
    mul_nonneg (by positivity) (Z.pair_nonneg _ _))
  have V₁ := mul_le_mul_of_nonneg_left V U
  have V₂ := mul_le_mul_of_nonneg_left (tr.2.1 x)
    (mul_nonneg U (sq_nonneg (u t x)))
  rw [m] at V₁ V₂ ⊢
  linarith only [V₁,V₂,Y,Y₁]

theorem split_sub {Λ : ℝ} (tr : A.BoundedOverlap Z Λ) (lΛ : 0 ≤ Λ) (co : (A.calculus s Z).Commutes)
    (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ) (MΛ : c*T*Λ ≤ 1)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (i : 0 < a) (l : a < t) (w : t ≤ T)
    (m : M = 1+2*|R| *T+4*κ/c) (B : ℝ) (d : CMDiff ∞ g) (y : ∀ x, g x ^ 2 ≤ 1) (x : X) :
    g x ^ 2 * (
    timeD (A.doubleBern Z u a c M B) t x - A.operator s (A.doubleBern Z u a c M B t) x) -
      A.pair (A.doubleBern Z u a c M B t) (g*g) x ≤
      splitCost A Z T c M (u t) x * A.pair g g x := by
  simpa only [one_mul] using cost_sub s ((tr.testCost lΛ d MΛ).control d) co cd n K p C j e i l w m B d y x
end DiffusionSymbol
end
end LiYau
