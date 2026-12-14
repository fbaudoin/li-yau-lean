import LiYau.SymbolLinearWindow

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
def doubleBern (A Z : DiffusionSymbol I X) (u : ℝ → X → ℝ) (a c M B t : ℝ) :=
  (t-a) • A.pair (u t) (u t) + (c*(t-a)^2) • Z.pair (u t) (u t) +
    M • (u t * u t) + (fun _ => -(M*B^2))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem double_smooth (j : Smooth I (Ioi 0) u) :
    Smooth I (Ioi 0) (A.doubleBern Z u a c M B) := by
  intro t i x
  exact ((((contMDiffAt_fst.sub contMDiffAt_const).mul (A.pair_smooth isOpen_Ioi j t i x)).add
    ((contMDiffAt_const.mul ((contMDiffAt_fst.sub contMDiffAt_const).pow 2)).mul
      (Z.pair_smooth isOpen_Ioi j t i x))).add
        (contMDiffAt_const.mul ((j t i x).mul (j t i x)))).add contMDiffAt_const

include s in
theorem double_sub (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (C : c*(2+T) ≤ 2*ρ)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (i : 0 < a) (l : a ≤ t) (w : t ≤ T)
    (m : M = 1+T+2*|R| *T+2*κ/c) (B : ℝ) (x : X) :
    timeD (A.doubleBern Z u a c M B) t x ≤ A.operator s (A.doubleBern Z u a c M B t) x := by
  have P := i.trans_le l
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
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Pi.pow_apply,A.op_product s q q]
  norm_num
  have J := A.pair_nonneg (u t) x
  have U : 1 ≤ M := by
    have := P.trans_le w
    rw [m]
    exact le_trans (le_trans (le_add_of_nonneg_right this.le)
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  have V := mul_le_mul_of_nonneg_right U J
  rcases l.eq_or_lt with h|h
  · subst t
    linarith only [V,J]
  have Y := weighted_scalar_cd J (Z.pair_nonneg (u t) x) p (sub_pos.mpr h)
    ((sub_le_self t i.le).trans w) zero_le_one le_rfl zero_le_one zero_le_one K C
    (l:=A.operator s (A.pair (u t) (u t)) x) (m:=A.operator s (Z.pair (u t) (u t)) x)
    (v:=2*A.pair (u t) (A.operator s (u t)) x) (w:=2*Z.pair (u t) (A.operator s (u t)) x)
    (R:=R) (by
      intro r hr
      have W := cd _ q x r hr
      simp only [Curvature.Calculus.iter,calculus,neg_neg] at W
      linarith only [W,div_nonneg (sq_nonneg (A.operator s (u t) x)) n.le])
  rw [← m] at Y
  linarith only [V,Y,J]
end DiffusionSymbol
end
end LiYau
