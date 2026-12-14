import LiYau.SymbolCompactTest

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

theorem weighted_scalar_cd {a z l m v w r g b d ρ κ R T c : ℝ}
    (i : 0 ≤ a) (j : 0 ≤ z) (p : 0 < c) (h : 0 < r) (t : r ≤ T)
    (u : 0 ≤ g) (e : g ≤ 1) (f : b ≤ 1) (q : d ≤ g)
    (K : 0 ≤ κ) (C : c*(2+T) ≤ 2*ρ)
    (cd : ∀ n : ℝ, 0 < n → (R-κ/n)*a+ρ*z ≤ (l-v)/2+n*((m-w)/2)) :
    a*g + r*(v*g-l*g+a*b) + 2*c*r*(z*(g*g)) + c*r^2*(w*(g*g)-m*(g*g)+z*d) ≤
      (1+T+2*|R| *T+2*κ/c)*a := by
  have P := h.trans_le t
  have B : 2*c*r*(z*(g*g)) + c*r^2*(z*d) ≤ 2*r*g*ρ*z := by
    have D : 2*c*(g*g)+c*r*d ≤ 2*ρ*g := by
      calc
        _ ≤ 2*c*g + c*T*g := add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right u e) (by positivity))
          ((mul_le_mul_of_nonneg_left q (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t p.le) u))
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right C u]
    linarith only [mul_le_mul_of_nonneg_left D (mul_nonneg h.le j)]
  have H : 2*r*g*(R*a+ρ*z) - 2*κ/c*a ≤ r*g*(l-v)+c*r^2*(g*g)*(m-w) := by
    rcases u.eq_or_lt with E|G
    · rw [← E]
      simp only [mul_zero,zero_mul,zero_sub,add_zero]
      exact neg_nonpos.mpr (by positivity)
    have S := mul_le_mul_of_nonneg_left (cd (c*r*g) (by positivity)) (show 0 ≤ 2*r*g by positivity)
    have E : 2*r*g*(κ/(c*r*g)*a) = 2*κ/c*a := by field_simp
    linarith only [S,E]
  have F : -(r*g)*R ≤ T*|R| := by
    rw [neg_mul,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs R) (by positivity : 0 ≤ r*g)).trans
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right h.le e).trans t) (abs_nonneg _))
  have J : r*b ≤ T := (mul_le_of_le_one_right h.le f).trans t
  linarith only [H,B,mul_le_mul_of_nonneg_right F i,mul_le_mul_of_nonneg_right J i,
    mul_le_of_le_one_right i e]

variable {Z : DiffusionSymbol I X} {ρ κ R N T c r : ℝ} [IsLocallyFiniteMeasure μ]

def flux (A : DiffusionSymbol I X) (s : SmoothDensity I μ ν) (f v g : X → ℝ) (x : X) :=
  v x*g x - A.operator s f x*g x + f x*A.operator s g x

include s in
theorem flux_test {v : X → ℝ} (h : CMDiff ∞ f) (j : Continuous v)
    (d : CMDiff ∞ g) (k : HasCompactSupport g) :
    Integrable (flux A s f v g) μ ∧
    (∫ x, flux A s f v g x ∂μ) = ∫ x, v x * g x ∂μ := by
  have P := (j.mul d.continuous).integrable_of_hasCompactSupport (μ:=μ) k.mul_left
  have Q := ((A.op_smooth s h).continuous.mul d.continuous).integrable_of_hasCompactSupport
    (μ:=μ) k.mul_left
  have U := (h.continuous.mul (A.op_smooth s d).continuous).integrable_of_hasCompactSupport
    (μ:=μ) (A.op_compact s d k).mul_left
  refine ⟨(P.sub Q).add U,?_⟩
  unfold flux
  erw [integral_add (P.sub Q) U,integral_sub P Q,compact_symmetry s h d k,sub_add_cancel]
  rfl

def CDTest (A : DiffusionSymbol I X) (s : SmoothDensity I μ ν) (g : X → ℝ) :=
  CMDiff ∞ g ∧ HasCompactSupport g ∧ ∀ x, 0 ≤ g x ∧ g x ≤ 1 ∧
    A.operator s g x ≤ 1 ∧ A.operator s (g*g) x ≤ g x

include s in
theorem weighted_cd (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (h : 0 < r) (t : r ≤ T)
    (C : c*(2+T) ≤ 2*ρ) (j : CMDiff ∞ f) (b : A.CDTest s g)
    (i : Integrable (A.pair f f) μ) :
    let G := fun B : DiffusionSymbol I X => B.pair f f
    let V := fun (B : DiffusionSymbol I X) x => 2 * B.pair f (A.operator s f) x
    (∫ x, G A x * g x ∂μ) + r*(∫ x, V A x * g x ∂μ) +
    2*c*r*(∫ x, G Z x * (g*g) x ∂μ) + c*r^2*(∫ x, V Z x * (g*g) x ∂μ) ≤
      (1+T+2*|R| *T+2*κ/c)*(∫ x, G A x ∂μ) := by
  intro G V
  obtain ⟨d,k,w⟩ := b
  have a := ((A.pair_reg j j).continuous.mul d.continuous).integrable_of_hasCompactSupport
    (μ:=μ) k.mul_left
  have z := ((Z.pair_reg j j).continuous.mul (d.mul d).continuous).integrable_of_hasCompactSupport
    (μ:=μ) k.mul_right.mul_left
  have D (B : DiffusionSymbol I X) : Continuous (V B) :=
    continuous_const.mul (B.pair_reg j (A.op_smooth s j)).continuous
  obtain ⟨l,L⟩ := flux_test (A:=A) s (A.pair_reg j j) (D A) d k
  obtain ⟨m,M⟩ := flux_test (A:=A) s (Z.pair_reg j j) (D Z) (d.mul d) k.mul_right
  erw [← L,← M,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add a (l.const_mul _),
    ← integral_add (a.add (l.const_mul _)) (z.const_mul _),
    ← integral_add ((a.add (l.const_mul _)).add (z.const_mul _)) (m.const_mul _)]
  apply integral_mono (((a.add (l.const_mul _)).add (z.const_mul _)).add (m.const_mul _))
    (i.const_mul _)
  intro x
  obtain ⟨u,e,F,Q⟩ := w x
  apply weighted_scalar_cd (A.pair_nonneg f x) (Z.pair_nonneg f x) p h t u e F Q K C
  intro v hv
  have B := cd f j x v hv
  simp only [Curvature.Calculus.iter,calculus,neg_neg] at B
  unfold V
  linarith only [B,div_nonneg (sq_nonneg (A.operator s f x)) n.le]
end DiffusionSymbol
end
end LiYau
