import LiYau.SymbolScalarOverlap
import LiYau.SymbolUpper

/-! # Rigidity of continuous scalar overlap by contact tests -/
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
include s
variable [I.Boundaryless] {Z : DiffusionSymbol I X} {a : X → ℝ}
  (j : (A.calculus s Z).Commutes)
include j

/-- Differentiate the smooth, nonnegative defect at a point of equality.
The scalar itself is only touched from below. -/
theorem scalar_touch {r : ℝ} (p : 0 < r) (c : CMDiff ∞ g)
    (m : IsLocalMax ((fun y => -r*a y) - g) x)
    (b : ∀ᶠ y in 𝓝 x, ∀ f : X → ℝ, a y * A.pair f f y ≤ Z.pair f f y)
    (h : ∃ w : TangentSpace I x →L[ℝ] ℝ, A.map x w = A.map x (mvfderiv I g x) ∧
       Z.map x w = a x • A.map x w) : A.pair g g x = 0 := by
  obtain ⟨w,u,v⟩ := h
  obtain ⟨f,d,e⟩ := realize_covector w
  have E (z) : A.pair f z x = A.pair g z x := by rw [pair,pair,e,u]
  have F (z) : Z.pair f z x = a x * A.pair f z x := by
    rw [pair,pair,e,v,map_smul,smul_eq_mul]
  have Q : A.pair f (Z.pair f f) x = a x * A.pair f (A.pair f f) x :=
    (congrFun (j f d) x).trans (F _)
  let ψ := fun y => ((1/r) • g) y + (-a x - (1/r)*g x)
  have D : CMDiff ∞ ((1/r) • g) := contMDiff_const.mul c
  have C : CMDiff ∞ ψ := D.add contMDiff_const
  have J : ψ x = -a x := by simp [ψ]
  let H := Z.pair f f + ψ * A.pair f f
  have P : CMDiff ∞ H := (Z.pair_reg d d).add (C.mul (A.pair_reg d d))
  have L : IsLocalMin H x := by
    filter_upwards [m,b] with y hy by'
    change -r*a y - g y ≤ -r*a x - g x at hy
    have X : -ψ y ≤ a y := by
      unfold ψ
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
      linarith
    simp only [H,Pi.add_apply,Pi.mul_apply,J,F f]
    linarith only [by' f,mul_le_mul_of_nonneg_right X (A.pair_nonneg f y)]
  obtain ⟨γ,i,t,l⟩ := testing_line (A.grad d) x
  have R : IsLocalMin (H ∘ γ) 0 :=
    (t.continuousAt.eventually (show ∀ᶠ y in 𝓝 (γ 0), H (γ 0) ≤ H y by rw [i]; exact L))
  have S : A.pair f H x = 0 := (l _ (P x)).symm.trans R.deriv_eq_zero
  have Y : A.pair f f x = A.pair g g x := by rw [E,A.pair_comm g f,E]
  unfold H at S
  rw [A.pair_plus d (Z.pair_reg d d) (C.mul (A.pair_reg d d)),
    A.pair_leibniz d C (A.pair_reg d d),J,Q,Y] at S
  have W : A.pair f ψ x = 1/r * A.pair g g x := by
    unfold ψ
    rw [A.pair_translate D,A.pair_scale d c,E]
  rw [W] at S
  have O : 1/r * (A.pair g g x)^2 = 0 := by linarith only [S]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp O).resolve_left (by positivity))
end DiffusionSymbol
end
end LiYau
