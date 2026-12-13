import LiYau.LieCompact
import LiYau.FormHeatEigen
import LiYau.LieUnimodular

/-! # Smoothing eigenfunctions by averaging left translations -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

variable [CompactSpace X] {p : ℝ → X → X → ℝ} {r : ℝ}
namespace Eigen


def average (μ : Measure X) (g f : X → ℝ) (x : X) := ∫ z, g z * f (z⁻¹*x) ∂μ

omit [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X] in
theorem commute (k : LeftKernel p) (e : ∀ t > 0, Continuous (fun z : X × X => p t z.1 z.2))
    (l : ∀ t > 0, ∀ x, (∫ y, p t x y * f y ∂μ) = exp (-r*t) * f x)
    (a : Continuous g) (b : Continuous f) (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ y, p t x y * average μ g f y ∂μ) = exp (-r*t) * average μ g f x := by
  have i : Continuous (p t x) := (e t ht).comp (continuous_const.prodMk continuous_id)
  have c : Continuous (fun z : X × X => p t x z.1 * (g z.2 * f (z.2⁻¹*z.1))) := by fun_prop
  have j := c.integrable_of_hasCompactSupport (μ:=μ.prod μ) (HasCompactSupport.of_compactSpace _)
  unfold average
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap j]
  apply integral_congr_ae
  filter_upwards with z
  have u (y : X) : p t x y * (g z * f (z⁻¹*y)) =
      g z * (p t (z⁻¹*x) (z⁻¹*y) * f (z⁻¹*y)) := by rw [k _ ht];ring
  simp_rw [u,integral_const_mul]
  rw [integral_mul_left_eq_self (μ:=μ) (fun y => p t (z⁻¹*x) y * f y) z⁻¹,l _ ht]
  ring

omit [SecondCountableTopology X] [FiniteDimensional ℝ E] in
theorem smooth_average (i : CMDiff ∞ g) (c : Continuous f) :
    CMDiff ∞ (average μ g f) := by
  have e : average μ g f = fun x => ∫ y, f y⁻¹ * g (x*y) ∂μ := by
    funext x
    unfold average
    rw [← integral_mul_left_eq_self (μ:=μ) (fun z => g z * f (z⁻¹*x)) x]
    simp [mul_comm,mul_assoc]
  rw [e]
  exact smooth_translate i (HasCompactSupport.of_compactSpace _) (c.comp continuous_inv)

omit [SecondCountableTopology X] in
theorem nonzero (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ X]
    (c : Continuous f) (l : f ≠ 0) :
    ∃ g : X → ℝ, CMDiff ∞ g ∧ average μ g f 1 ≠ 0 := by
  by_contra! h
  have j : Continuous (fun z : X => f (z⁻¹*1)) := by fun_prop
  have a : (fun z : X => f (z⁻¹*1)) =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero I j.locallyIntegrable
    intro g i _
    exact h g i
  have k := Measure.eq_of_ae_eq a j continuous_zero
  apply l
  ext x
  simpa using congrFun k x⁻¹

end Eigen
end Horizontal
end
end LiYau
