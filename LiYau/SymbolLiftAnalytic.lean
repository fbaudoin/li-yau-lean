import LiYau.SymbolLiftTests
import LiYau.SymbolWindowTests

/-! # Heat properties from first-order cutoffs -/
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
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
variable (tr : A.LiftTests Z)
include j cd n k tr

omit d [CompleteSpace X] in
theorem LiftTests.windows {T : ℝ} (P : 0 < T) : A.WindowTests Z μ p ρ T := by
  have := s.locallyFinite
  intro f h l c m e L a i r M b D jD ε pε
  let u := evolve μ p f
  have S := evolve_smooth (μ:=μ) q h.continuous l
  obtain ⟨F,H₀⟩ := finite_horizontal s K q h l (a/2) T (half_pos i) ((half_lt_self i).trans r)
  have H (t : ℝ) (ht : t ∈ Icc a T) := H₀ t ⟨(half_lt_self i).le.trans ht.1,ht.2⟩
  let G := (verticalFactor T ρ₁ κ c * F + 0)/(c*(a/2))
  have J (t : ℝ) (ht : t ∈ Icc a T) :
      Integrable (Z.pair (u t) (u t)) μ ∧ (∫ x, Z.pair (u t) (u t) x ∂μ) ≤ G := by
    have B := S.slice (i.trans_le ht.1)
    apply compact_energy (Z.pair_reg B B).continuous (Z.pair_nonneg _)
    intro U kU
    exact tested_vertical s j cd n k m e S (fun _ => evolve_equation s K q h l)
      i ht kU le_rfl (tr.unit_test kU L) (by
        intro z hz
        simpa using H₀ z hz)
  obtain ⟨B₀,b₀⟩ := evolve_size s K h l
  let cost := fun t => splitCost A Z T c M (u t)
  have bound (t : ℝ) (ht : t ∈ Icc a T) :
      Integrable (cost t) μ ∧ (∫ x, cost t x ∂μ) ≤ 1000*T*F+1000*c*T^2*G+4*M*B₀ := by
    have V := b₀ t (i.trans_le ht.1)
    have X₁ := (H t ht).1.const_mul (1000*T)
    have X₂ := (J t ht).1.const_mul (1000*c*T^2)
    have X₃ := V.2.1.const_mul (4*M)
    refine ⟨(X₁.add X₂).add X₃,?_⟩
    unfold cost splitCost splitWeight
    erw [integral_add (X₁.add X₂) X₃,integral_add X₁ X₂,integral_const_mul,
      integral_const_mul,integral_const_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (H t ht).2 (by positivity))
      (mul_le_mul_of_nonneg_left (J t ht).2 (by positivity)))
      (mul_le_mul_of_nonneg_left V.2.2 (by positivity))
  exact tr.small_test jD pε L bound

include y

theorem lift_analytic :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  window_analytic s d q K j cd n y k (LiftTests.windows s q K j cd n k tr one_pos) one_pos

theorem lift_height : A.HasHeight s :=
  (analytic_iff_height s d q K j cd n y k).mp (lift_analytic s d q K j cd n y k tr)
end DiffusionSymbol
end
end LiYau
