import LiYau.SymbolShellGrowth

/-! # Radial estimates for a proper family of smooth functions -/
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
variable {ι : Type*} (u : ι → X → ℝ)
def radiusSq (F : Finset ι) (x : X) := (∑ i ∈ F, (u i x)^2) + 1

variable {u} (c : ∀ i, CMDiff ∞ (u i))
include c
omit [IsManifold I ∞ X] in
theorem radius_smooth (F : Finset ι) : CMDiff ∞ (radiusSq u F) :=
  (contMDiff_finsetSum (f:=fun i x => (u i x)^2) fun i _ => (c i).pow 2).add contMDiff_const

omit c [MetricSpace X] [IsManifold I ∞ X] in
theorem radius_pos (F : Finset ι) (x : X) : 0 < radiusSq u F x :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) one_pos

theorem radius_pair (F : Finset ι) (d : CMDiff ∞ f) (x : X) :
    A.pair f (radiusSq u F) x = 2 * ∑ i ∈ F, u i x * A.pair f (u i) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    unfold radiusSq
    simp only [Finset.sum_empty,zero_add,mul_zero]
    change VectorForm.horizontal (A.grad d) (fun _ => 1) x = 0
    simp [VectorForm.horizontal,mvfderiv_const]
  | @insert i F h ih =>
    have e : radiusSq u (insert i F) = u i * u i + radiusSq u F := by
      ext y
      simp [radiusSq,Finset.sum_insert h,sq,add_assoc]
    rw [e,A.pair_plus d ((c i).mul (c i)) (radius_smooth c F),A.pair_leibniz d (c i) (c i),
      ih,Finset.sum_insert h]
    ring

theorem radius_energy (F : Finset ι) (x : X) :
    A.pair (radiusSq u F) (radiusSq u F) x ≤
      4 * (∑ i ∈ F, (u i x)^2) * ∑ i ∈ F, A.pair (u i) (u i) x := by
  let f := radiusSq u F
  have P := A.pair_nonneg f x
  rcases P.eq_or_lt with h|h
  · change A.pair f f x ≤ _
    rw [← h]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => A.pair_nonneg _ _)
  have S := Finset.sum_mul_sq_le_sq_mul_sq F (fun i => u i x) (fun i => A.pair f (u i) x)
  have T : (∑ i ∈ F, (A.pair f (u i) x)^2) ≤ A.pair f f x * ∑ i ∈ F, A.pair (u i) (u i) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => A.mixed_square _ _ _
  have W := S.trans (mul_le_mul_of_nonneg_left T (by positivity))
  have L : A.pair f f x = 2 * ∑ i ∈ F, u i x * A.pair f (u i) x :=
    A.radius_pair c F (radius_smooth c F) x
  change A.pair f f x ≤ _
  apply le_of_mul_le_mul_left _ h
  linarith only [W,congrArg (fun r : ℝ => r^2) L]

variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless]

theorem radius_operator (F : Finset ι) (x : X) :
    A.operator s (radiusSq u F) x =
      2 * (∑ i ∈ F, u i x * A.operator s (u i) x) + 2 * ∑ i ∈ F, A.pair (u i) (u i) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    unfold radiusSq
    simp only [Finset.sum_empty,zero_add,mul_zero,Comparison.op_const,Pi.zero_apply]
  | @insert i F h ih =>
    have e : radiusSq u (insert i F) = u i * u i + radiusSq u F := by
      ext y
      simp [radiusSq,Finset.sum_insert h,sq,add_assoc]
    rw [e,A.op_add s ((c i).mul (c i)) (radius_smooth c F),Pi.add_apply,A.op_product s (c i) (c i),
      ih,Finset.sum_insert h,Finset.sum_insert h]
    ring
end DiffusionSymbol
end
end LiYau
