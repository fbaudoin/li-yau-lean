import LiYau.VectorEigenBound
import LiYau.VectorGlobalL1

/-! # Uniform smoothing at any fixed positive time -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
include B K

theorem WeakRegular.heat_lip (q : WeakRegular μ V) (w : SubunitDistance V) (j : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : H₂, ∀ x y,
      |(∫ z, p s x z * v z ∂μ) - ∫ z, p s y z * v z ∂μ| ≤ C * ‖v‖ * dist x y := by
  let L : X × X → (H₂) →L[ℝ] ℝ := fun z => (dist z.1 z.2)⁻¹ •
    (innerSL ℝ (K.row s z.1) - innerSL ℝ (K.row s z.2))
  have e (v : H₂) (x y : X) :
      ‖L (x,y) v‖ = |(∫ z, p s x z * v z ∂μ) - ∫ z, p s y z * v z ∂μ| / dist x y := by
    rw [K.pair_eq j _ (EventuallyEq.refl _ _),K.pair_eq j _ (EventuallyEq.refl _ _),
      real_inner_comm _ v,real_inner_comm _ v]
    change ‖(dist x y)⁻¹ * (inner ℝ (K.row s x) v - inner ℝ (K.row s y) v)‖ = _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (dist x y)⁻¹),div_eq_inv_mul]
  have b (v : H₂) : ∃ C, ∀ z, ‖L z v‖ ≤ C := by
    obtain ⟨C,a⟩ := compact_lipschitz B w (q.pair B K j (Lp.memLp v))
      (HasCompactSupport.of_compactSpace _)
    refine ⟨max C 0,?_⟩
    rintro ⟨x,y⟩
    rw [e]
    by_cases h : x = y
    · simp [h]
    exact ((div_le_iff₀ (dist_pos.mpr h)).mpr (a x y)).trans (le_max_left _ _)
  obtain ⟨C,h⟩ := banach_steinhaus b
  refine ⟨max C 1,by positivity,fun v x y => ?_⟩
  by_cases a : x = y
  · simp [a]
  rw [← div_le_iff₀ (dist_pos.mpr a),← e]
  exact ((L (x,y)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((h _).trans (le_max_left _ _)) (norm_nonneg _))


omit [LocallyCompactSpace X] [SecondCountableTopology X] [CompactSpace X] B K [MeasurableSpace X] [BorelSpace X] [μ.Regular] [μ.IsOpenPosMeasure] in
theorem slope_bound (w : SubunitDistance V) (c : CMDiff ∞ f) {C : ℝ} (p : 0 ≤ C)
    (a : ∀ x y, |f x - f y| ≤ C * dist x y) (x : X) :
    horizontalNorm V f x ≤ C := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b h
  have t := p.trans_lt h
  let g := fun y => b⁻¹ * f y
  have l : LipschitzWith 1 g := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    unfold g
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < b⁻¹),inv_mul_le_iff₀ t]
    exact (a y z).trans (mul_le_mul_of_nonneg_right h.le dist_nonneg)
  have m : IsLocalMax (g-g) x := by rw [sub_self]; exact Eventually.of_forall fun _ => le_rfl
  have u := unit_of_direction (w.contact l x g (contMDiff_const.mul c) m)
  have v : horizontalNorm V g x ≤ 1 := by
    simpa [horizontalNorm] using Real.sqrt_le_sqrt u
  rw [scaled_norm c (by positivity : 0 ≤ b⁻¹) x,inv_mul_le_iff₀ t,mul_one] at v
  exact v

end
end LiYau.VectorForm
