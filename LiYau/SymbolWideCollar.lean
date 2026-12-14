import LiYau.SymbolCollarCut

/-! # Cutoffs across separated sets -/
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
variable {A} [BorelSpace X] [μ.Regular] [CompleteSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open FormData FormData.IsDirichlet
open Comparison
variable [I.Boundaryless] (d : A.SubunitDistance) {R B M : ℝ}
include d
open LiYau.Interval
variable [IsLocallyFiniteMeasure μ]



omit [CompleteSpace X] in
theorem wide_collars :
    ∃ L : ℝ, 0 < L ∧ ∀ {Λ : ℝ}, 0 < Λ → ∀ {K S : Set X}, IsCompact K → IsOpen S → IsCompact (closure S) →
      (∀ x ∉ S, ∀ y ∈ K, L/Λ ≤ dist x y) → A.CollarTests μ K (S \ K) Λ := by
  obtain ⟨R₀,r₀,H⟩ := collar_tests s d
  refine ⟨3/R₀,by positivity,?_⟩
  intro Λ hΛ
  let R := R₀*Λ
  have r : 0 < R := mul_pos r₀ hΛ
  intro K S k o u e
  have P := H hΛ k (o.sdiff k.isClosed)
    (u.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset))
    disjoint_sdiff_right
  intro a t ε
  rcases K.eq_empty_or_nonempty with h|h
  · exact P 0 (LipschitzWith.of_dist_le_mul fun x y => by simp; positivity)
      (by simp [h]) (fun _ _ _ => EventuallyEq.rfl)
  let χ := fun x => max (2 - R*infDist x K) 0
  have J : LipschitzWith (Real.toNNReal R) χ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.coe_toNNReal _ r.le]
    have L := (lipschitz_infDist_pt K).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm] at L
    unfold χ
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show (2-R*infDist x K)-(2-R*infDist y K) =
      R*(infDist y K-infDist x K) by ring,abs_mul,abs_of_pos r]
    exact mul_le_mul_of_nonneg_left L r.le
  apply P (fun x => min 1 (χ x)) (by simpa using (LipschitzWith.const 1).min J)
  · intro x hx
    have Q : 1 < χ x := by simp [χ,infDist_zero_of_mem hx]
    filter_upwards [J.continuous.continuousAt.eventually (lt_mem_nhds Q)] with y hy
    exact min_eq_left hy.le
  intro x hx hy
  have G : 3/R ≤ infDist x K := by
    unfold R
    rw [← div_div]
    exact (le_infDist h).mpr (e x (fun H => hx ⟨H,hy⟩))
  have L : 2 < R*infDist x K := by linarith [(div_le_iff₀ r).mp G]
  have C : Continuous (fun x => R*infDist x K) := continuous_const.mul (lipschitz_infDist_pt K).continuous
  filter_upwards [C.continuousAt.eventually (lt_mem_nhds L)] with y h
  change 2 < R*infDist y K at h
  simp [χ,max_eq_right (sub_nonpos.mpr h.le)]
end DiffusionSymbol
end
end LiYau
