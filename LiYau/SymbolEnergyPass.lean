import LiYau.SymbolEnergyLower

/-! # Pointwise and global energy estimates for bounded limits -/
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

variable [IsLocallyFiniteMeasure μ] {M B : ℝ} {v : ℕ → X → ℝ}
    (c : CMDiff ∞ f) (d : ∀ n, CMDiff ∞ (v n))
    (p : ∀ n x, |v n x| ≤ M) (l : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x)))
include s c d p l

theorem point_energy_limit (h : ∀ n x, A.pair (v n) (v n) x ≤ B) (x : X) :
    A.pair f f x ≤ B := by
  have := s.full
  by_contra! i
  have C := A.pair_continuous c c
  obtain ⟨φ,j,k,y,u,z⟩ := bump I isCompact_singleton (isOpen_lt continuous_const C)
    (singleton_subset_iff.mpr i)
  have I := j.continuous.integrable_of_hasCompactSupport (μ:=μ) k
  have H₀ (n) : (∫ x, A.pair (v n) (v n) x * φ x ∂μ) ≤ ∫ x, B*φ x ∂μ := by
    have I₁ : Integrable (fun x => A.pair (v n) (v n) x * φ x) μ :=
      ((A.pair_continuous (d n) (d n)).mul j.continuous).integrable_of_hasCompactSupport k.mul_left
    have I₂ : Integrable (fun x => B*φ x) μ := I.const_mul B
    apply integral_mono I₁ I₂
    intro x
    exact mul_le_mul_of_nonneg_right (h n x) (u x).1
  have H := weighted_energy_limit (A:=A) s c d p l j k (fun y => (u y).1) H₀
  have D : Continuous (fun y => A.pair f f y*φ y - B*φ y) :=
    (C.mul j.continuous).sub (continuous_const.mul j.continuous)
  have P (a) : 0 ≤ A.pair f f a*φ a - B*φ a := by
    by_cases q : a ∈ tsupport φ
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (le_of_lt (y q)) (u a).1)
    simp [image_eq_zero_of_notMem_tsupport q]
  have Q : 0 < A.pair f f x*φ x - B*φ x := by
    rw [show φ x = 1 from (z _ (mem_singleton x)).self_of_nhds,mul_one,mul_one]
    exact sub_pos.mpr i
  have L := D.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=μ)
    (k.mul_left.sub k.mul_left) P (x:=x) Q.ne'
  rw [integral_sub (show Integrable (fun y => A.pair f f y * φ y) μ from
    ((C.mul j.continuous).integrable_of_hasCompactSupport k.mul_left))
    (show Integrable (fun y => B*φ y) μ from I.const_mul B)] at L
  exact (not_lt.mpr H) (sub_pos.mp L)

theorem total_energy_limit (h : ∀ n, Integrable (A.pair (v n) (v n)) μ ∧
    (∫ x, A.pair (v n) (v n) x ∂μ) ≤ B) :
    Integrable (A.pair f f) μ ∧ (∫ x, A.pair f f x ∂μ) ≤ B := by
  have C := A.pair_continuous c c
  apply compact_energy C (A.pair_nonneg _)
  intro D k
  obtain ⟨φ,j,w,_,u,z⟩ := bump I k isOpen_univ (subset_univ _)
  have L₀ (n) : (∫ x, A.pair (v n) (v n) x * φ x ∂μ) ≤ B := by
    have I₁ : Integrable (fun x => A.pair (v n) (v n) x * φ x) μ :=
      ((A.pair_continuous (d n) (d n)).mul j.continuous).integrable_of_hasCompactSupport w.mul_left
    apply le_trans _ (h n).2
    apply integral_mono I₁ (h n).1
    intro x
    exact mul_le_of_le_one_right (A.pair_nonneg (v n) x) (u x).2
  have L := weighted_energy_limit (A:=A) s c d p l j w (fun x => (u x).1) L₀
  rw [← integral_indicator k.measurableSet]
  apply le_trans _ L
  apply integral_mono ((C.continuousOn.integrableOn_compact k).integrable_indicator k.measurableSet)
    ((C.mul j.continuous).integrable_of_hasCompactSupport w.mul_left)
  intro x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,Pi.mul_apply,show φ x = 1 from (z x hx).self_of_nhds,mul_one]
  rw [indicator_of_notMem hx]
  exact mul_nonneg (A.pair_nonneg _ _) (u x).1
end DiffusionSymbol
end
end LiYau
