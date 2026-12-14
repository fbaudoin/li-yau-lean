import LiYau.SymbolMetric
import LiYau.SymbolCutoff

/-! # Approximating intrinsic cutoffs within a fixed compact set -/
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

theorem cutoff_seq_radius (x : X) {b : ℝ} (hb : 0 < b) (r : 0 < R) :
    let H := A.dirichlet s
    let e := (A.isClosure s).dominant
    ∃ (a : A.Space μ) (U : Set X) (v : ℕ → A.Test μ),
      IsCompact (closure U) ∧ (∀ n, tsupport (v n).val ⊆ U) ∧
      ⇑((A.form μ).j a) =ᵐ[μ] LiYau.cutoff x b R⁻¹ ∧
      (∀ᵐ z ∂μ, H.formGamma e a z ≤ R^2) ∧
      Tendsto (fun n => (v n : A.Space μ)) atTop (𝓝 a) := by
  have := s.full
  let h := A.dirichlet s
  have p := A.isClosure s
  have m := p.intrinsic s d
  let := h.intrinsic_proper p.dominant m
  let f := LiYau.cutoff x b R⁻¹
  have l : LipschitzWith (Real.toNNReal R) f := by
    simpa [f] using (cutoff_lip (o:=x) (r:=b) (inv_pos.mpr r))
  have k : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_cutoff hb (inv_pos.mpr r))
  obtain ⟨u,i⟩ := h.intrinsic_rademacher p.dominant m isOpen_univ l.lipschitzOnWith
  rw [Measure.restrict_univ,Real.coe_toNNReal _ r.le] at i
  obtain ⟨a,e⟩ := h.compact_support_lift u l.continuous k (subset_univ _)
  obtain ⟨U,o,j,_,b⟩ := exists_open_between_and_isCompact_closure k.isCompact
    isOpen_univ (subset_univ _)
  have z : (A.form μ).Test U a := ⟨_,k.isCompact,j,e.mono fun y hy w =>
    hy.trans (image_eq_zero_of_notMem_tsupport w)⟩
  obtain ⟨v,q,t⟩ := localized s o z
  refine ⟨a,U,v,b,q,e,?_,t⟩
  filter_upwards [h.localGamma_global p.dominant e,i] with z hz hy
  exact hz.symm.trans_le hy

theorem cutoff_seq (x : X) (r : 0 < R) :
    let H := A.dirichlet s
    let e := (A.isClosure s).dominant
    ∃ (a : A.Space μ) (U : Set X) (v : ℕ → A.Test μ),
      IsCompact (closure U) ∧ (∀ n, tsupport (v n).val ⊆ U) ∧
      ⇑((A.form μ).j a) =ᵐ[μ] LiYau.cutoff x 1 R⁻¹ ∧
      (∀ᵐ z ∂μ, H.formGamma e a z ≤ R^2) ∧
      Tendsto (fun n => (v n : A.Space μ)) atTop (𝓝 a) :=
  cutoff_seq_radius s d x one_pos r
end DiffusionSymbol
end
end LiYau
