import LiYau.LieSmoothRate
import LiYau.LieGroupGradient
import LiYau.GroupGlobalDoubling

/-! # Zero defect and sharp exponential decay on compact connected Lie groups -/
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
variable [PreconnectedSpace X] (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h
namespace Hormander


variable [CompactSpace X]


theorem compact_doubling :
    let : MetricSpace X := h.generates.metric
    ∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c := by
  have b := h.generates.control
  obtain ⟨R,p,c,hc,Dbl⟩ := h.doubling μ
  intro
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  apply global_doubling (d:=1) _ p hc Dbl
  obtain ⟨M,k⟩ := (isCompact_univ (X:=X)).isBounded.subset_ball (1:X)
  filter_upwards [eventually_ge_atTop M] with r hr
  rw [ENNReal.ofReal_one,one_mul]
  exact measure_mono (subset_univ _ |>.trans (k.trans (ball_subset_ball hr)))

theorem compact_estimates :
    let : MetricSpace X := h.generates.metric
    ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ := by
  have b := h.generates.control
  obtain ⟨c,q,w⟩ := h.compact_doubling μ
  intro
  have a : ControlDistance V := b
  exact ⟨_,_,localGroupA_pos q,localGroupDelta_one q,a.estimates_zero q w⟩

omit h [PreconnectedSpace X] in
def smoothRates (V : ι → GroupLieAlgebra I X) (μ : Measure X) (p : ℝ → X → X → ℝ) : Set ℝ :=
  {r | ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
    ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
      C * exp (-(r*t)) * ∫ y, p t x y * horizontalNorm V f y ∂μ}

theorem compact_decay [Nontrivial X] :
    let : MetricSpace X := h.generates.metric
    let D := dirichlet μ V
    let d := (identify μ V).dominant D
    ∃ p, D.Kernel p ∧ ∃ r, IsLeast (form μ V).positiveSpectrum r ∧
      IsGreatest (D.formRates d p) r ∧ IsGreatest (smoothRates V μ p) r := by
  have b := h.generates.control
  obtain ⟨a,δ,j,q,⟨p,K,L⟩,_⟩ := h.compact_estimates μ
  intro _ D d
  have z : ControlDistance V := b
  have B := identify μ V
  have m := B.intrinsic D z.metric
  obtain ⟨_,r,i,k⟩ := K.compact_abstract D d m j.le le_rfl (zero_lt_one.trans_le q)
    one_pos (fun t ht _ => L t ht)
  refine ⟨p,K,r,i,k,?_⟩
  have e : smoothRates V μ p = D.formRates d p := by
    ext u
    rw [B.smooth_rate_iff d K u]
    constructor
    · rintro ⟨C,c,l⟩
      exact ⟨C,c,fun t ht f hf _ => l t ht f hf⟩
    rintro ⟨C,c,l⟩
    exact ⟨C,c,fun t ht f hf => l t ht f hf (HasCompactSupport.of_compactSpace _)⟩
  rwa [e]

end Hormander
end Horizontal
end
end LiYau
