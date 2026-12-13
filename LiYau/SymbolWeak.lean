import LiYau.SymbolFormEquation

/-! # Classical solutions with unrestricted growth are weak solutions -/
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
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] {u : ℝ → X → ℝ} {K O : Set X} {J L : Set ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open Curvature

theorem weak_of_smooth (o : IsOpen L) (c : Smooth I L u)
    (p : ∀ t ∈ L, timeD u t = A.operator s (u t)) : (A.form μ).Weak L univ u := by
  classical
  constructor
  · have h : ContinuousOn u.uncurry (L ×ˢ univ) :=
      fun z hz => (c _ hz.1 _).continuousAt.continuousWithinAt
    convert h.measurable_piecewise (continuousOn_const (c:=(0:ℝ)))
      (o.prod isOpen_univ).measurableSet using 1
    ext q
    by_cases i : q ∈ L ×ˢ (univ : Set X) <;> simp [Set.piecewise,i,Function.uncurry]
  intro J k _ i O _ b _
  obtain ⟨w,K,h,r,z,m⟩ := extend_smooth (T:=J ×ˢ closure O) (I:=I) (u:=u)
    (fun q hq => joint o c (i hq.1) q.2) (k.prod b)
  obtain ⟨a,l,n⟩ := form_path s A h r z
  have d (t) (ht : t ∈ J) : ∀ᵐ y ∂μ, y ∈ O → (A.form μ).j (a t) y = u t y := by
    filter_upwards [n t] with y hy j
    exact hy.trans (m (t,y) ⟨ht,subset_closure j⟩).self_of_nhds
  have e : (A.form μ).Equation J O a := by
    apply form_equation s h r z l n k
    intro t ht y hy
    have H := m (t,y) ⟨ht,subset_closure hy⟩
    have v : (fun r => w r y) =ᶠ[𝓝 t] fun r => u r y :=
      ((continuous_id.prodMk continuous_const).tendsto t).eventually H
    have U : w t =ᶠ[𝓝 y] u t :=
      ((continuous_const.prodMk continuous_id).tendsto y).eventually H
    have B : CMDiff ∞ (w t) := fun x => (h (t,x)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
    rw [dt,v.deriv_eq,A.op_congr s B (c.slice (i ht)) U]
    exact congrFun (p t (i ht)) y
  refine ⟨J.indicator a,⟨?_,?_⟩,e.indicator_window Subset.rfl Subset.rfl⟩
  · apply (memLp_indicator_iff_restrict (μ:=(volume : Measure ℝ)) k.measurableSet.nullMeasurableSet).mpr
    have : IsFiniteMeasure (volume.restrict J) := ⟨by rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
    obtain ⟨C,m⟩ := k.exists_bound_of_continuousOn l.continuous.continuousOn
    let : SecondCountableTopologyEither ℝ (A.Space μ) := ⟨Or.inl inferInstance⟩
    exact MemLp.of_bound l.continuous.aestronglyMeasurable C
      ((ae_restrict_mem k.measurableSet).mono m)
  exact Eventually.of_forall fun t ht => by rw [indicator_of_mem ht]; exact d t ht


theorem positive_of_smooth {T : ℝ} (c : Smooth I (Ioo 0 T) u)
    (p : ∀ t ∈ Ioo 0 T, timeD u t = A.operator s (u t))
    (v : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x) : (A.form μ).PositiveWeak T u :=
  ⟨weak_of_smooth s isOpen_Ioo c p,Eventually.of_forall fun _ i => v _ i.1 _⟩
end DiffusionSymbol
end
end LiYau
