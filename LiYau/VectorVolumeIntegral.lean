import LiYau.VectorBracketKernel

/-! # Integrating over a compact subset of a volume chart -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ,E) E}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {e : OpenPartialHomeomorph X E} {U W : Set E} {f : X → ℝ} {x : X}
local notation "J" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false

variable [IsLocallyFiniteMeasure μ] (h : DensityChart I μ ν e (fun _ => 1))
include h
open scoped Classical

theorem DensityChart.integral_back (k : IsCompact U) (l : U ⊆ e.target)
    (c : Continuous f) :
    (∫ x in e.symm '' U, f x ∂μ) = ∫ y in U, f (e.symm y) ∂ν := by
  let G := e.target.piecewise e.symm (fun _ => e.symm 0)
  have g : Measurable G := e.symm.continuousOn.measurable_piecewise
    continuousOn_const e.open_target.measurableSet
  have t := (k.image_of_continuousOn (e.symm.continuousOn.mono l)).measurableSet
  have a : Measure.map G (ν.restrict U) = μ.restrict (e.symm '' U) := by
    ext B b
    rw [Measure.map_apply g b,Measure.restrict_apply b,Measure.restrict_apply (g b)]
    symm
    apply h.measure (b.inter t) ((g b).inter k.measurableSet)
      (fun _ i => by obtain ⟨y,j,rfl⟩ := i.2; exact e.map_target (l j)) (fun _ i => l i.2)
    · rintro _ ⟨m,y,j,rfl⟩
      rw [e.right_inv (l j)]
      exact ⟨by simpa [G,l j] using m,j⟩
    intro z j
    have d : G z ∈ B := j.1
    exact ⟨by simpa [G,l j.2] using d,mem_image_of_mem _ j.2⟩
  rw [← a,integral_map g.aemeasurable c.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem k.measurableSet] with z j
  simp [G,l j]


omit [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace E] [ν.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ] in
theorem DensityChart.smooth_extension (a : ChartFields V Y e)
    (k : IsCompact U) (l : U ⊆ e.target) (c : CMDiff ∞ f) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ U, g z = f (e.symm z) ∧
      horizontalNorm Y g z = horizontalNorm V f (e.symm z) := by
  obtain ⟨χ,d,_,b,_,t⟩ := bump J k e.open_target l
  let g := χ * (f ∘ e.symm)
  have p : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases j : z ∈ e.target
    · exact d.contDiff.contDiffAt.mul
        (contMDiffAt_iff_contDiffAt.mp ((c _).comp _ (h.inverse _ j)))
    have n : z ∉ tsupport χ := mt (@b z) j
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp n] with y m
    simp [g,show χ y = 0 from m]
  refine ⟨g,p,fun z j => ?_⟩
  have r : g =ᶠ[𝓝 z] f ∘ e.symm := by
    filter_upwards [t z j] with y i
    simp [g,show χ y = 1 from i]
  refine ⟨r.self_of_nhds,?_⟩
  have v (i : ι) : horizontal (Y i) g z = horizontal (V i) f (e.symm z) :=
    (horizontal_congr _ r).trans (h.pull_test a (l j) (c _) i)
  simp [horizontalNorm,horizontalPair,v]

end
end LiYau.VectorForm
