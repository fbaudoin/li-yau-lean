import LiYau.VectorBracketDelayed

/-! # The positive smooth representative on compact strips without a Li–Yau hypothesis -/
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
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
variable {T : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
local notation "L" => Ioo (0:ℝ) T
include B K

omit B K in
theorem half_strip (t : ℝ) (i : t ∈ L) : 0 < t ∧ t/2 ∈ L :=
  ⟨i.1,half_pos i.1,(half_lt_self i.1).trans i.2⟩

omit [CompactSpace X] [I.Boundaryless] in
theorem WeakRegular.orbit_caloric (q : WeakRegular μ V) (j : 0 < T)
    (u' : (form μ V).PositiveWeak T u) (hv : (D₁).Orbit (Ioo 0 T) u v) :
    Caloric V A (K.version v) (Ioo 0 T ×ˢ univ) := by
  obtain ⟨f,r,c⟩ := q _ j _ u'.1
  let w := K.version v
  have b : ContinuousOn w.uncurry (Ioo 0 T ×ˢ univ) := K.version_continuous hv isOpen_Ioo half_strip
  have a : ContinuousOn f.uncurry (Ioo 0 T ×ˢ univ) := fun z hz =>
    (c z.1 hz.1 z.2).self_of_nhds.continuousAt.continuousWithinAt
  have p := K.version_agrees hv half_strip
  have e : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → w s =ᵐ[μ] f s := by
    filter_upwards [p,r] with s h k i
    exact (h i).trans (k i).symm
  apply (caloric_iff B isOpen_Ioo isOpen_univ).mpr
  constructor
  · constructor
    · classical
      convert b.measurable_piecewise (continuousOn_const (c:=(0:ℝ)))
        (isOpen_Ioo.prod isOpen_univ).measurableSet using 1
      ext z
      by_cases i : z ∈ Ioo 0 T ×ˢ (univ : Set X) <;> simp [Set.piecewise,i,Function.uncurry,w]
    intro J k o i U m n l
    obtain ⟨g,⟨h,z⟩,s⟩ := u'.1.2 J k o i U m n l
    refine ⟨g,⟨h,?_⟩,s⟩
    filter_upwards [p,z] with y hy hz t
    filter_upwards [hy (i t),hz t] with x hx hw g
    exact (hw g).trans hx.symm
  intro t ht x _
  have y : w.uncurry =ᶠ[𝓝 (t,x)] f.uncurry := by
    filter_upwards [(continuous_fst.tendsto (t,x)).eventually (isOpen_Ioo.mem_nhds ht)]
      with z hz
    exact congrFun (agree isOpen_Ioo a b e hz) z.2
  filter_upwards [c _ ht x,y.eventuallyEq_nhds] with z hz he
  exact hz.congr_of_eventuallyEq he

end
end LiYau.VectorForm
