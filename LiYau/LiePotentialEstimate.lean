import LiYau.LiePotentialSmooth

/-! # One initial measure and one pointwise estimate on a finite or infinite strip -/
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
variable {J : Set ℝ} {U W : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

variable {a b δ : ℝ} {ν : Measure X} {p : ℝ → X → X → ℝ}

theorem Solution.on_strip (q : Solution μ V J univ u)
    (l : SmoothEstimate μ V a b δ)
    (o : IsOpen J) (c : OrdConnected J)
    (r : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ J) (s : ∀ t ∈ J, 0 < t)
    (m : ∀ t ∈ J, ∀ x, 0 < u t x) (t : ℝ) (i : t ∈ J) (x : X) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      δ * timeD (fun z => log ∘ u z) t x ≤ b + a/t := by
  obtain ⟨T,_,j,k⟩ := strip_window o c r s isCompact_singleton (singleton_subset_iff.mpr i)
  exact l T u ⟨fun _ h => q.1 _ (k h),fun _ h => q.2 _ (k h)⟩
    (fun _ h => m _ (k h)) t (j (mem_singleton _)) x

/-- The measure is regular, nonzero and need not have finite total mass.
The estimate is pointwise for its smooth potential, including on an unbounded strip. -/
def SmoothTrace (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (p : ℝ → X → X → ℝ) (a b δ : ℝ) (J : Set ℝ) (u : ℝ → X → ℝ) (ν : Measure X) :=
  let v := fun t x => ∫ y, p t x y ∂ν
  PositiveTrace μ p J u ν ∧ Solution μ V J univ v ∧
    (∀ T > 0, Ioo 0 T ⊆ J →
      (dirichlet μ V).SolutionLY ((identify μ V).dominant (dirichlet μ V)) T a b δ u v) ∧
    ∀ t ∈ J, ∀ x, horizontalPair V (log ∘ v t) (log ∘ v t) x -
      δ * timeD (fun z => log ∘ v z) t x ≤ b + a/t

variable [PreconnectedSpace X] (h : Hormander V)
namespace Hormander
include h

theorem smooth_trace (D : ControlDistance V) (K : (dirichlet μ V).Kernel p)
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ)
    (L : (dirichlet μ V).HasLY ((identify μ V).dominant (dirichlet μ V)) p a b δ)
    (o : IsOpen J) (c : OrdConnected J)
    (r : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ J) (s : ∀ t ∈ J, 0 < t)
    (w : (form μ V).Weak J univ u) (j : FormData.Positive μ (J ×ˢ univ) u) :
    ∃! ν : Measure X, SmoothTrace μ V p a b δ J u ν := by
  let : IsIsometricSMul X X := D.isometric
  let : CompleteSpace X := complete_left X
  have m := (identify μ V).intrinsic (dirichlet μ V) D.metric
  obtain ⟨ν,q,e⟩ := K.positive_trace _ _ m ha hb hd L o c r s w j
  have z := h.trace_solution D K ha hb hd L o c r s q
  have l : SmoothEstimate μ V a b δ :=
    smooth_of_weak ((K.weak_LY_iff _ m ha hb hd).mp L)
  refine ⟨ν,⟨q,z,?_,z.on_strip l o c r s (fun t i x => (q.2.2.2.1 t i x).2)⟩,
    fun η b => e η b.1⟩
  intro T _ k
  exact K.trace_LY _ _ m ha hb hd L ⟨q.1,q.2.1,q.2.2.1.mono fun _ g ht => g (k ht),
    fun t ht => q.2.2.2.1 t (k ht),q.2.2.2.2.mono (prod_mono k (Subset.refl _))⟩


theorem smooth_trace_iff (D : ControlDistance V) (K : (dirichlet μ V).Kernel p)
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ)
    (L : (dirichlet μ V).HasLY ((identify μ V).dominant (dirichlet μ V)) p a b δ)
    (o : IsOpen J) (c : OrdConnected J)
    (r : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ J) (s : ∀ t ∈ J, 0 < t) :
    (form μ V).Weak J univ u ∧ FormData.Positive μ (J ×ˢ univ) u ↔
      Measurable ((J ×ˢ univ).indicator (fun z : ℝ × X => u z.1 z.2)) ∧
        ∃! ν : Measure X, SmoothTrace μ V p a b δ J u ν := by
  constructor
  · rintro ⟨w,j⟩
    exact ⟨w.1,h.smooth_trace D K ha hb hd L o c r s w j⟩
  rintro ⟨g,ν,q,_⟩
  let : IsIsometricSMul X X := D.isometric
  let : CompleteSpace X := complete_left X
  have m := (identify μ V).intrinsic (dirichlet μ V) D.metric
  exact K.finite_potential_weak _ _ m ha hb hd L o c r s
    ⟨g,ν,q.1.1,q.1.2.1,fun t i x => (q.1.2.2.2.1 t i x).1,q.1.2.2.1⟩

end Hormander
end Horizontal
end
end LiYau
