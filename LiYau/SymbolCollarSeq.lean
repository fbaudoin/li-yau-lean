import LiYau.SymbolLocalizedCut
import LiYau.SymbolFirstCut

/-! # Approximating a Lipschitz cutoff with prescribed constant regions -/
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
/-- Keep the plateaux exact throughout the approximation. Subtract a smooth
bump that agrees with χ off U and localize the residual in U. -/
theorem collar_seq {K U : Set X} (k : IsCompact K) (o : IsOpen U)
    (u : IsCompact (closure U)) {χ : X → ℝ} (p : 0 < R)
    (l : LipschitzWith (Real.toNNReal R) χ)
    (e : ∀ x ∈ K, χ =ᶠ[𝓝 x] 1) (z : ∀ x ∉ U, x ∉ K → χ =ᶠ[𝓝 x] 0) :
    ∃ (a : A.Space μ) (v : ℕ → A.Test μ),
      (∀ n x, x ∈ K → x ∉ U → (v n).val =ᶠ[𝓝 x] 1) ∧
      (∀ n x, x ∉ U → x ∉ K → (v n).val =ᶠ[𝓝 x] 0) ∧
      (∀ᵐ y ∂μ, (A.dirichlet s).formGamma (A.isClosure s).dominant a y ≤ R^2) ∧
      Tendsto (fun n => (v n : A.Space μ)) atTop (𝓝 a) := by
  have := s.full
  let h := A.dirichlet s
  have P := A.isClosure s
  have m := P.intrinsic s d
  have t : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (k.union u)
    intro x hx
    by_contra q
    exact hx ((z x (fun H => q (.inr (subset_closure H))) (fun H => q (.inl H))).self_of_nhds)
  obtain ⟨r,i⟩ := h.intrinsic_rademacher P.dominant m isOpen_univ l.lipschitzOnWith
  rw [Measure.restrict_univ,Real.coe_toNNReal _ p.le] at i
  obtain ⟨a,E⟩ := h.compact_support_lift r l.continuous t (subset_univ _)
  let W := interior {x | χ x = 1}
  have j : K ⊆ W := fun x hx => mem_interior_iff_mem_nhds.mpr (e x hx)
  obtain ⟨b,c,f,tb,_,J⟩ := bump I k isOpen_interior j
  let B : A.Test μ := (⟨b,c,f⟩ : ↥(A.tests μ))
  have outside (x) (hx : x ∉ U) (hy : x ∉ K) : b =ᶠ[𝓝 x] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro i
    have q : χ x = 1 := interior_subset (tb i)
    exact one_ne_zero (q.symm.trans (z x hx hy).self_of_nhds)
  have L : (A.form μ).Test U (a-B) := by
    have D : tsupport (χ-b) ⊆ U := by
      intro x hx
      by_contra t
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
      by_cases h : x ∈ K
      · simpa only [sub_self] using (e x h).sub (J x h)
      simpa only [sub_self] using (z x t h).sub (outside x t h)
    refine ⟨_,(t.sub f).isCompact,D,?_⟩
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub ((A.form μ).j a) ((A.form μ).j B),E,B.ae] with x hx h1 h2 h3
    rw [hx,Pi.sub_apply,h1,h2]
    change (χ-b) x = 0
    exact image_eq_zero_of_notMem_tsupport h3
  obtain ⟨v,q,T⟩ := localized s o L
  have Q (n x) (hx : x ∉ U) : (v n).val =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (q n h))
  refine ⟨a,fun n => v n+B,?_,?_,?_,?_⟩
  · intro n x h hx
    simpa only [zero_add] using! (Q n x hx).add (J x h)
  · intro n x hx hy
    simpa only [zero_add] using! (Q n x hx).add (outside x hx hy)
  · filter_upwards [h.localGamma_global P.dominant E,i] with y hy hz
    exact hy.symm.trans_le hz
  have D := T.add (tendsto_const_nhds (x:=(B : A.Space μ)))
  rw [sub_add_cancel] at D
  simpa only [UniformSpace.Completion.coe_add] using D
end DiffusionSymbol
end
end LiYau
