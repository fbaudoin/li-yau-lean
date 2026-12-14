import LiYau.SymbolScalarRigidity
import LiYau.SymbolBandConsequences

/-! # Conformal overlap outside a compact set -/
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
include s
variable [I.Boundaryless] {Z : DiffusionSymbol I X} {a : X → ℝ}
  (j : (A.calculus s Z).Commutes)
variable (d : A.SubunitDistance) {D : Set X}

omit s [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem gaussian_exterior (o : X) (k : IsCompact D) {M : ℝ}
    (h : ∀ x ∉ D, ∀ ξ η : TangentSpace I x →L[ℝ] ℝ, Z.map x ξ = A.map x η →
      η (A.map x η) ≤ M * ξ (Z.map x ξ)) : A.GaussianOverlap Z o := by
  obtain ⟨r,m⟩ := k.isBounded.subset_ball o
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro R₀ p
  let R := R₀ + |r| + 1
  have P : 1 ≤ R := by unfold R; linarith [abs_nonneg r]
  refine ⟨R,by unfold R; linarith [abs_nonneg r],?_⟩
  intro x hx
  have H : x ∉ D := by
    intro i
    apply hx.2
    exact ball_subset_closedBall (ball_subset_ball (by unfold R; linarith [le_abs_self r]) (m i))
  apply subset_closure
  intro ξ η e
  apply (h x H ξ η e).trans
  apply mul_le_mul_of_nonneg_right _ (Z.nonneg _ _)
  have L := le_mul_of_one_le_right (abs_nonneg M) (one_le_pow₀ P (n:=2))
  linarith only [le_abs_self M,L,Real.add_one_le_exp (|M| *R^2)]

include j d
/-- The factor can be merely continuous on the exterior. No comparison
or nondegeneracy is imposed on the compact exceptional set. -/
theorem scalar_exterior_overlap (o : X) (k : IsCompact D) (c : ContinuousOn a Dᶜ)
    (h : ∀ x ∉ D, A.ScalarAt Z a x) : A.GaussianOverlap Z o := by
  obtain ⟨χ,dχ,t,_,_,one⟩ := bump I k isOpen_univ (subset_univ _)
  let b := fun x => (1-χ x)*a x
  have B : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ D
    · have E : b =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [one x hx] with y hy
        simp [b,hy]
      exact continuousAt_const.congr E.symm
    exact (continuousAt_const.sub dχ.continuous.continuousAt).mul
      (c.continuousAt (k.isClosed.isOpen_compl.mem_nhds hx))
  let U := D ∪ tsupport χ
  have K : IsCompact U := k.union t.isCompact
  obtain ⟨M,m⟩ := K.exists_bound_of_continuousOn B.continuousOn
  have H (x) (i : x ∉ U) : A.ScalarAt Z b x := by
    intro ξ
    obtain ⟨w,u,v⟩ := h x (fun j => i (.inl j)) ξ
    exact ⟨w,u,by simp [b,image_eq_zero_of_notMem_tsupport (fun j => i (.inr j)),v]⟩
  have T (x) (i : M < b x) : A.ScalarAt Z b x :=
    H x (fun l => i.not_ge ((le_abs_self _).trans (m x l)))
  have L := scalar_bound s j d B o (fun x i => (T x i).lower)
    (fun x i g _ => T x i (mvfderiv I g x))
  apply gaussian_exterior o K (M:=max M (b o))
  intro x hx ξ η e
  rw [(H x hx).common ξ η e]
  exact mul_le_mul_of_nonneg_right (L x) (Z.nonneg _ _)
end DiffusionSymbol
end
end LiYau
