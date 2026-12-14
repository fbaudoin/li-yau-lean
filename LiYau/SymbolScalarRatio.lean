import LiYau.SymbolPolarPoint
import LiYau.SymbolScalarOverlap

/-! # Recovering a continuous proportionality factor on the exterior -/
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
variable {A} {Z B : DiffusionSymbol I X} {r : ℝ}

/-- Polarize the quadratic identity. -/
theorem sum_of_quadratic [FiniteDimensional ℝ E] (e : ∀ ξ : TangentSpace I x →L[ℝ] ℝ,
    ξ (Z.map x ξ) = ξ (B.map x ξ) + r * ξ (A.map x ξ)) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    Z.map x ξ = B.map x ξ + r • A.map x ξ := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  let η := LinearMap.toContinuousLinearMap l
  change η (Z.map x ξ - (B.map x ξ + r • A.map x ξ)) = 0
  have E := e (ξ+η)
  simp only [map_add,add_apply,A.symm x ξ η,B.symm x ξ η,Z.symm x ξ η] at E
  rw [map_sub,map_add,map_smul,smul_eq_mul]
  linarith only [E,e ξ,e η]

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless] [Nontrivial X] {U : Set X}

/-- No prescribed scalar field. A pointwise scalar on a dense subset
of a region extends as a continuous coefficient there. -/
theorem SubunitDistance.ratio (d : A.SubunitDistance)
    (h : U ⊆ closure {x | ∃ r : ℝ, ∀ f : X → ℝ, CMDiff ∞ f →
      Z.pair f f x = B.pair f f x + r*A.pair f f x}) :
    ∃ a : X → ℝ, ContinuousOn a U ∧ ∀ x ∈ U, ∀ ξ : TangentSpace I x →L[ℝ] ℝ,
      Z.map x ξ = B.map x ξ + a x • A.map x ξ := by
  choose v c p using d.active
  let a := fun x => (Z.pair (v x) (v x) x - B.pair (v x) (v x) x) / A.pair (v x) (v x) x
  have J (x) (i : x ∈ U) (f : X → ℝ) (b : CMDiff ∞ f) :
      Z.pair f f x = B.pair f f x + a x*A.pair f f x := by
    let g := v x
    have q := c x
    have L : (Z.pair f f x - B.pair f f x)*A.pair g g x =
        (Z.pair g g x - B.pair g g x)*A.pair f f x := by
      refine closure_minimal (s:={y | ∃ r : ℝ, ∀ f : X → ℝ, CMDiff ∞ f →
        Z.pair f f y = B.pair f f y + r*A.pair f f y}) ?_
        (isClosed_eq (((Z.pair_continuous b b).sub (B.pair_continuous b b)).mul
          (A.pair_continuous q q)) (((Z.pair_continuous q q).sub
            (B.pair_continuous q q)).mul (A.pair_continuous b b))) (h i)
      rintro y ⟨r,l⟩
      simp only [Set.mem_ofPred_eq,Pi.mul_apply,Pi.sub_apply,l f b,l (v x) q]
      ring
    unfold a
    have := p x
    field_simp
    unfold g at L
    linarith only [L]
  refine ⟨a,?_,?_⟩
  · intro x hx
    have q := c x
    have P := A.pair_continuous q q
    apply ((((Z.pair_continuous q q).sub (B.pair_continuous q q)).continuousAt.div
      P.continuousAt (p x).ne').continuousWithinAt).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (P.continuousAt.eventually (lt_mem_nhds (p x)))] with y hy i
      change a y = (Z.pair (v x) (v x) y - B.pair (v x) (v x) y) / _
      rw [J y hy _ q,add_sub_cancel_left,mul_div_cancel_right₀ _ (ne_of_gt i)]
    rfl
  intro x hx
  apply sum_of_quadratic
  intro ξ
  obtain ⟨f,b,e⟩ := realize_covector ξ
  simpa only [pair,e] using J x hx f b
end DiffusionSymbol
end
end LiYau
