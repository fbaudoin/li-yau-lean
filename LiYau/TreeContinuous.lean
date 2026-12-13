import LiYau.TreeHarmonic

/-! # Continuous representatives on open sets under resistance -/
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}
variable [μ.IsOpenPosMeasure] [ProperSpace X] {h d} (P : Radial h d)
open Real
variable {v : X → ℝ}



variable {M : ℝ}

include P in
omit [ProperSpace X] in
theorem Radial.continuous_version (o : IsOpen U) (l : D.LocalDomain U v) :
    ∃ g, ContinuousOn g U ∧ g =ᵐ[μ.restrict U] v := by
  classical
  have b (x : U) : ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧
      ∃ g : X → ℝ, Continuous g ∧ g =ᵐ[μ.restrict V] v := by
    obtain ⟨V,i,j,a,t⟩ := l x x.property
    refine ⟨V,i,j,_,P.resistance.cont a,?_⟩
    exact EventuallyEq.trans (ae_restrict_of_ae (P.resistance.ae a).symm) ((ae_restrict_iff' i.measurableSet).mpr t)
  choose V i j f c t using b
  let g (x : X) := if h : x ∈ U then f ⟨x,h⟩ x else 0
  have e (x : U) : EqOn g (f x) (U ∩ V x) := by
    intro y hy
    let z : U := ⟨y,hy.1⟩
    have d : f z =ᵐ[μ.restrict (V z ∩ V x)] f x :=
      EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (t z))
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (t x).symm)
    rw [show g y = f z y by simp [g,hy.1,z]]
    exact Measure.eqOn_of_ae_eq d (c z).continuousOn (c x).continuousOn
      (by rw [((i z).inter (i x)).interior_eq];exact subset_closure) ⟨j z,hy.2⟩
  refine ⟨g,fun x hx => ?_,patch_ae fun x hx => ?_⟩
  · let z : U := ⟨x,hx⟩
    exact ((c z).continuousAt.congr ((((o.inter (i z)).eventually_mem
      (show x ∈ U ∩ V z from ⟨hx,j z⟩)).mono fun _ h => (e z h).symm))).continuousWithinAt
  let z : U := ⟨x,hx⟩
  refine ⟨U ∩ V z,o.inter (i z),⟨hx,j z⟩,?_⟩
  filter_upwards [ae_restrict_mem (o.inter (i z)).measurableSet,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (t z)] with y hy h
  exact (e z hy).trans h

end Tree
end
end LiYau
