import LiYau.VectorCombination
import LiYau.VectorClosedForm

/-! # Smooth positive changes of reference density -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [IsLocallyFiniteMeasure μ] {w A : X → ℝ}

/-- The logarithmic derivative correction requires no global bound on the weight. -/
theorem Adjoint.weight (D : Adjoint μ v A) (c : CMDiff ∞ w) (p : ∀ x, 0 < w x) :
    Adjoint (μ.withDensity fun x => ENNReal.ofReal (w x)) v
      (fun x => A x - horizontal v w x / w x) := by
  refine ⟨D.1.sub ((horizontal_continuous v c).div c.continuous (fun x => (p x).ne')),?_⟩
  intro f d k
  rw [integral_withDensity_eq_integral_toReal_smul₀ c.continuous.measurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ c.continuous.measurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p _).le,smul_eq_mul]
  rw [D.product c d k]
  apply integral_congr_ae
  filter_upwards with x
  have := p x
  field_simp

omit [Fintype ι] in
theorem HasAdjoints.weight (D : HasAdjoints μ V) (c : CMDiff ∞ w) (p : ∀ x, 0 < w x) :
    HasAdjoints (μ.withDensity fun x => ENNReal.ofReal (w x)) V := by
  intro i
  obtain ⟨A,h⟩ := D i
  exact ⟨_,h.weight c p⟩

theorem weighted_dirichlet [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] (D : HasAdjoints μ V) (c : CMDiff ∞ w) (p : ∀ x, 0 < w x) :
    (form (μ.withDensity fun x => ENNReal.ofReal (w x)) V).IsDirichlet := by
  have := IsLocallyFiniteMeasure.withDensity_ofReal (μ:=μ) c.continuous
  exact dirichlet _ _ (D.weight c p)

end VectorForm
end
end LiYau
