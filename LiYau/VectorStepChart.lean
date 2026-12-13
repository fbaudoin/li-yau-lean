import LiYau.VaryingStepTwo
import LiYau.VectorChartInterior

/-! # Step two in volume coordinates and under extension -/
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
local notation "J" => 𝓘(ℝ,E)
variable {ι : Type*} {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ,E) E} {x : X} {z : E}
open VectorField
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
set_option backward.isDefEq.respectTransparency false
open Bochner

omit [BorelSpace E] [BorelSpace X] [ν.IsAddHaarMeasure] in
theorem DensityChart.step (h : DensityChart I μ ν e ρ) (a : ChartFields V Y e)
    (i : x ∈ e.source) (b : StepTwo V x) : StepTwo Y (e x) := by
  let R := (mfderiv I J e x).toLinearMap
  let S := Submodule.span ℝ (range (fun j => (Sum.elim Y (brackets Y) j).val (e x)))
  have g : ⊤ ≤ S.comap R := by
    rw [← show Submodule.span ℝ (range (fun j => (Sum.elim V (brackets V) j).val x)) = ⊤ from b]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine Submodule.subset_span ⟨j,?_⟩
    rcases j with j|⟨j,k⟩
    · exact (a x i j).symm
    exact (h.invertible i).inverse_apply_eq.mp (h.word a (.bracket (.leaf j) (.leaf k)) i)
  apply top_unique
  intro v _
  obtain ⟨w,rfl⟩ := (h.invertible i).surjective v
  exact g (show w ∈ (⊤ : Submodule ℝ (TangentSpace I x)) from Submodule.mem_top)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem Agrees.step {β : Type*} {W : ι ⊕ β → Field I X} {U : Set X}
    (a : Agrees V W U) (i : U ∈ 𝓝 x) (b : StepTwo V x) : StepTwo W x := by
  have g (j : ι) : (V j).val =ᶠ[𝓝 x] (W (.inl j)).val := by
    filter_upwards [i] with y hy
    exact ((a y hy).1 j).symm
  apply top_unique
  rw [← show Submodule.span ℝ (range (fun j => (Sum.elim V (brackets V) j).val x)) = ⊤ from b]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  rcases j with j|⟨j,k⟩
  · exact ⟨.inl (.inl j),(g j).eq_of_nhds.symm⟩
  exact ⟨.inr (.inl j,.inl k),((g j).mlieBracket_vectorField_eq (g k)).symm⟩

end
end LiYau.VectorForm
