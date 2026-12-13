import LiYau.VectorStepChart
import LiYau.VaryingCubic

/-! # Transporting a bound on bracket length without losing the order -/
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

variable {n : ℕ}

def StepAtMost (V : ι → Field I X) (x : X) (n : ℕ) :=
  ∃ w : Fin (Module.finrank ℝ E) → Word ι,
    (∀ i, (w i).length ≤ n) ∧ LinearIndependent ℝ (fun i => ((w i).eval V).val x)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem StepAtMost.bracket (b : StepAtMost V x n) : BracketRank V x := by
  obtain ⟨w,_,h⟩ := b
  exact ⟨w,h⟩

omit [BorelSpace E] [BorelSpace X] [ν.IsAddHaarMeasure] in
theorem DensityChart.finite_step (h : DensityChart I μ ν e ρ) (a : ChartFields V Y e)
    (i : x ∈ e.source) (b : StepAtMost V x n) : StepAtMost Y (e x) n := by
  obtain ⟨w,l,j⟩ := b
  refine ⟨w,l,LinearIndependent.of_comp (mfderiv I J e x).inverse.toLinearMap ?_⟩
  change LinearIndependent ℝ (fun k => mpullback I J e ((w k).eval Y).val x)
  simp_rw [h.word a _ i]
  exact j

theorem Word.length_relabel {β : Type*} (w : Word ι) (a : ι → β) :
    (w.relabel a).length = w.length := by
  induction w with
  | leaf => rfl
  | bracket u w i j => simp only [relabel,length,i,j]

omit [MeasurableSpace E] [BorelSpace E] in
theorem Agrees.finite_step {β : Type*} {W : ι ⊕ β → Field J E} {U : Set E}
    (a : Agrees Y W U) (i : U ∈ 𝓝 z) (b : StepAtMost Y z n) : StepAtMost W z n := by
  have g (j : ι) : (Y j).val =ᶠ[𝓝 z] (W (.inl j)).val := by
    filter_upwards [i] with y hy
    exact ((a y hy).1 j).symm
  obtain ⟨w,l,j⟩ := b
  refine ⟨fun k => (w k).relabel Sum.inl,fun k => by rw [Word.length_relabel]; exact l k,?_⟩
  have e : (fun k => (((w k).relabel Sum.inl).eval W).val z) =
      fun k => ((w k).eval Y).val z := funext fun k => ((w k).locality (V:=Y) (W:=W) (x:=z) Sum.inl g).eq_of_nhds.symm
  rw [e]
  exact j

omit [MeasurableSpace E] [BorelSpace E] in
theorem StepAtMost.interior_three [Fintype ι] (b : StepAtMost Y z 3)
    {A : ι → E → ℝ} (h : ∀ i, ContDiff ℝ ∞ (A i)) : InteriorAt Y A z := by
  classical
  let _ := (Fintype.equivFin ι).linearOrder
  obtain ⟨w,l,j⟩ := b
  change LinearIndependent ℝ (fun i => coordinateWord Y (w i) z) at j
  exact Varying.step_three w l (j.span_eq_top_of_card_eq_finrank' (by simp)) h

end
end LiYau.VectorForm
