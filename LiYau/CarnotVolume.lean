import LiYau.CarnotGroup

/-! # Exact Haar volume of balls in a stratified group -/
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
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

set_option backward.isDefEq.respectTransparency false
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

namespace Stratification
variable {s : ℕ} (G : Stratification V s) [SimplyConnectedSpace X]
include G


theorem volume (μ : Measure X) [μ.IsHaarMeasure] {r : ℝ} (p : 0 < r) :
    let : MetricSpace X := G.hormander.generates.metric
    ∀ x : X, μ (ball x r) = ENNReal.ofReal r ^ G.dimension * μ (ball (1:X) 1) := by
  obtain ⟨T,m,n,j,k⟩ := G.dilation r p
  have e : (mulEquivHaarChar T : ℝ) = r^G.dimension := by
    rw [HaarChart.char_det T m,HaarChart.diagonal_det
      (G.basis.map (tangentSpaceCastModel I (1:X)).toLinearEquiv)
      (fderiv ℝ (HaarChart.atOne I T) (extChartAt I (1:X) 1)) (fun i => r^(i.1.val+1))
      (fun i => HaarChart.eigen (T:=T.toMulEquiv) m (k i)),
      Finset.prod_pow_eq_pow_sum,G.weight_sum,abs_of_pos (by positivity)]
  have l : MeasurePreserving T ((ENNReal.ofReal r ^ G.dimension) • μ) μ := by
    have q : (mulEquivHaarChar T : ENNReal) = ENNReal.ofReal r ^ G.dimension := by
      rw [← ENNReal.ofReal_coe_nnreal,e,ENNReal.ofReal_pow p.le]
    refine ⟨T.continuous.measurable,?_⟩
    rw [Measure.map_smul,← q]
    exact mulEquivHaarChar_smul_map μ T
    exact T.continuous.measurable.aemeasurable
  have b := G.hormander.generates.control
  intro _ x
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  have j2 : Scales V T.toMulEquiv r := j
  have i : T ⁻¹' ball 1 r = ball 1 1 := by
    ext y
    have z : dist (T y) (T 1) = r * dist y 1 :=
      j2.distance m n p a.metric y 1
    rw [map_one] at z
    simp only [mem_preimage,mem_ball,z]
    simpa using (mul_lt_mul_iff_right₀ p (b:=dist y 1) (c:=1))
  rw [group_ball μ x,← l.measure_preimage measurableSet_ball.nullMeasurableSet,i,
    smul_apply,smul_eq_mul]

end Stratification
end Horizontal
end
end LiYau
