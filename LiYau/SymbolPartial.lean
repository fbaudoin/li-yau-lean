import LiYau.SymbolShrinking

/-! # Convergence of derivatives of smooth averages at a point -/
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
variable [MeasurableSpace X] {μ : Measure X} [BorelSpace X]
  [IsFiniteMeasureOnCompacts μ] {o : X} {f : ℕ → X → ℝ}

theorem Shrinking.partial (a : Shrinking I μ o f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → X → ℝ} {U : Set F} {x : F} (b : IsOpen U) (j : x ∈ U)
    (c : ∀ z ∈ U, ∀ y, ContMDiffAt (𝓘(ℝ,F).prod I) 𝓘(ℝ,ℝ) ∞ g.uncurry (z,y)) :
    Tendsto (fun n => fderiv ℝ (fun z => ∫ y, g z y * f n y ∂μ) x) atTop
      (𝓝 (fderiv ℝ (fun z => g z o) x)) := by
  have h : Continuous (fun y => fderiv ℝ (fun z => g z y) x) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (smooth_partial (c x j y)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  refine (a.average h).congr' (Eventually.of_forall fun n => ?_)
  have k := (a.compact n).isCompact
  have d := compact_derivative (f:=g) (μ:=μ) b k k.measure_lt_top.ne
    (a.smooth n).continuous (fun z hz y _ => c z hz y) j
  have e : (fun z => ∫ y, g z y * f n y ∂μ) =
      fun z => ∫ y in tsupport (f n), f n y • g z y ∂μ := by
    funext z
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul])]
    simp [mul_comm]
  dsimp only
  rw [e,d.fderiv,setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul])]
end DiffusionSymbol
end
end LiYau
