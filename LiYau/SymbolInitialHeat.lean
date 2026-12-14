import LiYau.SymbolHeatTail
import LiYau.SymbolSquareGraph

/-! # Smoothing the horizontal energy with only an initial L² bound -/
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

open Curvature
variable [I.Boundaryless]

variable [IsLocallyFiniteMeasure μ] {p : ℝ → X → X → ℝ}
open FormData FormData.IsDirichlet FormData.IsDirichlet.Kernel
include s
theorem horizontal_smoothing (K : (A.dirichlet s).Kernel p) (q : SmoothKernel I p)
    (c : CMDiff ∞ f) (k : HasCompactSupport f)
    {a t M : ℝ} (i : 0 < a) (l : a ≤ t) (h : GraphSize μ M f) :
    let u := evolve μ p f t
    Integrable (A.pair u u) μ ∧ (∫ x, A.pair u u x ∂μ) ≤ M/a := by
  have := s.full
  let H := A.dirichlet s
  have e := A.isClosure s
  obtain ⟨v,_,b,_,_⟩ := A.generator s c k
  let w := (A.form μ).j v
  have ht := i.trans_le l
  have z : ⇑((A.form μ).j (H.heatLift w t)) =ᵐ[μ] evolve μ p f t := K.heatLift_rep H ht b
  obtain ⟨D,Y⟩ := H.localGamma_energy e.dominant z
  have L := e.gamma_smooth ((evolve_smooth (μ:=μ) q c.continuous k).slice ht)
  intro u
  refine ⟨D.congr L,?_⟩
  unfold u
  rw [← integral_congr_ae L,← Y]
  apply (H.heat_test_bound ht w _).trans
  rw [H.j_heatLift w ht]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg w) i l)
    (H.heat_contract t w) (norm_nonneg _) (by positivity))
  rw [div_mul_eq_mul_div,← sq]
  exact div_le_div_of_nonneg_right ((sq_L2 w b).2.symm.trans_le h.2.2) i.le
end DiffusionSymbol
end
end LiYau
