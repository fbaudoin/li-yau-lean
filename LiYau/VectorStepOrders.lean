import LiYau.VectorDGConverse
import LiYau.VaryingStepTwo

/-! # The two DG orders for arbitrary step-two systems -/
open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable [FiniteDimensional ℝ E] {V : ι → VectorForm.Field 𝓘(ℝ,E) E}
  {x : E} {A : ι → E → ℝ}
set_option backward.isDefEq.respectTransparency false
variable [Fintype ι]

theorem step_orders (b : ∀ x, Bochner.StepTwo V x) (h : ∀ i, ContDiff ℝ ∞ (A i)) :
    DGOrders V A := dg_orders (fun x => Varying.step_two (b x) h)

theorem euclidean_step_orders (b : ∀ x, Bochner.StepTwo V x) :
    DGOrders V (euclideanCorrection V) :=
  step_orders b (euclideanCorrection_smooth V)

end
end LiYau.VectorForm
