import LiYau.Varying.StepFields

/-! # Brackets of the limiting fields recover the original first brackets -/
open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable {V : ι → VectorForm.Field 𝓘(ℝ,E) E}
  {x : E} {A : ι → E → ℝ}
set_option backward.isDefEq.respectTransparency false

open Bochner
variable [Fintype ι]
local notation "H" => (ι → ℝ)
local notation "D" => (ι → ℝ) × E
local notation "K" => 𝓘(ℝ,(ι → ℝ) × E)
open scoped Classical

variable [FiniteDimensional ℝ E]

def linearPart (V : ι → VectorForm.Field J E) (x : E) (i : ι) : (D) →L[ℝ] E :=
  (fderiv ℝ (coordinateWord V (.leaf i)) x).comp (offset V (x,0))

theorem at_zero (V : ι → VectorForm.Field J E) (x : E) (i : ι) :
    coordinateWord (liftFields V (x,0)) (.leaf (.inl i)) =
      fun z => ((Pi.single i 1 : ι → ℝ),linearPart V x i z) := by
  funext z
  change (_,secant (coordinateWord V (.leaf i)) x (offset V (x,0) z) 0) = _
  rw [secant_zero]
  rfl

theorem limit_derivative (V : ι → VectorForm.Field J E) (x : E) (i j : ι) :
    fderiv ℝ (coordinateWord (liftFields V (x,0)) (.leaf (.inl i))) 0
      (coordinateWord (liftFields V (x,0)) (.leaf (.inl j)) 0) =
      (0,fderiv ℝ (coordinateWord V (.leaf i)) x (coordinateWord V (.leaf j) x)) := by
  rw [at_zero,at_zero,((hasFDerivAt_const (𝕜:=ℝ) (Pi.single i 1 : ι → ℝ) (0:(D))).prodMk
    (linearPart V x i).hasFDerivAt).fderiv]
  change ((0:H),fderiv ℝ (coordinateWord V (.leaf i)) x
    (offset V (x,0) (Pi.single j 1,linearPart V x j 0))) = _
  rw [offset_apply,synthesis_basis,zero_smul,add_zero]
  rfl

theorem limit_bracket (V : ι → VectorForm.Field J E) (x : E) (i j : ι) :
    coordinateWord (liftFields V (x,0)) (.bracket (.leaf (.inl i)) (.leaf (.inl j))) 0 =
      (0,coordinateWord V (.bracket (.leaf i) (.leaf j)) x) := by
  rw [coordinate_bracket,coordinate_bracket,limit_derivative,limit_derivative]
  simp
end
end LiYau.Varying
