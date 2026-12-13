import LiYau.BookWeakCut

/-! # Unitary translations and directional components in Euclidean L² -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

local notation "ν" => (volume : Measure E)
def shift (v : E) : Lp F 2 ν →ₗᵢ[ℝ] Lp F 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume v)

theorem shift_ae (v : E) {u : Lp F 2 ν} (h : ⇑u =ᵐ[ν] f) :
    ⇑(shift v u) =ᵐ[ν] fun x => f (x+v) :=
  (Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume v)).trans
    ((measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp h)

@[simp] theorem shift_zero (u : Lp F 2 ν) : shift (0:E) u = u :=
  Lp.ext (by simpa using shift_ae (0:E) (u := u) EventuallyEq.rfl)

@[simp] theorem shift_cancel (v : E) (u : Lp F 2 ν) : shift v (shift (-v) u) = u :=
  Lp.ext (by simpa using shift_ae v (shift_ae (-v) (u := u) EventuallyEq.rfl))

theorem shift_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (v : E) (u w : Lp X 2 ν) :
    inner ℝ (shift v u) w = inner ℝ u (shift (-v) w) := by
  simpa only [shift_cancel] using (shift v).inner_map_map u (shift (-v) w)

def component (v : E) : Lp E 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (innerSL ℝ v).compLpL 2 volume

theorem component_ae (v : E) {u : Lp E 2 ν} {G : E → E} (h : ⇑u =ᵐ[ν] G) :
    ⇑(component v u) =ᵐ[ν] fun x => inner ℝ (G x) v := by
  apply (ContinuousLinearMap.coeFn_compLpL (innerSL ℝ v) u).trans
  filter_upwards [h] with x e
  rw [e,innerSL_apply_apply,real_inner_comm]

theorem component_norm (v : E) (u : Lp E 2 ν) : ‖component v u‖ ≤ ‖v‖ * ‖u‖ :=
  ((component v).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.norm_compLpL_le (innerSL ℝ v)).trans_eq (innerSL_apply_norm ℝ v)) (norm_nonneg _))

end
end LiYau.Book.Sobolev
