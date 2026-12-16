import LiYau.SpeedChengYau
import LiYau.Form.UniformLY

/-! # Elliptic transfer with an explicit constant depending only on the distortion and input bound -/
open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

set_option linter.unusedSectionVars false

namespace SpeedChange

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y]
  {G : HeatKernelSpace X} {H : HeatKernelSpace Y} (T : SpeedChange G H)



open FormData.IsDirichlet

def Condition {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] (B : HeatKernelSpace Z)
    (P : Set Z → (Z → ℝ) → Prop) (R C : ℝ) : Prop :=
  VolumeBound B.μ R C ∧ PoincR0 B.μ B.Γ B.Floc R C ∧ WeakCY B P R C

noncomputable def volumeCost (k c : ℝ) :=
  k ^ 2 * (c ^ 2 * Real.exp (4 * Real.log c * (2 * k)))

noncomputable def piCost (k c : ℝ) :=
  let v := volumeCost k c
  let M := v ^ 2 * Real.exp (4 * Real.log v * 3) *
    (v * (1 / (8 * k)) ^ (-Real.logb 2 v))
  let D := v ^ 2 * Real.exp (4 * Real.log v * 4)
  64 * (2*k*Real.sqrt (max c 0))^2 * (M*D)

noncomputable def cost (k c : ℝ) := max 1 (max (volumeCost k c) (max (piCost k c) (2*k*c)))

theorem transfer {P : Set X → (X → ℝ) → Prop} {Q : Set Y → (Y → ℝ) → Prop}
    (mono : ∀ U V f, U ⊆ V → P V f → P U f)
    (harm : ∀ U f, Q U f → P (T.e ⁻¹' U) (f ∘ T.e))
    {R C : ℝ} (hr : 0 < R) (hc : 1 ≤ C) (h : Condition G P R C) :
    Condition H Q (T.a*R) (cost (T.b/T.a) C) := by
  let k := T.b/T.a
  have v : T.cH C = volumeCost k C := by unfold cH volumeCost k; rw [mul_div_assoc]
  have p : T.CPH C C = piCost k C := by unfold CPH MT DT; rw [v]; rfl
  have i : T.cH C ≤ cost k C := v.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  have j : T.CPH C C ≤ cost k C := p.le.trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have l : 2*k*C ≤ cost k C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨VolumeBound.mono (T.doubling hc h.1) i,?_,?_⟩
  · intro o r a b W op m f q e u
    exact (T.poincare hr hc h.1 h.2.1 o r a b W op m f q e u).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right j
        (sq_nonneg _))) zero_le)
  intro o r a b f q e
  exact (T.weakCY mono harm hr h.2.2 o r a b f q e).mono fun _ hx =>
    hx.trans (div_le_div_of_nonneg_right l a.le)

end SpeedChange
end LiYau
