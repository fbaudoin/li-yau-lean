import LiYau.TimeChange
import LiYau.ThmCUniform

/-!
# Corollary `bounded-time-change`: the scale-invariant case (paper, Section 6.7, `sec:time-change`)

* `TimeChange.symm`: the time change by `h⁻¹` (bounds `1/b ≤ h⁻¹ ≤ 1/a`) inverts a time change;
* `TimeChange.LY_transfer_scale_inv`: on an unbounded space, the scale-invariant Li–Yau inequality
  `LY(A, 0, δ)` for the original kernel gives `LY(A', 0, δ')` for the time-changed kernel;
* `TimeChange.LY_iff_scale_inv`: **the scale-invariant Li–Yau inequality holds for `L_h` iff it
  holds for `L`**.

The constants of the uniform Theorem C (`ThmCUniform.lean`) and of `ii_transfer` depend only
on the constants of the hypothesis and on `a`, `b`, not on the scale; this is what makes the
transfer at all scales possible.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

set_option linter.unusedSectionVars false

namespace TimeChange

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y]
  {sx sy : PoissonScope} {G : IIKernel X sx} {H : IIKernel Y sy} (T : TimeChange G H)

theorem preimage_symm_preimage (S : Set X) : T.e ⁻¹' (T.e.symm ⁻¹' S) = S := by
  ext x; simp

theorem comp_symm_comp {β : Type*} (f : X → β) : (f ∘ T.e.symm) ∘ T.e = f := by
  ext x; simp

/-- The inverse time change: `μ = (h⁻¹)² μ_h`, `Γ = h² Γ_h`. -/
noncomputable def symm : TimeChange H G where
  e := T.e.symm
  a := 1 / T.b
  b := 1 / T.a
  ha := by have := T.hb; positivity
  hab := one_div_le_one_div_of_le T.ha T.hab
  dist_lower := fun y y' => by
    have h := T.dist_upper (T.e.symm y) (T.e.symm y')
    rw [T.e.apply_symm_apply, T.e.apply_symm_apply] at h
    rw [one_div_mul_eq_div, div_le_iff₀ T.hb, mul_comm]; exact h
  dist_upper := fun y y' => by
    have h := T.dist_lower (T.e.symm y) (T.e.symm y')
    rw [T.e.apply_symm_apply, T.e.apply_symm_apply] at h
    rw [one_div_mul_eq_div, le_div_iff₀ T.ha, mul_comm]; exact h
  h := fun y => 1 / T.h (T.e.symm y)
  h_meas := (T.h_meas.comp T.e.symm.measurable).const_div 1
  h_lower := fun y => one_div_le_one_div_of_le (T.h_pos _) (T.h_upper _)
  h_upper := fun y => one_div_le_one_div_of_le T.ha (T.h_lower _)
  μ_eq := by
    ext S hS
    have hS' : MeasurableSet (T.e.symm ⁻¹' S) := T.e.symm.measurable hS
    have hFm : Measurable fun y => ENNReal.ofReal ((1 / T.h (T.e.symm y)) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((T.h_meas.comp T.e.symm.measurable).const_div 1).pow_const 2)
    rw [Measure.map_apply T.e.symm.measurable hS, withDensity_apply _ hS',
      T.lintegral_H hS' hFm, T.preimage_symm_preimage]
    have e1 : ∀ x, ENNReal.ofReal (T.h x ^ 2) *
        ENNReal.ofReal ((1 / T.h (T.e.symm (T.e x))) ^ 2) = 1 := fun x => by
      rw [T.e.symm_apply_apply, ← ENNReal.ofReal_mul (sq_nonneg _),
        show T.h x ^ 2 * (1 / T.h x) ^ 2 = 1 by field_simp [(T.h_pos x).ne'], ENNReal.ofReal_one]
    simp_rw [e1]
    rw [setLIntegral_const, one_mul]
  Γ_eq := fun f => by
    refine T.ae_H ?_
    filter_upwards [T.Γ_eq (f ∘ T.e.symm)] with x hx
    simp only [T.e.symm_apply_apply]
    rw [hx, T.comp_symm_comp]
    field_simp [(T.h_pos x).ne']
  Floc_iff := fun U f => by
    have h := T.Floc_iff (T.e.symm ⁻¹' U) (f ∘ T.e.symm)
    rw [T.preimage_symm_preimage, T.comp_symm_comp] at h
    exact h.symm
  harm_iff := fun U u => by
    have h := T.harm_iff (T.e.symm ⁻¹' U) (u ∘ T.e.symm)
    rw [T.preimage_symm_preimage, T.comp_symm_comp] at h
    exact h.symm

include T in
/-- Unboundedness passes to `(X, d_h)`. -/
theorem unbounded_Y (hunb : ∀ (x : X) (ρ : ℝ), ∃ x', ρ ≤ dist x x') :
    ∀ (y : Y) (ρ : ℝ), ∃ y', ρ ≤ dist y y' := by
  intro y ρ
  obtain ⟨x', hx'⟩ := hunb (T.e.symm y) (ρ / T.a)
  refine ⟨T.e x', ?_⟩
  have h := T.dist_lower (T.e.symm y) x'
  rw [T.e.apply_symm_apply] at h
  rw [div_le_iff₀ T.ha] at hx'
  linarith [mul_comm (dist (T.e.symm y) x') T.a]

include T in
/-- **Corollary `bounded-time-change`, scale-invariant case** (unbounded `X`). -/
theorem LY_transfer_scale_inv (hunb : ∀ (x : X) (ρ : ℝ), ∃ x', ρ ≤ dist x x')
    (hLY : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ H.LY A 0 δ := by
  have ha := T.ha; have hb := T.hb
  obtain ⟨c, CP, C, hc, hC, hii⟩ := (G.theoremC_scale_invariant hunb).1 hLY
  refine (H.theoremC_scale_invariant (T.unbounded_Y hunb)).2
    ⟨T.cH c, T.CPH c CP, 2 * (T.b / T.a) * C, T.one_le_cH hc, by positivity, fun R1 hR1 => ?_⟩
  obtain ⟨hD, hP, hCY⟩ := hii (R1 / T.a) (by positivity)
  obtain ⟨-, -, hD', hP', hCY'⟩ := T.ii_transfer (by positivity) hc hC hD hP hCY
  have e : T.a * (R1 / T.a) = R1 := by field_simp
  rw [e] at hD' hP' hCY'
  exact ⟨hD', hP', hCY'⟩

include T in
/-- **Corollary `bounded-time-change`**, last assertion: on an unbounded space, the
scale-invariant Li–Yau inequality holds for `L_h` iff it holds for `L`. -/
theorem LY_iff_scale_inv (hunb : ∀ (x : X) (ρ : ℝ), ∃ x', ρ ≤ dist x x') :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔ (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ H.LY A 0 δ) :=
  ⟨T.LY_transfer_scale_inv hunb, T.symm.LY_transfer_scale_inv (T.unbounded_Y hunb)⟩

end TimeChange

end LiYau
