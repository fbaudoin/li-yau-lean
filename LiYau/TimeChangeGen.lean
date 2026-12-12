import LiYau.TimeChangeSI
import LiYau.ThmCGeneral

/-!
# Corollary `bounded-time-change`, scale-invariant case, on every nontrivial space

For `IICKernel`s (the facts of Step 6 of Proposition `local-poisson` on compact spaces), the
scale-invariant Li–Yau inequality holds for `L_h` iff it holds for `L`, without the
unboundedness assumption of `TimeChange.LY_iff_scale_inv`.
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

/-- Nontriviality passes along `e`. -/
theorem nontrivial_Y {sx sy : PoissonScope} {G : IIKernel X sx} {H : IIKernel Y sy} (T : TimeChange G H) [Nontrivial X] :
    Nontrivial Y := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact ⟨⟨T.e a, T.e b, fun h => hab (T.e.injective h)⟩⟩

/-- **Corollary `bounded-time-change`, scale-invariant case** (any nontrivial `X`). -/
theorem LY_transfer_scale_inv_gen {sx sy : PoissonScope} {G : IICKernel X sx} {H : IICKernel Y sy}
    (T : TimeChange G.toIIKernel H.toIIKernel) [Nontrivial X]
    (hLY : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ H.LY A 0 δ := by
  have := T.nontrivial_Y
  have ha := T.ha; have hb := T.hb
  obtain ⟨c, CP, C, hc, hC, hii⟩ := G.theoremC_scale_invariant_gen.1 hLY
  refine H.theoremC_scale_invariant_gen.2
    ⟨T.cH c, T.CPH c CP, 2 * (T.b / T.a) * C, T.one_le_cH hc, by positivity, fun R1 hR1 => ?_⟩
  obtain ⟨hD, hP, hCY⟩ := hii (R1 / T.a) (by positivity)
  obtain ⟨-, -, hD', hP', hCY'⟩ := T.ii_transfer (by positivity) hc hC hD hP hCY
  have e : T.a * (R1 / T.a) = R1 := by field_simp
  rw [e] at hD' hP' hCY'
  exact ⟨hD', hP', hCY'⟩

/-- **Corollary `bounded-time-change`**, last assertion, on every nontrivial space: the
scale-invariant Li–Yau inequality holds for `L_h` iff it holds for `L`. -/
theorem LY_iff_scale_inv_gen {sx sy : PoissonScope} {G : IICKernel X sx} {H : IICKernel Y sy}
    (T : TimeChange G.toIIKernel H.toIIKernel) [Nontrivial X] :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔ (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ H.LY A 0 δ) := by
  have := T.nontrivial_Y
  exact ⟨LY_transfer_scale_inv_gen T, LY_transfer_scale_inv_gen T.symm⟩

end TimeChange

end LiYau
