import LiYau.FormWeak

/-! # The localized time derivative following Definition `def:weak-solution` -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [TopologicalSpace X] {u : ℝ → X → ℝ} {J I : Set ℝ} {O U : Set X}

/-- A bounded form multiplier supported in the patch localizes the solution
to an L² path with L² dual-valued distributional derivative. For bounded
Lipschitz cutoffs the multiplier is provided by `Compatible.multiplier`. -/
theorem Weak.cutoff_derivative (hw : D.Weak I U u)
    (hj : IsCompact J) (hi : OrdConnected J) (hji : J ⊆ I)
    (ho : IsOpen O) (hk : IsCompact (closure O)) (hs : closure O ⊆ U)
    {χ : X → ℝ} (hc : HasCompactSupport χ) (ht : tsupport χ ⊆ O)
    {L : F →L[ℝ] F} (hl : ∀ a, ∀ᵐ x ∂μ, D.j (L a) x = χ x * D.j a x) :
    ∃ (v : ℝ → F) (d : ℝ → F →L[ℝ] ℝ), MemLp v 2 volume ∧ MemLp d 2 volume ∧
      (∀ᵐ t ∂(volume : Measure ℝ), t ∈ J → ∀ᵐ x ∂μ, D.j (v t) x = χ x * u t x) ∧
      ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → tsupport ζ ⊆ interior J → ∀ φ : F,
        (∫ t, deriv ζ t * D.mass φ (v t)) = -(∫ t, ζ t * d t φ) := by
  obtain ⟨w, ⟨hm, he⟩, hq⟩ := hw.2 J hj hi hji O ho hk hs
  let B := -((D.energy.flip.comp L).flip)
  refine ⟨L ∘ w, B ∘ w, hm.continuousLinearMap_comp L, hm.continuousLinearMap_comp B, ?_, ?_⟩
  · filter_upwards [he] with t h ht'
    filter_upwards [h ht', hl (w t)] with x hx hx'
    rw [Function.comp_apply, hx']
    by_cases hxo : x ∈ O
    · rw [hx hxo]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hxo), zero_mul, zero_mul]
  intro ζ hζ hz φ
  have hp : D.Test O (L φ) := by
    refine ⟨tsupport χ, hc, ht, ?_⟩
    filter_upwards [hl φ] with x hx hn
    rw [hx, image_eq_zero_of_notMem_tsupport hn, zero_mul]
  have mass_mul (a : F) : D.mass φ (L a) = D.mass (L φ) a := by
    rw [D.mass_eq, D.mass_eq]
    apply integral_congr_ae
    filter_upwards [hl a, hl φ] with x hx hy
    rw [hx, hy]
    ring
  have hB (a : F) : B a φ = -D.energy a (L φ) := rfl
  simp only [Function.comp_apply, mass_mul, hB, mul_neg, integral_neg, neg_neg]
  exact hq ζ hζ hz _ hp

end LiYau.FormData
