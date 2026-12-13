import LiYau.BookPageLimit

/-! # Continuous restrictions from a Euclidean chart to either side of the spine -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
variable {G : Point N d → Flat d} {F φ : Flat d → ℝ} {D₀ : Flat d → Flat d}
local notation "τ" => (volume : Measure (Flat d))
local notation "σ" => (volume : Measure (Base d))
variable {T : Base d → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem half_le (d : ℕ) : half d ≤ (1 : ℝ≥0∞) • (volume : Measure (Flat d)) := by
  rw [one_smul]
  exact Measure.restrict_le_self

def topHalf (d : ℕ) : Lp E 2 (volume : Measure (Flat d)) →L[ℝ] Lp E 2 (half d) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (half_le d)

def botHalf (d : ℕ) : Lp E 2 (volume : Measure (Flat d)) →L[ℝ] Lp E 2 (half d) :=
  (topHalf d).comp (Lp.compMeasurePreservingₗᵢ ℝ mirror mirror_preserves).toContinuousLinearMap

def botGrad (d : ℕ) : Lp (Flat d) 2 (volume : Measure (Flat d)) →L[ℝ] Lp (Flat d) 2 (half d) :=
  ((reflection d).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (half d)).comp (botHalf d)

theorem topHalf_ae {u : Flat d → E} {a : Lp E 2 τ} (h : ⇑a =ᵐ[τ] u) :
    ⇑(topHalf d a) =ᵐ[half d] u :=
  (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (half_le d) a).trans
    (ae_restrict_of_ae h)

theorem botHalf_ae {u : Flat d → E} {a : Lp E 2 τ} (h : ⇑a =ᵐ[τ] u) :
    ⇑(botHalf d a) =ᵐ[half d] u ∘ mirror :=
  topHalf_ae ((Lp.coeFn_compMeasurePreserving a mirror_preserves).trans
    (mirror_preserves.quasiMeasurePreserving.ae_eq_comp h))

theorem botGrad_ae {a : Lp (Flat d) 2 τ} (h : ⇑a =ᵐ[τ] D₀) :
    ⇑(botGrad d a) =ᵐ[half d] mirror ∘ D₀ ∘ mirror := by
  apply (ContinuousLinearMap.coeFn_compLpL
    (reflection d).toContinuousLinearEquiv.toContinuousLinearMap (botHalf d a)).trans
  filter_upwards [botHalf_ae h] with x e
  rw [e]; rfl


theorem grad_reflected (c : DifferentiableAt ℝ F (mirror v)) :
    gradient (F ∘ mirror) v = mirror (gradient F (mirror v)) := by
  have b : mirror (gradient (F ∘ mirror) v) = gradient F (mirror v) :=
    isometry_grad (F := F) (reflection d) (v := v) c
  rw [← b,mirror_mirror]

end
end LiYau.Book
