import LiYau.Book.Geometry

/-! # Reflection preserves volume and exchanges the two half-spaces -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}

def reflection (d : ℕ) : Flat d ≃ₗᵢ[ℝ] Flat d where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  map_add' u v := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (show -(u.snd+v.snd) = -u.snd + -v.snd by ring)
  map_smul' c u := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (show -(c*u.snd) = c*(-u.snd) by ring)
  norm_map' u := by
    have e : mirror (0 : Flat d) = 0 := mirror_fixed rfl
    simpa [e] using mirror_isometry.dist_eq u (0 : Flat d)

theorem mirror_preserves : MeasurePreserving (mirror (d := d)) volume volume :=
  (reflection d).measurePreserving

abbrev half (d : ℕ) := volume.restrict (upper d)

theorem ae_spine (d : ℕ) : ∀ᵐ u : Flat d, u.snd ≠ 0 := by
  apply (WithLp.volume_preserving_ofLp (Base d) ℝ).quasiMeasurePreserving.ae
    (p := fun y => y.2 ≠ 0)
  rw [Measure.volume_eq_prod]
  rw [ae_iff,show {y : Page d | ¬y.2 ≠ 0} = univ ×ˢ ({0} : Set ℝ) by ext; simp,
    Measure.prod_prod,measure_singleton,mul_zero]

theorem split_volume (d : ℕ) :
    (volume : Measure (Flat d)) = half d + (half d).map mirror := by
  have e : (half d).map mirror = volume.restrict (upper d)ᶜ := by
    ext S hS
    rw [Measure.map_apply mirror_preserves.measurable hS,half,
      Measure.restrict_apply (mirror_preserves.measurable hS),Measure.restrict_apply hS]
    conv_rhs => rw [← (mirror_preserves (d := d)).map_eq]
    rw [Measure.map_apply mirror_preserves.measurable (hS.inter (upper_open d).measurableSet.compl)]
    apply measure_congr
    filter_upwards [ae_spine d] with u hu
    simp [upper,lt_iff_le_and_ne,hu,Ne.symm hu]
  rw [e,half,Measure.restrict_add_restrict_compl (upper_open d).measurableSet]

end
end LiYau.Book
