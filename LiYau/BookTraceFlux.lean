import LiYau.BookTraceSlice

/-! # The half-space flux integral for compact Lipschitz functions -/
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

theorem line_int (l : LipschitzWith K F) (k : HasCompactSupport F) (v : Flat d) :
    Integrable (fun x => inner ℝ (gradient F x) v) (half d) := by
  let S := tsupport F
  have a : MemLp (S.indicator (fun _ => (1:ℝ))) 2 (half d) :=
    memLp_indicator_const _ k.isCompact.measurableSet.nullMeasurableSet _
      (.inr k.isCompact.measure_lt_top.ne)
  apply (a.integrable_mul (((Euclidean.gradient_mem l k).restrict (upper d)).inner_const
    (𝕜 := ℝ) v)).congr
  filter_upwards with x
  by_cases e : x ∈ S
  · simp [e]
  simp [e,gradient,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport F from e)]

theorem line_volume (l : LipschitzWith K F) (k : HasCompactSupport F) (v : Flat d) :
    Integrable (fun x => lineDeriv ℝ F x v) (half d) :=
  (line_int l k v).congr (by
    filter_upwards [ae_restrict_of_ae l.ae_differentiableAt] with x a
    exact grad_line a v)

theorem ray_flux (l : LipschitzWith K F) (k : HasCompactSupport F) :
    (∫ x, lineDeriv ℝ F x (normal d) ∂half d) = -(∫ z, F (edge z)) := by
  have a := (half_prod d).integrable_comp_of_integrable (line_volume l k (normal d))
  rw [← (half_prod d).integral_comp (MeasurableEquiv.toLp 2 (Page d)).measurableEmbedding,
    integral_prod (fun z => lineDeriv ℝ F (toLp 2 z) (normal d)) a,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [normal_line]
  exact normal_integral (l.comp (ray_isometry z).lipschitzWith) (compact_slice (ray_isometry z) k)

theorem slice_flux (l : LipschitzWith K F) (k : HasCompactSupport F) (w : Base d) :
    (∫ x, lineDeriv ℝ F x (edge w) ∂half d) = 0 := by
  have a := (half_prod d).integrable_comp_of_integrable (line_volume l k (edge w))
  rw [← (half_prod d).integral_comp (MeasurableEquiv.toLp 2 (Page d)).measurableEmbedding,
    integral_prod_symm (fun z => lineDeriv ℝ F (toLp 2 z) (edge w)) a]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  simp only [parallel_line]
  exact parallel_integral (l.comp (slice_isometry t).lipschitzWith)
    (compact_slice (slice_isometry t) k) w


theorem line_flux (l : LipschitzWith K F) (k : HasCompactSupport F) (v : Flat d) :
    (∫ x, lineDeriv ℝ F x v ∂half d) = -v.snd * ∫ z, F (edge z) := by
  have b : v = edge v.fst + v.snd • normal d := by
    apply ofLp_injective
    simp [edge,normal]
    rfl
  have e : (fun x => lineDeriv ℝ F x v) =ᵐ[half d]
      fun x => lineDeriv ℝ F x (edge v.fst) + v.snd * lineDeriv ℝ F x (normal d) := by
    filter_upwards [ae_restrict_of_ae l.ae_differentiableAt] with x a
    simp only [a.lineDeriv_eq_fderiv]
    conv_lhs => rw [b,map_add,map_smul]
    rfl
  rw [integral_congr_ae e,integral_add (line_volume l k _) ((line_volume l k _).const_mul _),
    integral_const_mul,ray_flux l k,slice_flux l k]
  ring

end
end LiYau.Book
