import LiYau.BookWeakTrace

/-! # Joining two Sobolev pages with a common L² trace -/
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

theorem splice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Flat d → E} (a : MemLp f 2 (half d)) (b : MemLp g 2 (half d)) :
    ∃ h : Flat d → E, MemLp h 2 volume ∧ h =ᵐ[half d] f ∧ (h ∘ mirror) =ᵐ[half d] g := by
  classical
  let h := (upper d).piecewise (⇑(a.toLp f)) (⇑(b.toLp g) ∘ mirror)
  have m : StronglyMeasurable h := (Lp.stronglyMeasurable _).piecewise
    (upper_open d).measurableSet ((Lp.stronglyMeasurable _).comp_measurable mirror_preserves.measurable)
  have l : h =ᵐ[half d] f := by
    filter_upwards [ae_restrict_mem (upper_open d).measurableSet,a.coeFn_toLp] with z i e
    simpa [h,i] using e
  have r : h ∘ mirror =ᵐ[half d] g := by
    filter_upwards [ae_restrict_mem (upper_open d).measurableSet,b.coeFn_toLp] with z i e
    have j : mirror z ∉ upper d := not_lt.mpr (neg_nonpos.mpr (show 0 < z.snd from i).le)
    simp [h,j,e]
  refine ⟨h,?_,l,r⟩
  rw [split_volume]
  exact (a.ae_eq l.symm).add_measure
    ((memLp_map_measure_iff m.aestronglyMeasurable mirror_preserves.measurable.aemeasurable).mpr
      (b.ae_eq r.symm))

theorem mirror_inner_val (u v : Flat d) :
    inner ℝ (mirror u) v = inner ℝ u (mirror v) := by
  have b := (reflection d).inner_map_map u (mirror v)
  change inner ℝ (mirror u) (mirror (mirror v)) = _ at b
  rwa [mirror_mirror] at b

theorem deriv_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (L : E ≃ₗᵢ[ℝ] E) (x v : E) (c : DifferentiableAt ℝ f (L x)) :
    fderiv ℝ (f ∘ L) x v = fderiv ℝ f (L x) (L v) := by
  have b := c.hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [b.fderiv]; rfl

theorem flip_deriv (p : ContDiff ℝ ∞ φ) (x v : Flat d) :
    fderiv ℝ (φ ∘ mirror) x (-(mirror v)) = fderiv ℝ φ (mirror x) (-v) := by
  have b := deriv_isometry (f := φ) (reflection d) x (-mirror v) (p.differentiable (by simp) _)
  rw [map_neg (reflection d)] at b
  refine b.trans ?_
  change fderiv ℝ φ (mirror x) (-mirror (mirror v)) = _
  rw [mirror_mirror]


theorem full_test (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (v : Flat d) :
    MemLp (fun u => fderiv ℝ φ u v) 2 volume := by
  apply ((c.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro u hu
  by_contra e
  exact hu (by simp [fderiv_of_notMem_tsupport ℝ e])

theorem reflected_mem {μ : Measure (Flat d)} (h : MemLp D₀ 2 μ) :
    MemLp (mirror ∘ D₀) 2 μ := by
  refine h.mono (mirror_isometry.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
  filter_upwards with x
  exact ((reflection d).norm_map _).le

theorem flip_test (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    ContDiff ℝ ∞ (φ ∘ mirror) ∧ HasCompactSupport (φ ∘ mirror) :=
  ⟨c.comp (reflection d).toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    k.comp_homeomorph (reflection d).toHomeomorph⟩


theorem HasTrace.join {F' : Flat d → ℝ} {D' : Flat d → Flat d}
    (h : HasTrace F D₀ T) (j : HasTrace F' D' T) :
    ∃ (u : Flat d → ℝ) (P : Flat d → Flat d), MemLp u 2 volume ∧ MemLp P 2 volume ∧
      Sobolev.WeakGradient u P ∧ u =ᵐ[half d] F ∧ P =ᵐ[half d] D₀ ∧
      u ∘ mirror =ᵐ[half d] F' ∧ P ∘ mirror =ᵐ[half d] mirror ∘ D' := by
  obtain ⟨u,a,l,r⟩ := splice h.value j.value
  obtain ⟨P,b,m,s⟩ := splice h.gradient (reflected_mem j.gradient)
  refine ⟨u,P,a,b,?_,l,m,r,s⟩
  intro φ c k v
  obtain ⟨c',k'⟩ := flip_test c k
  rw [halves (F := fun x => φ x * inner ℝ (P x) v) ((show MemLp φ 2 volume from c.continuous.memLp_of_hasCompactSupport k).integrable_mul
    (b.inner_const (𝕜 := ℝ) v)),halves (F := fun x => fderiv ℝ φ x (-v) * u x) ((full_test c k (-v)).integrable_mul a)]
  have g : (∫ x, φ x * inner ℝ (P x) v ∂half d) =
      (∫ x, fderiv ℝ φ x (-v) * u x ∂half d) - v.snd * ∫ z, φ (edge z) * T z := by
    refine Eq.trans (integral_congr_ae ?_) ((h.parts φ c k v).trans ?_)
    · filter_upwards [m] with x e
      rw [e]
    congr 1
    apply integral_congr_ae
    filter_upwards [l] with x e
    rw [e]
  have g' : (∫ x, φ (mirror x) * inner ℝ (P (mirror x)) v ∂half d) =
      (∫ x, fderiv ℝ φ (mirror x) (-v) * u (mirror x) ∂half d) -
        (-v.snd) * ∫ z, φ (edge z) * T z := by
    refine Eq.trans (integral_congr_ae ?_) ((j.parts _ c' k' (mirror v)).trans ?_)
    · filter_upwards [s] with x e
      simp only [Function.comp_apply] at e ⊢
      rw [e,mirror_inner_val]
    congr 1
    · apply integral_congr_ae
      filter_upwards [r] with x e
      rw [flip_deriv c,← e]; rfl
  rw [g,g']
  ring

end
end LiYau.Book
