import LiYau.TransportChart

/-! # Integral comparisons for local diffeomorphisms -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm.Transport
noncomputable section
variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {x : E} {s : P} {F : P × E → E}
  {U W : Set E}
local notation "J" => 𝓘(ℝ,E)
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
theorem rectangle {a : P × E → Prop} (h : ∀ᶠ z in 𝓝 (s,x), a z) :
    ∃ U ∈ 𝓝 s, ∃ W ∈ 𝓝 x, IsCompact U ∧ IsCompact W ∧ ∀ u ∈ U, ∀ w ∈ W, a (u,w) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U,l,W,j,t⟩ := mem_prod_iff.mp h
  obtain ⟨r,m,i⟩ := Metric.mem_nhds_iff.mp l
  obtain ⟨s₁,n,k⟩ := Metric.mem_nhds_iff.mp j
  obtain ⟨v,p,q⟩ := exists_between m
  obtain ⟨w,a,b⟩ := exists_between n
  exact ⟨_,closedBall_mem_nhds _ p,_,closedBall_mem_nhds _ a,isCompact_closedBall _ _,
    isCompact_closedBall _ _,fun _ e _ f => t ⟨i (closedBall_subset_ball q e),
      k (closedBall_subset_ball b f)⟩⟩

theorem upper {g : E → E} {C : ℝ} (k : IsCompact W)
    (c : ∀ y ∈ W, ContDiffAt ℝ ∞ g y)
    (i : InjOn g W) (u : ∀ y ∈ W, |(fderiv ℝ g y).det| ≤ C)
    {f : E → ℝ} (d : ContinuousOn f (g '' W)) (p : ∀ x, 0 ≤ f x) :
    (∫ x in g '' W, f x ∂ν) ≤ C * ∫ x in W, f (g x) ∂ν := by
  have a : ContinuousOn (f ∘ g) W :=
    d.comp (fun y j => (c y j).continuousAt.continuousWithinAt) (mapsTo_image _ _)
  have b : ContinuousOn (fun y => |(fderiv ℝ g y).det|) W := fun y j =>
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      ((c y j).continuousAt_fderiv (by simp))).abs).continuousWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul ν k.measurableSet
    (f' := fderiv ℝ g) (fun y j => ((c y j).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) i,← integral_const_mul]
  exact setIntegral_mono_on ((b.mul a).integrableOn_compact k)
    ((a.integrableOn_compact k).const_mul _) k.measurableSet
    (fun y j => mul_le_mul_of_nonneg_right (u y j) (p _))


theorem lower {g : E → E} {C : ℝ} (k : IsCompact W)
    (c : ∀ y ∈ W, ContDiffAt ℝ ∞ g y)
    (i : InjOn g W) (u : ∀ y ∈ W, C ≤ |(fderiv ℝ g y).det|)
    {f : E → ℝ} (d : ContinuousOn f (g '' W)) (p : ∀ x, 0 ≤ f x) :
    C * (∫ x in W, f (g x) ∂ν) ≤ ∫ x in g '' W, f x ∂ν := by
  have a : ContinuousOn (f ∘ g) W :=
    d.comp (fun y j => (c y j).continuousAt.continuousWithinAt) (mapsTo_image _ _)
  have b : ContinuousOn (fun y => |(fderiv ℝ g y).det|) W := fun y j =>
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      ((c y j).continuousAt_fderiv (by simp))).abs).continuousWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul ν k.measurableSet
    (f' := fderiv ℝ g) (fun y j => ((c y j).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) i,← integral_const_mul]
  exact setIntegral_mono_on ((a.integrableOn_compact k).const_mul _)
    ((b.mul a).integrableOn_compact k) k.measurableSet
    (fun y j => mul_le_mul_of_nonneg_right (u y j) (p _))


theorem push (c : ∀ᶠ z in 𝓝 (s,x), ContDiffAt ℝ ∞ F z)
    (b : (part F (s,x)).IsInvertible) (k : IsCompact U) (l : U ∈ 𝓝 (F (s,x))) :
    ∃ S ∈ 𝓝 s, ∃ W ∈ 𝓝 x, IsCompact W ∧ ∃ C : ℝ, 0 < C ∧
      ∀ a ∈ S, (∀ y ∈ W, ContDiffAt ℝ ∞ F (a,y) ∧ F (a,y) ∈ U) ∧
      ∀ f : E → ℝ, ContinuousOn f U → (∀ y, 0 ≤ f y) →
        (∫ y in W, f (F (a,y)) ∂ν) ≤ C * ∫ z in U, f z ∂ν := by
  obtain ⟨O,e,i⟩ := fiber_inj c.self_of_nhds b
  let d := |(part F (s,x)).det| / 2
  have p := nonsingular.mp b
  have q : 0 < d := half_pos p
  have r : ∀ᶠ z in 𝓝 (s,x), d < |(part F z).det| :=
    (part_cont c.self_of_nhds).eventually (lt_mem_nhds (half_lt_self p))
  obtain ⟨S,j,W,m,_,n,t⟩ := rectangle
    ((c.and (c.self_of_nhds.continuousAt.eventually l)).and (r.and (eventually_mem_set.mpr e)))
  refine ⟨S,j,W,m,n,d⁻¹,by positivity,fun a u => ⟨fun y h => (t a u y h).1,?_⟩⟩
  intro f h v
  let g := fun y => F (a,y)
  have f₁ (y) (j : y ∈ W) : ContDiffAt ℝ ∞ g y :=
    (t a u y j).1.1.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have f₂ : InjOn g W := by
    intro y hy z hz w
    exact congrArg Prod.snd (i (t a u y hy).2.2 (t a u z hz).2.2 (Prod.ext rfl w))
  have f₃ : g '' W ⊆ U := image_subset_iff.mpr (fun y hy => (t a u y hy).1.2)
  rw [← div_eq_inv_mul,le_div_iff₀ q,mul_comm]
  apply le_trans _ (setIntegral_mono_set (h.integrableOn_compact k)
    (ae_of_all _ v) (Eventually.of_forall f₃))
  apply lower ν n f₁ f₂ _ (h.mono f₃) v
  intro y j
  have a₁ : fderiv ℝ g y = part F (a,y) := (part_spec (t a u y j).1.1).fderiv
  rw [a₁]
  exact (t a u y j).2.1.le

end
end LiYau.VectorForm.Transport
