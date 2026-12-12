import LiYau.IntervalPartContinuous

/-! # Pointwise coercivity and uniqueness on every proper relative open set -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {a b : F}

lemma test_zeroTrace (h : form.Test U a) : ZeroTrace U a := by
  obtain ⟨K,hk,hs,hz⟩ := h
  obtain ⟨f,c,e,_⟩ := form_oscillation a
  have l : EqOn f (fun _ => 0) Kᶜ := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_ c.continuousOn continuousOn_const ?_
    · filter_upwards [ae_restrict_of_ae hz,ae_restrict_of_ae e,
        ae_restrict_mem hk.isClosed.measurableSet.compl] with x z i hx
      exact i.symm.trans (z hx)
    rw [hk.isClosed.isOpen_compl.interior_eq]; exact subset_closure
  exact ⟨f,c,e,fun y hy => l (show y ∈ Kᶜ from fun h => hy (hs h))⟩

lemma ZeroTrace.pointwise (z : ZeroTrace U a) (hp : U ≠ univ) :
    ∃ f : X → ℝ, Continuous f ∧ ⇑(form.j a) =ᵐ[volume] f ∧
      ∀ x, f x ^ 2 ≤ form.energy a a := by
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hp
  obtain ⟨g,cg,eg,gz⟩ := z
  obtain ⟨f,cf,ef,d⟩ := form_oscillation a
  have l : EqOn f g univ := Measure.eqOn_of_ae_eq (by simpa using ef.symm.trans eg)
    cf.continuousOn cg.continuousOn (by simp)
  refine ⟨f,cf,ef,fun x => ?_⟩
  have r := d y x
  rw [l (mem_univ y),gz y hy,sub_zero] at r
  have m : dist y x ≤ 1 := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_le]
    constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]
  exact r.trans (mul_le_of_le_one_left (by rw [energy_self]; positivity) m)

theorem ZeroTrace.coercive (z : ZeroTrace U a) (hp : U ≠ univ) :
    ‖form.j a‖^2 ≤ form.energy a a := by
  obtain ⟨f,_,e,d⟩ := z.pointwise hp
  rw [norm_sq]
  refine le_trans (integral_mono_ae (Lp.memLp _).integrable_sq
    (integrable_const (form.energy a a)) ?_) (by simp)
  filter_upwards [e] with x h
  rw [h]
  exact d x

theorem part_inverse_unique (hp : U ≠ univ) (z : ZeroTrace U a) (p : ZeroTrace U b)
    (h : ∀ φ : F, ZeroTrace U φ → form.energy a φ = form.energy b φ) : a = b := by
  have t := (z.sub p).coercive hp
  have e := h (a-b) (z.sub p)
  rw [energy_eq,energy_eq,map_sub] at e
  rw [energy_eq,map_sub,map_sub,inner_sub_left,e,sub_self] at t
  have w : form.j a - form.j b = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (form.j a - form.j b)])
  exact injective (sub_eq_zero.mp w)

end LiYau.Interval
