import LiYau.IntervalPartInverse
import LiYau.IntervalPartCoercive
import LiYau.IntervalLocalPoisson

/-! # The Green potential on proper open sets solves the local Poisson equation -/

open MeasureTheory Set Metric
namespace LiYau.Interval
variable {U : Set X} {M t θ : ℝ} {g : X → ℝ}

theorem part_full (ht : 0 < t) (x y : X) : partKernel univ t x y = kernel t x y := by
  apply le_antisymm (part_le isOpen_univ ht x y)
  rw [← killed_full isOpen_univ isPreconnected_univ (ae_of_all _ fun _ => trivial)
    ht (mem_univ x) (mem_univ y)]
  exact killed_le_part isOpen_univ (subset_univ _) ht x y isOpen_univ

lemma proper_of_part_decay (ht : 0 < t) (hθ : θ < 1)
    (h : ∀ w ∈ U, ∫ y in U, partKernel U t w y ≤ θ) : U ≠ univ := by
  rintro rfl
  have l := h 0 trivial
  simp_rw [part_full ht,setIntegral_univ,kernel_mass ht] at l
  exact hθ.not_ge l

lemma part_inverse_local {u : H} {a : F}
    (l : ∀ φ : F, ZeroTrace U φ → form.energy a φ = inner ℝ u (form.j φ)) :
    LocalPoisson U a (-u) := by
  intro φ h
  rw [l φ (test_zeroTrace h),← H_pair,inner_neg_left,neg_add_cancel]

theorem partGreen_local (ho : IsOpen U) (hp : U ≠ univ) (m : Measurable g)
    (b : ∀ y ∈ U, |g y| ≤ M) :
    ∃ (a : F) (u : H), ⇑(form.j a) =ᵐ[volume] (fun w => ∫ y in U, partGreen U w y * g y) ∧
      ⇑u =ᵐ[volume] U.indicator g ∧ ZeroTrace U a ∧ LocalPoisson U a (-u) := by
  have i := m.indicator ho.measurableSet
  have d (y : X) : |U.indicator g y| ≤ |M| := by
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      exact (b y hy).trans (le_abs_self _)
    simp [hy]
  have k : MemLp (U.indicator g) 2 volume :=
    MemLp.of_bound i.aestronglyMeasurable |M| (ae_of_all _ d)
  have p : Supported U (k.toLp _) := by
    filter_upwards [k.coeFn_toLp] with y e hy
    rw [e,indicator_of_notMem hy]
  obtain ⟨a,e,z,l⟩ := partPotential_inverse ho hp i d p k.coeFn_toLp
  refine ⟨a,_,?_,k.coeFn_toLp,z,part_inverse_local l⟩
  filter_upwards [e] with w ew
  rw [ew,partPotential,← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases h : y ∈ U <;> simp [h]

end LiYau.Interval
