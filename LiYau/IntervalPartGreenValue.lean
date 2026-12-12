import LiYau.IntervalPartGreenL2

/-! # The Green integral is the continuous zero-trace version of the inverse -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {a : H} {t : ℝ}

theorem partResolvent_tail (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a)
    (ht : 0 < t) (x : X) :
    act (partKernel U t) (partResolvent ho a) x =
      ∫ r in Ioi t, act (partKernel U r) a x := by
  rw [← part_row_pair ho ht,partResolvent,← integral_inner (part_integrable ho hp ha)
    (partRow ho ht x),← shift_tail t (fun r => act (partKernel U r) a x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [← (part_subHeat ho).op_symm (le_of_lt hr),part_row_shift ho ht hr,part_row_pair,add_comm]

theorem partPotential_value (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a)
    {f : X → ℝ} (c : Continuous f) (e : ⇑(partResolvent ho a) =ᵐ[volume] f)
    (z : ∀ x ∉ U, f x = 0) : partPotential U a = f := by
  funext x
  by_cases hx : x ∈ U
  · let r := fun n : ℕ => (1:ℝ)/2^n
    have d : Tendsto r atTop (𝓝[>] 0) := dyadic_limit zero_lt_one
    have l : (⋃ n, Ioi (r n)) = Ioi 0 := by
      ext t
      rw [mem_iUnion]
      constructor
      · rintro ⟨n,h⟩
        exact lt_trans (show 0 < r n by unfold r; positivity) h
      intro i
      exact ((tendsto_nhdsWithin_iff.mp d).1.eventually (gt_mem_nhds (show 0 < t from i))).exists
    have k : Monotone (fun n => Ioi (r n)) := by
      intro n m h
      exact Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h))
    have i := part_row_integrable ho hp ha x
    rw [← l] at i
    have j := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioi) k i
    rw [l] at j
    rw [partPotential_L2_time ho hp ha x]
    apply tendsto_nhds_unique_of_eventuallyEq j ((part_initial ho hx c).comp d)
    apply Eventually.of_forall
    intro n
    exact (partResolvent_tail ho hp ha (show 0 < r n by unfold r; positivity) x).symm.trans
      (congrFun (act_congr e _) x)
  rw [z x hx,partPotential]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro y
  simp [partGreen_zero (show ¬ linked U x y from fun h => hx h.1)]

theorem partGreen_L2 (ho : IsOpen U) (hp : U ≠ univ) (ha : Supported U a) :
    Continuous (partPotential U a) ∧ (∀ x ∉ U, partPotential U a x = 0) ∧
    (∀ x, |partPotential U a x| ≤ ‖a‖) ∧
    ∃ w : F, ⇑(form.j w) =ᵐ[volume] partPotential U a ∧ ZeroTrace U w ∧
      ∀ φ : F, ZeroTrace U φ → form.energy w φ = inner ℝ a (form.j φ) := by
  obtain ⟨w,e,k,l⟩ := partResolvent_inverse ho hp ha
  obtain ⟨f,c,j,z⟩ := k
  have p := j
  rw [e] at p
  rw [partPotential_value ho hp ha c p z]
  refine ⟨c,z,?_,w,j,⟨f,c,j,z⟩,l⟩
  have b : form.energy w w ≤ ‖a‖^2 := by
    rw [l w ⟨f,c,j,z⟩,e,sq]
    exact (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_left (partResolvent_norm ho hp ha) (norm_nonneg _)))
  obtain ⟨g,d,h,m⟩ := ZeroTrace.pointwise (a := w) ⟨f,c,j,z⟩ hp
  have i : EqOn f g univ := Measure.eqOn_of_ae_eq (by simpa using j.symm.trans h)
    c.continuousOn d.continuousOn (by simp)
  intro x
  rw [i (mem_univ x),← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
  exact (m x).trans b

end LiYau.Interval
