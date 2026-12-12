import LiYau.IntervalTrace

/-! # Zero boundary values after inner exhaustion -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {t : ℝ} {x y : X}

lemma killed_boundary_estimate (ho : IsOpen U) (ht : 0 < t) (x : X) (hy : y ∉ closure U) :
    ∀ᵐ z ∂volume, killed U t x z ^ 2 ≤ dist y z * (kernel t x x / t) := by
  obtain ⟨a,ha,b⟩ := (killed_subHeat ho).row_form ht x
  obtain ⟨f,c,hf,d⟩ := form_oscillation a
  have e := hf.symm.trans ha
  have h : f =ᵐ[volume.restrict (closure U)ᶜ] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae e,ae_restrict_mem isClosed_closure.measurableSet.compl]
      with z ez hz
    exact ez.trans (killed_zero _ (fun l => hz (subset_closure l.symm.1)))
  have k : EqOn f (fun _ => 0) (closure U)ᶜ :=
    Measure.eqOn_of_ae_eq h c.continuousOn continuousOn_const
      (by rw [isClosed_closure.isOpen_compl.interior_eq]; exact subset_closure)
  filter_upwards [e] with z ez
  have m := d y z
  rw [k hy,sub_zero,ez] at m
  exact m.trans (mul_le_mul_of_nonneg_left b dist_nonneg)

theorem part_boundary_estimate (ht : 0 < t) (x : X) (hy : y ∉ U) :
    ∀ᵐ z ∂volume, partKernel U t x z ^ 2 ≤ dist y z * (kernel t x x / t) := by
  let c := innerCover U
  have h (n : ℕ) : y ∉ closure (c.patch n) := fun h => hy (interior_subset (c.inside n h))
  filter_upwards [ae_all_iff.mpr (fun n => killed_boundary_estimate (c.opened n) ht x (h n))]
    with z hz
  exact le_of_tendsto' ((c.limit ht x z).pow 2) hz

/-- On the interval, the continuous form representative is the one on
which the zero trace condition must be imposed, even on a null complement. -/
def ZeroTrace (U : Set X) (a : F) : Prop :=
  ∃ f : X → ℝ, Continuous f ∧ ⇑(form.j a) =ᵐ[volume] f ∧ ∀ y ∉ U, f y = 0

theorem part_row_trace (ho : IsOpen U) (ht : 0 < t) (x : X) :
    ∃ a : F, ⇑(form.j a) =ᵐ[volume] partKernel U t x ∧
      form.energy a a ≤ kernel t x x / t ∧ ZeroTrace U a := by
  obtain ⟨a,e,b⟩ := (part_subHeat ho).row_form ht x
  obtain ⟨f,c,hf,_⟩ := form_oscillation a
  refine ⟨a,e,b,f,c,hf,fun y hy => ?_⟩
  let g := fun z => dist y z * (kernel t x x / t)
  have cg : Continuous g := by unfold g; fun_prop
  have h : (fun z => min (f z ^ 2) (g z)) =ᵐ[volume.restrict univ] (fun z => f z ^ 2) := by
    rw [Measure.restrict_univ]
    filter_upwards [hf.symm.trans e,part_boundary_estimate ht x hy] with z l m
    rw [l,min_eq_left m]
  have k := Measure.eqOn_of_ae_eq h (((c.pow 2).min cg).continuousOn)
    (c.pow 2).continuousOn (by simp)
  have l : f y ^ 2 ≤ g y := min_eq_left_iff.mp (k (mem_univ y))
  simp [g] at l
  nlinarith

theorem endpoint_part_trace (ht : 0 < t) (x : X) :
    ∃ g : X → ℝ, Continuous g ∧ g 0 = 0 ∧
      g =ᵐ[volume] partKernel (Metric.ball (1:X) 1) t x := by
  obtain ⟨_,e,_,g,c,h,z⟩ := part_row_trace (U := Metric.ball (1:X) 1) Metric.isOpen_ball ht x
  exact ⟨g,c,z 0 (by simp [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]),h.symm.trans e⟩

end LiYau.Interval
