import LiYau.IntervalPart

/-! # Uniform first-order conservation away from the boundary -/

open Real MeasureTheory Set Metric Filter Topology
namespace LiYau.Interval

variable {U K : Set X} {t ε : ℝ} {x : X}

lemma part_mass_int (ho : IsOpen U) (ht : 0 < t) (x : X) :
    Integrable (partKernel U t x) volume := by
  simpa only [mul_one] using (part_good ho ht).applied (integrable_const (1:ℝ)) x

lemma part_interior_local (ho : IsOpen U) (hx : x ∈ U) (he : 0 < ε) :
    ∃ V ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ V,
      1 - (∫ y, partKernel U t z y) ≤ t * ε := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let V := ball x (r/2)
  have hv : IsOpen V := isOpen_ball
  have hs : closure V ⊆ ball x r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  obtain ⟨χ,⟨c,g,cg,p⟩,s,e,b⟩ := core_cutoff isOpen_ball hs
  have z : EqOn g (fun _ => 0) V :=
    Measure.eqOn_of_ae_eq (p.locality hv e) cg.continuousOn continuousOn_const
      (by rw [hv.interior_eq]; exact subset_closure)
  refine ⟨V,ball_mem_nhds x (half_pos hr),?_⟩
  filter_upwards [killed_generator isOpen_ball (ball_preconnected x r) s p c cg he,
    self_mem_nhdsWithin] with t d ht w hw
  have hp : 0 < t := ht
  have l := d w
  rw [e w hw,z hw,sub_zero,abs_le,le_div_iff₀ hp] at l
  have k : act (killed (ball x r) t) χ w ≤ ∫ y, partKernel U t w y := by
    refine integral_mono ((killed_good isOpen_ball hp).applied
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) w)
      (part_mass_int ho hp w) (fun y => ?_)
    exact (mul_le_of_le_one_right (killed_nonneg _ _ _ _) (b y).2).trans
      (killed_le_part isOpen_ball (closure_ball_subset_closedBall.trans hb) hp w y ho)
  linarith [l.1]

/-- On every compact subset the lost mass is uniformly o(t). -/
theorem part_interior_mass (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ K, 1 - (∫ y, partKernel U t z y) ≤ t * ε := by
  apply hk.induction_on (p := fun S => ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S,
    1 - (∫ y, partKernel U t z y) ≤ t * ε)
  · simp
  · intro S T h e
    exact e.mono fun _ l _ i => l _ (h i)
  · intro S T a b
    filter_upwards [a,b] with _ i j z hz
    exact hz.elim (i z) (j z)
  intro x hx
  obtain ⟨V,hv,b⟩ := part_interior_local ho (hs hx) he
  exact ⟨V,mem_nhdsWithin_of_mem_nhds hv,b⟩

end LiYau.Interval
