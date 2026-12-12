import LiYau.IntervalPartGreenValue

/-! # Uniform estimates on truncated Green kernels -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {U : Set X} {t : ℝ}

noncomputable def greenTail (U : Set X) (t : ℝ) (x y : X) :=
  ∫ r in Ioi t, partKernel U r x y

lemma greenTail_eq (ho : IsOpen U) (hp : U ≠ univ) (ht : 0 < t) (x : X) :
    greenTail U t x = partPotential U (partRow ho ht x) := by
  funext y
  rw [partPotential_L2_time ho hp (partRow_supported ho ht x),greenTail,
    ← shift_tail t (fun r => partKernel U r x y)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [act_congr (partRow_ae ho ht x),part_symm U _ x y]
  exact (part_subHeat ho).pairing hr ht y x

lemma greenTail_time (ho : IsOpen U) (hp : U ≠ univ) (ht : 0 < t) (x y : X) :
    IntegrableOn (fun r => partKernel U (r+t) x y) (Ioi 0) volume := by
  apply (part_row_integrable ho hp (partRow_supported ho ht x) y).integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [act_congr (partRow_ae ho ht x),part_symm U _ x y]
  exact ((part_subHeat ho).pairing hr ht y x).symm

theorem greenTail_estimate (ho : IsOpen U) (hp : U ≠ univ) (ht : 0 < t) (x : X) :
    (∀ y, |greenTail U t x y| ≤ 1) ∧
    ∀ y z, (greenTail U t x z - greenTail U t x y)^2 ≤ dist y z := by
  rw [greenTail_eq ho hp ht]
  let R := partRow ho ht x
  let f := partPotential U R
  obtain ⟨c,_,_,w,j,k,l⟩ := partGreen_L2 ho hp (partRow_supported ho ht x)
  obtain ⟨g,d,e,r⟩ := k.pointwise hp
  have i : EqOn f g univ := Measure.eqOn_of_ae_eq (by simpa using j.symm.trans e)
    c.continuousOn d.continuousOn (by simp)
  let A := form.energy w w
  have h : 0 ≤ A := dirichlet.nonneg _
  have B (y : X) : |f y| ≤ √A := by
    rw [i (mem_univ y),← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (r y)
  have m : A ≤ 1 := by
    have q : A = act (partKernel U t) f x := by
      rw [show A = _ from l w k,part_row_pair,act_congr j]
    have b : A ≤ √A := q.le.trans ((le_abs_self _).trans
      ((part_good ho ht).contraction _ (part_mass_upper ho ht x) B))
    nlinarith [sq_sqrt h]
  refine ⟨fun y => (B y).trans (by simpa using sqrt_le_sqrt m),?_⟩
  obtain ⟨u,cu,p,a⟩ := form_oscillation w
  have E : EqOn f u univ := Measure.eqOn_of_ae_eq (by simpa using j.symm.trans p)
    c.continuousOn cu.continuousOn (by simp)
  intro y z
  change (f z - f y)^2 ≤ dist y z
  rw [E (mem_univ z),E (mem_univ y)]
  exact (a y z).trans (mul_le_of_le_one_right dist_nonneg m)

end LiYau.Interval
