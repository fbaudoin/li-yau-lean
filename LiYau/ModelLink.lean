import LiYau.ModelLocal
import LiYau.FormLocalConverse
import LiYau.FormCharacterization

/-! # The Dirac heat kernel with genuinely local regular solutions -/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace LiYau.Model

theorem regular_one (s : ℝ) (o : Unit) (r : ℝ) (v vt : ℝ → Unit → ℝ)
    (hr : 0 < r) (h : localClass.Sol (cyl s o r) v vt) :
    ∃ I U, IsOpen I ∧ IsOpen U ∧ cyl s o r ⊆ I ×ˢ U ∧ D1.RegularOn I U v vt := by
  cases o
  obtain ⟨I,hi,hs,he⟩ := LocalSol.interval h (show s-r^2 ≤ s by nlinarith)
    (fun t ht => ⟨ht,mem_closedBall_self hr.le⟩)
  let c := v (s-r^2) ()
  have ev (t : ℝ) (ht : t ∈ I) (x : Unit) : v t x = c := (he t ht).1
  refine ⟨I,univ,hi,isOpen_univ,fun q hq => ⟨hs hq.1,mem_univ _⟩,?_,?_,?_⟩
  · have hm : (I ×ˢ (univ : Set Unit)).indicator (fun q => v q.1 q.2) =
        (I ×ˢ univ).indicator (fun _ => c) :=
      indicator_congr fun q hq => ev _ hq.1 _
    exact (dirichlet_one.constant c hi.measurableSet MeasurableSet.univ).congr
      (by rw [hm]; exact measurable_const.indicator (hi.prod isOpen_univ).measurableSet)
      (ae_of_all _ fun q hq => (ev _ hq.1 _).symm)
  · let w : ℕ → ℝ → Unit → ℝ := fun k => if k = 0 then v else if k = 1 then vt else fun _ _ => 0
    have ew (k : ℕ) (t : ℝ) (ht : t ∈ I) (x : Unit) :
        w k t x = if k = 0 then c else 0 := by
      cases x
      unfold w
      split_ifs
      · exact ev t ht _
      · exact (he t ht).2
      · rfl
    refine ⟨w,rfl,rfl,fun k => ⟨continuousOn_const.congr
      (f := fun _ => if k = 0 then c else 0) (fun q hq => ew k _ hq.1 _),?_⟩⟩
    intro t ht x _
    rw [ew _ _ ht,ite_eq_right (Nat.succ_ne_zero _)]
    exact (hasDerivAt_const t _).congr_of_eventuallyEq
      ((hi.eventually_mem ht).mono fun a ha => ew k a ha x)
  · intro χ _ _ _ _
    exact ⟨fun _ => χ () * c,contDiff_const.contDiffOn,fun t ht => ae1.mpr (by simp [ev t ht])⟩

lemma phi_one (R : ℝ) : localClass.PHI R 1 := by
  rintro s ⟨⟩ r hr _ v vt h _ ⟨a,⟨⟩⟩ ⟨⟨ha,ha'⟩,_⟩ ⟨b,⟨⟩⟩ ⟨⟨hb,hb'⟩,_⟩
  obtain ⟨I,_,hs,he⟩ := LocalSol.interval h (show s-4*r^2 ≤ s by nlinarith)
    (fun t ht => ⟨ht,mem_closedBall_self (by positivity)⟩)
  change s-3*r^2 ≤ a at ha
  change a ≤ s-2*r^2 at ha'
  change s-r^2 ≤ b at hb
  change b ≤ s at hb'
  change v a () ≤ 1 * v b ()
  rw [one_mul,(he a (hs ⟨by nlinarith,by nlinarith⟩)).1,(he b (hs ⟨by nlinarith,hb'⟩)).1]

/-- Retain the original kernel and all its spatial and semigroup data. -/
noncomputable abbrev localKernel : LinkKernel Unit :=
  { M.toLinkKernel with
    S := localClass
    heat_sol := fun f hf h2 K hK => by
      obtain ⟨vt,hv⟩ := M.heat_sol f hf h2 K hK
      exact ⟨vt,local_of_global hv⟩
    kernel_sol := fun x K hK => local_of_global (M.kernel_sol x K hK)
    local_PHI := fun _ _ _ => ⟨1,1,one_pos,le_rfl,fun _ _ _ _ => phi_one _⟩ }

end LiYau.Model
