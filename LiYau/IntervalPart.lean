import LiYau.IntervalExhaustion

/-! # Semigroup and comparison laws for the inner exhaustion kernel -/

open MeasureTheory Set Function Filter Topology
namespace LiYau.Interval

variable {U V : Set X} {s t : ℝ} {x y : X}

theorem part_joint (U : Set X) :
    Measurable (fun p : ℝ × X × X => partKernel U p.1 p.2.1 p.2.2) :=
  Measurable.iSup fun n => killed_joint ((innerCover U).patch n)

theorem part_nonneg (U : Set X) (t : ℝ) (x y : X) : 0 ≤ partKernel U t x y := by
  by_cases ht : 0 < t
  · exact ge_of_tendsto' ((innerCover U).limit ht x y) fun n => killed_nonneg _ _ _ _
  simp [partKernel,killed,ht]

theorem part_symm (U : Set X) (t : ℝ) (x y : X) :
    partKernel U t x y = partKernel U t y x := by
  unfold partKernel
  exact iSup_congr fun n => killed_symm _ _ _ _

theorem part_le_killed (ho : IsOpen U) (ht : 0 < t) (x y : X) :
    partKernel U t x y ≤ killed U t x y := by
  let c := innerCover U
  exact le_of_tendsto' (c.limit ht x y) fun n => killed_mono (c.opened n) ho
    (subset_closure.trans ((c.inside n).trans interior_subset)) ht x y

theorem part_le (ho : IsOpen U) (ht : 0 < t) (x y : X) :
    partKernel U t x y ≤ kernel t x y :=
  (part_le_killed ho ht x y).trans (killed_le ho ht x y)

theorem part_mono (hv : IsOpen V) (hs : U ⊆ V) (ht : 0 < t) (x y : X) :
    partKernel U t x y ≤ partKernel V t x y := by
  let c := innerCover U
  exact le_of_tendsto' (c.limit ht x y) fun n => killed_le_part (c.opened n)
    ((c.inside n).trans (interior_subset.trans hs)) ht x y hv

theorem part_zero (t : ℝ) (h : ¬ linked U x y) : partKernel U t x y = 0 := by
  have z (n : ℕ) : ¬ linked ((innerCover U).patch n) x y := by
    have s := subset_closure.trans (((innerCover U).inside n).trans interior_subset)
    exact fun e => h ⟨s e.1,connectedComponentIn_mono x s e.2⟩
  simp only [partKernel,fun n => killed_zero t (z n),ciSup_const]

lemma part_good (ho : IsOpen U) (ht : 0 < t) :
    KernelBound (partKernel U t) (∑' i, timeBound 0 t i) :=
  ⟨(part_joint U).comp (f := fun p : X × X => (t,p)) (by fun_prop),
    part_nonneg U t,fun x y => (part_le ho ht x y).trans ((kernel_good ht).le x y)⟩

theorem part_semigroup (_ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    partKernel U (s+t) x y = ∫ z, partKernel U s x z * partKernel U t z y := by
  let c := innerCover U
  have h := c.limit (add_pos hs ht) x y
  have e (n : ℕ) := killed_semigroup (c.opened n) hs ht x y
  change Tendsto _ _ (𝓝 (partKernel U (s+t) x y)) at h
  simp_rw [e] at h
  apply tendsto_nhds_unique h
  exact tendsto_integral_of_dominated_convergence
    (fun _ => (∑' i, timeBound 0 s i) * (∑' i, timeBound 0 t i))
    (fun n => ((killed_good (c.opened n) hs).int (killed_good (c.opened n) ht) x y).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ ((killed_good (c.opened n) hs).prod
      (killed_good (c.opened n) ht) x y))
    (ae_of_all _ fun z => (c.limit hs x z).mul (c.limit ht z y))

theorem part_ck (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    ENNReal.ofReal (partKernel U (s+t) x y) =
      ∫⁻ z in U, ENNReal.ofReal (partKernel U s x z) * ENNReal.ofReal (partKernel U t z y) := by
  rw [part_semigroup ho hs ht,ofReal_integral_eq_lintegral_ofReal
    ((part_good ho hs).int (part_good ho ht) x y)
    (ae_of_all _ fun z => mul_nonneg (part_nonneg _ _ _ _) (part_nonneg _ _ _ _)),
    ← lintegral_indicator ho.measurableSet]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz]
    exact ENNReal.ofReal_mul (part_nonneg U s x z)
  simp [hz,part_zero t (show ¬ linked U z y from fun e => hz e.1)]

lemma part_action_limit (ho : IsOpen U) (c : InnerCover U) (ht : 0 < t)
    {f : X → ℝ} (i : Integrable f volume) (x : X) :
    Tendsto (fun n => act (killed (c.patch n) t) f x) atTop (𝓝 (act (partKernel U t) f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => (∑' j, timeBound 0 t j) * ‖f y‖)
    (fun n => ((killed_good (c.opened n) ht).applied i x).aestronglyMeasurable)
    (i.norm.const_mul _) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => (part_limit ho c ht x y).mul_const _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((killed_good (c.opened n) ht).norm_le x y) (norm_nonneg _)

end LiYau.Interval
