import LiYau.IntervalEndpoint

/-! # Survival on open subsets compactly contained in the domain -/

open MeasureTheory Set Metric Filter Topology
open scoped Classical
namespace LiYau.Interval

variable {U V : Set X} {t : ℝ} {x y : X}

lemma survive_mono (hu : IsOpen U) (hv : IsOpen V) (hs : U ⊆ V) (ht : 0 < t)
    (n : ℕ) (x y : X) : survive U n t x y ≤ survive V n t x y := by
  induction n generalizing t x y with
  | zero =>
    by_cases h : linked U x y
    · have l : linked V x y := ⟨hs h.1,connectedComponentIn_mono x hs h.2⟩
      simp [survive,h,l]
    rw [survive_zero _ _ h]
    exact survive_nonneg _ _ ht _ _
  | succ n ih =>
    have h := half_pos ht
    rw [survive,survive]
    exact integral_mono (survive_product hu n h x y) (survive_product hv n h x y)
      (fun z => mul_le_mul (ih h x z) (ih h z y) (survive_nonneg _ _ h _ _)
        (survive_nonneg _ _ h _ _))

theorem killed_mono (hu : IsOpen U) (hv : IsOpen V) (hs : U ⊆ V) (ht : 0 < t)
    (x y : X) : killed U t x y ≤ killed V t x y :=
  le_of_tendsto_of_tendsto' (killed_limit hu ht x y) (killed_limit hv ht x y)
    (fun n => survive_mono hu hv hs ht n x y)

structure InnerCover (U : Set X) where
  patch : ℕ → Set X
  mono : Monotone patch
  opened : ∀ n, IsOpen (patch n)
  inside : ∀ n, closure (patch n) ⊆ U
  cover : U ⊆ ⋃ n, patch n

lemma InnerCover.eventually_inside (c : InnerCover U) (hk : IsCompact V) (hs : V ⊆ U) :
    ∀ᶠ n in atTop, V ⊆ c.patch n := by
  obtain ⟨n,hn⟩ := hk.elim_directed_cover _ c.opened (hs.trans c.cover) c.mono.directed_le
  exact (eventually_ge_atTop n).mono fun _ h => hn.trans (c.mono h)

theorem innerCover_exists (ho : IsOpen U) : Nonempty (InnerCover U) := by
  obtain ⟨K,hk,hs,he,_⟩ := ho.exists_iUnion_isClosed
  choose V hv hi hV using fun n => enlarge (hk n).isCompact ho (hs n)
  let W := fun n : ℕ => ⋃ i : Fin (n+1), V i.val
  refine ⟨⟨W,?_,fun n => isOpen_iUnion fun i => hv i.val,?_,?_⟩⟩
  · intro n m h
    exact iUnion_subset fun i => subset_iUnion (fun j : Fin (m+1) => V j.val)
      ⟨i.val,by omega⟩
  · intro n
    unfold W
    rw [closure_iUnion_of_finite]
    exact iUnion_subset fun i => hV i.val
  rw [← he]
  exact iUnion_subset fun n => (hi n).trans ((subset_iUnion (fun i : Fin (n+1) => V i.val)
    ⟨n,by omega⟩).trans (subset_iUnion W n))

noncomputable def innerCover (U : Set X) : InnerCover (interior U) :=
  Classical.choice (innerCover_exists isOpen_interior)

/-- Exhaust the interior before taking the limit in the domain. -/
noncomputable def partKernel (U : Set X) (t : ℝ) (x y : X) :=
  ⨆ n, killed ((innerCover U).patch n) t x y

lemma InnerCover.limit (c : InnerCover U) (ht : 0 < t) (x y : X) :
    Tendsto (fun n => killed (c.patch n) t x y) atTop
      (𝓝 (⨆ n, killed (c.patch n) t x y)) :=
  tendsto_atTop_ciSup (fun i j h => killed_mono (c.opened i) (c.opened j) (c.mono h) ht x y)
    ⟨kernel t x y,forall_mem_range.mpr fun n => killed_le (c.opened n) ht x y⟩

theorem killed_le_part (hv : IsOpen V) (hs : closure V ⊆ U) (ht : 0 < t) (x y : X)
    (ho : IsOpen U) : killed V t x y ≤ partKernel U t x y := by
  have i : closure V ⊆ interior U := by rwa [ho.interior_eq]
  apply ge_of_tendsto ((innerCover U).limit ht x y)
  filter_upwards [(innerCover U).eventually_inside isClosed_closure.isCompact i] with n hn
  exact killed_mono hv ((innerCover U).opened n) (subset_closure.trans hn) ht x y

/-- Independence of the choice of exhaustion. -/
theorem part_limit (ho : IsOpen U) (c : InnerCover U) (ht : 0 < t) (x y : X) :
    Tendsto (fun n => killed (c.patch n) t x y) atTop (𝓝 (partKernel U t x y)) := by
  have h := c.limit ht x y
  have e : (⨆ n, killed (c.patch n) t x y) = partKernel U t x y := by
    refine le_antisymm (le_of_tendsto' h fun n => killed_le_part (c.opened n)
      (c.inside n) ht x y ho) ?_
    apply le_of_tendsto' ((innerCover U).limit ht x y)
    intro n
    apply ge_of_tendsto h
    filter_upwards [c.eventually_inside isClosed_closure.isCompact
      (((innerCover U).inside n).trans interior_subset)] with m hm
    exact killed_mono ((innerCover U).opened n) (c.opened m) (subset_closure.trans hm) ht x y
  rwa [e] at h

end LiYau.Interval
