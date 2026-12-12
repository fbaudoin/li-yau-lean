import LiYau.IntervalPartVersion

/-! # The Dirichlet part evolution from the local weak equation -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {I : Set ℝ} {u : ℝ → X → ℝ} {a b : ℝ}

/-- Spatial boundary condition only. The heat equation comes separately from
`form.Weak`. No time regularity or preferred values on exceptional slices. -/
def PartTrace (I : Set ℝ) (U : Set X) (u : ℝ → X → ℝ) : Prop :=
  ∀ c d, Icc c d ⊆ I → ∃ f, form.Lift u (Icc c d) U f ∧
    ∀ᵐ t ∂volume, t ∈ Icc c d → ZeroTrace U (f t)

lemma part_window (hi : IsOpen I) (hc : OrdConnected I) (ha : a ∈ I) (hb : b ∈ I) :
    ∃ c d : ℝ, Icc c d ⊆ I ∧ c < a ∧ b < d := by
  obtain ⟨c,r,h,k,l⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds ha)
  obtain ⟨s,d,j,m,n⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds hb)
  rw [← mem_interior_iff_mem_nhds,interior_Icc] at k m
  exact ⟨c,d,hc.out (l (left_mem_Icc.mpr (h.1.trans h.2)))
    (n (right_mem_Icc.mpr (j.1.trans j.2))),k.1,m.2⟩

lemma part_weak_equation (ho : IsOpen U) (h : form.Weak I U u)
    (hi : Icc a b ⊆ I) {f : ℝ → F} (l : form.Lift u (Icc a b) U f) :
    form.Equation (Icc a b) U f := by
  intro ζ hζ hs φ hφ
  obtain ⟨K,hk,i,k⟩ := hφ
  obtain ⟨V,hv,m,n⟩ := enlarge hk ho i
  obtain ⟨g,p,q⟩ := h.2 _ isCompact_Icc ordConnected_Icc hi V hv isClosed_closure.isCompact n
  have r : form.Lift u (Icc a b) V f := by
    refine ⟨l.1,?_⟩
    filter_upwards [l.2] with s e j
    filter_upwards [e j] with x y hx
    exact y (n (subset_closure hx))
  exact q.changeLift dirichlet.locality hv p r ζ hζ hs φ ⟨K,hk,m,k⟩

/-- A continuous L² version of the zero extension with the evolution rule
between every two times in the open interval. -/
structure PartVersion (I : Set ℝ) (U : Set X) (u : ℝ → X → ℝ) (v : ℝ → H) : Prop where
  cont : ContinuousOn v I
  agrees : ∀ᵐ t ∂volume, t ∈ I → ⇑(v t) =ᵐ[volume] U.indicator (u t)
  orbit : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∀ ho : IsOpen U, v b = (part_subHeat ho).op (b-a) (v a)

lemma part_weak_window (ho : IsOpen U) (h : form.Weak I U u) (z : PartTrace I U u)
    (hi : Icc a b ⊆ I) : ∃ v, PartVersion (Ioo a b) U u v := by
  obtain ⟨f,l,p⟩ := z a b hi
  obtain ⟨v,c,e,k⟩ := part_equation_version ho l.1 (part_weak_equation ho h hi l) p
  refine ⟨v,c,?_,fun _ x _ y i _ => k _ _ x.1 i y.2⟩
  filter_upwards [l.2,p,e] with t m n j ht
  have it := Ioo_subset_Icc_self ht
  rw [j ht]
  filter_upwards [m it,(n it).supported] with x hx h'
  by_cases i : x ∈ U
  · rw [indicator_of_mem i,hx i]
  rw [indicator_of_notMem i,h' i]

variable {v w : ℝ → H} {J : Set ℝ}

theorem PartVersion.eq (h : PartVersion I U u v) (k : PartVersion J U u w)
    (hi : IsOpen I) (hj : IsOpen J) : EqOn v w (I ∩ J) := by
  have p := hi.inter hj
  apply Measure.eqOn_of_ae_eq (μ := volume) _ (h.cont.mono inter_subset_left)
    (k.cont.mono inter_subset_right) (by rw [p.interior_eq]; exact subset_closure)
  filter_upwards [ae_restrict_of_ae h.agrees,ae_restrict_of_ae k.agrees,
    ae_restrict_mem p.measurableSet] with t i j ht
  exact Lp.ext ((i ht.1).trans (j ht.2).symm)

theorem part_weak_version (ho : IsOpen U) (hi : IsOpen I) (hc : OrdConnected I)
    (h : form.Weak I U u) (z : PartTrace I U u) : ∃ v, PartVersion I U u v := by
  have q (t : I) : ∃ (W : Set ℝ) (v : ℝ → H), IsOpen W ∧ t.val ∈ W ∧ PartVersion W U u v := by
    obtain ⟨c,d,l,i,j⟩ := part_window hi hc t.property t.property
    obtain ⟨v,p⟩ := part_weak_window ho h z l
    exact ⟨_,v,isOpen_Ioo,⟨i,j⟩,p⟩
  choose W g o m p using q
  classical
  let V := fun t => if ht : t ∈ I then g ⟨t,ht⟩ t else 0
  have e (t : ℝ) (ht : t ∈ I) {s : ℝ → H} {A : Set ℝ} (oa : IsOpen A)
      (k : PartVersion A U u s) (i : t ∈ A) : V t = s t := by
    rw [show V t = g ⟨t,ht⟩ t from dite_eq_left ht]
    exact (p ⟨t,ht⟩).eq k (o _) oa ⟨m _,i⟩
  refine ⟨V,?_,?_,?_⟩
  · intro t ht
    let i : I := ⟨t,ht⟩
    apply ContinuousAt.continuousWithinAt
    apply ((p i).cont.continuousAt ((o i).mem_nhds (m i))).congr
    filter_upwards [hi.mem_nhds ht,(o i).mem_nhds (m i)] with s hs k
    exact (e s hs (o i) (p i) k).symm
  · obtain ⟨R,hr,cover⟩ := (IsLindelof.of_coe (s := I)).elim_countable_subcover W o
      (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩,m _⟩)
    have l : ∀ᵐ t ∂volume, ∀ i ∈ R, t ∈ W i → ⇑(g i t) =ᵐ[volume] U.indicator (u t) :=
      (ae_ball_iff hr).mpr fun i _ => (p i).agrees
    filter_upwards [l] with t y ht
    obtain ⟨i,k,j⟩ := mem_iUnion₂.mp (cover ht)
    rw [e t ht (o i) (p i) j]
    exact y i k j
  intro a ha b hb hab hu
  obtain ⟨c,d,l,i,j⟩ := part_window hi hc ha hb
  obtain ⟨w,k⟩ := part_weak_window ho h z l
  have A : a ∈ Ioo c d := ⟨i,hab.trans_lt j⟩
  have B : b ∈ Ioo c d := ⟨i.trans_le hab,j⟩
  rw [e a ha isOpen_Ioo k A,e b hb isOpen_Ioo k B]
  exact k.orbit a A b B hab hu

end LiYau.Interval
