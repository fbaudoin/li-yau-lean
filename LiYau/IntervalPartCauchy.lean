import LiYau.IntervalPartIntegrated
import LiYau.IntervalPartShift

/-! # The initial-value problem for the Dirichlet part semigroup -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {u w : ℝ → X → ℝ} {a b : H} {v y : ℝ → H}

noncomputable def partHeat (U : Set X) (a : H) (t : ℝ) := act (partKernel U t) a

lemma partHeat_version (ho : IsOpen U) (ha : Supported U a) :
    PartVersion (Ioi 0) U (partHeat U a) (fun t => (part_subHeat ho).op t a) := by
  refine ⟨(part_continuous ho ha).mono Ioi_subset_Ici_self,?_,?_⟩
  · apply ae_of_all
    intro t ht
    filter_upwards [(part_subHeat ho).op_ae ht a,part_supported ho ht a] with x e z
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]; exact e
    rw [indicator_of_notMem h,z h]
  intro s hs t _ l _
  rw [← (part_subHeat ho).op_add (sub_nonneg.mpr l) (le_of_lt hs),sub_add_cancel]

theorem partHeat_weak (ho : IsOpen U) (ha : Supported U a) :
    form.Weak (Ioi 0) U (partHeat U a) ∧ PartTrace (Ioi 0) U (partHeat U a) :=
  (partHeat_version ho ha).weak ho isOpen_Ioi
    ((part_action_joint U (Lp.stronglyMeasurable a).measurable).indicator
      (measurableSet_Ioi.prod ho.measurableSet))

lemma PartVersion.dist_contract (ho : IsOpen U) (p : PartVersion (Ioi 0) U u v)
    (q : PartVersion (Ioi 0) U w y) {s t : ℝ} (hs : 0 < s) (h : s ≤ t) :
    dist (v t) (y t) ≤ dist (v s) (y s) := by
  rw [p.orbit s hs t (hs.trans_le h) h ho,q.orbit s hs t (hs.trans_le h) h ho,
    dist_eq_norm,dist_eq_norm,← map_sub]
  exact (part_subHeat ho).op_norm _ _

theorem PartVersion.stability (ho : IsOpen U) (p : PartVersion (Ioi 0) U u v)
    (q : PartVersion (Ioi 0) U w y) (l : Tendsto v (𝓝[>] 0) (𝓝 a))
    (k : Tendsto y (𝓝[>] 0) (𝓝 b)) (t : ℝ) (ht : 0 < t) :
    dist (v t) (y t) ≤ dist a b := by
  apply ge_of_tendsto (l.dist k)
  filter_upwards [Ioc_mem_nhdsGT ht] with r hr
  exact PartVersion.dist_contract ho p q hr.1 hr.2

theorem PartVersion.initial (ho : IsOpen U) (p : PartVersion (Ioi 0) U u v)
    (ha : Supported U a) (l : Tendsto v (𝓝[>] 0) (𝓝 a)) (t : ℝ) (ht : 0 < t) :
    v t = (part_subHeat ho).op t a := by
  have k := PartVersion.stability ho p (partHeat_version ho ha) l (part_strong ho ha) t ht
  rw [dist_self] at k
  exact dist_le_zero.mp k

/-- Essential strong initial trace, invariant under changes on null time slices. -/
def PartInitial (U : Set X) (u : ℝ → X → ℝ) (a : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂volume, t ∈ Ioo 0 δ →
    ∃ b : H, ⇑b =ᵐ[volume] U.indicator (u t) ∧ dist b a < ε

theorem PartVersion.initial_iff (p : PartVersion (Ioi 0) U u v) :
    PartInitial U u a ↔ Tendsto v (𝓝[>] 0) (𝓝 a) := by
  constructor
  · intro l
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε he
    obtain ⟨δ,hd,k⟩ := l (ε/2) (half_pos he)
    refine ⟨δ,hd,?_⟩
    intro t ht r
    have j : t ∈ Ioo 0 δ := ⟨ht,by simpa [Real.dist_eq,abs_of_pos (show 0 < t from ht)] using r⟩
    have c := (p.cont.continuousAt (isOpen_Ioi.mem_nhds ht)).dist
      (continuousAt_const (y := a))
    by_contra! h
    have i := c.eventually (lt_mem_nhds ((half_lt_self he).trans_le h))
    obtain ⟨s,b,_,m,n⟩ := exists_Icc_mem_subset_of_mem_nhds
      (inter_mem (isOpen_Ioo.mem_nhds j) i)
    rw [← mem_interior_iff_mem_nhds,interior_Icc] at m
    obtain ⟨r,hr,l',q⟩ := good_time (k.and p.agrees) (m.1.trans m.2)
    obtain ⟨x,hx⟩ := n (Ioo_subset_Icc_self hr)
    obtain ⟨w,e,d⟩ := l' x
    have y : v r = w := Lp.ext ((q x.1).trans e.symm)
    exact (not_lt_of_ge (le_of_lt (show ε/2 < dist (v r) a from hx))) (y.symm ▸ d)
  intro k ε he
  obtain ⟨δ,hd,i⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (k (Metric.ball_mem_nhds a he))
  refine ⟨δ,hd,?_⟩
  filter_upwards [p.agrees] with t e ht
  exact ⟨_,e ht.1,i ht⟩

theorem part_cauchy_exists (ho : IsOpen U) (ha : Supported U a) :
    form.Weak (Ioi 0) U (partHeat U a) ∧ PartTrace (Ioi 0) U (partHeat U a) ∧
      PartInitial U (partHeat U a) a :=
  ⟨(partHeat_weak ho ha).1,(partHeat_weak ho ha).2,
    (partHeat_version ho ha).initial_iff.mpr (part_strong ho ha)⟩

theorem part_cauchy_iff (ho : IsOpen U) (ha : Supported U a) :
    form.Weak (Ioi 0) U u ∧ PartTrace (Ioi 0) U u ∧ PartInitial U u a ↔
      Measurable ((Ioi 0 ×ˢ U).indicator (Function.uncurry u)) ∧
      ∀ᵐ t ∂volume, 0 < t → partHeat U a t =ᵐ[volume] U.indicator (u t) := by
  have q := partHeat_version ho ha
  constructor
  · rintro ⟨h,z,k⟩
    obtain ⟨v,p⟩ := part_weak_version ho isOpen_Ioi ordConnected_Ioi h z
    refine ⟨h.1,?_⟩
    filter_upwards [p.agrees] with t i ht
    have e := i ht
    rw [PartVersion.initial ho p ha (p.initial_iff.mp k) t ht] at e
    exact ((part_subHeat ho).op_ae ht a).symm.trans e
  rintro ⟨m,e⟩
  have p : PartVersion (Ioi 0) U u (fun t => (part_subHeat ho).op t a) := by
    refine ⟨q.cont,?_,q.orbit⟩
    filter_upwards [e] with t i ht
    exact ((part_subHeat ho).op_ae ht a).trans (i ht)
  obtain ⟨h,z⟩ := p.weak ho isOpen_Ioi m
  exact ⟨h,z,p.initial_iff.mpr (part_strong ho ha)⟩

end LiYau.Interval
