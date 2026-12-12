import LiYau.FormCompactTrace
import LiYau.FormLinear

/-! # Heat potentials of finite measures on compact spaces -/
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]  {μ : Measure X} 
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}
namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)

variable {I : Set ℝ} {u : ℝ → X → ℝ}

variable (ν : Measure X) [IsFiniteMeasure ν]

theorem measure_pair {a t : ℝ} (ha : 0 < a) (ht : a < t) (x : X) :
    (∫ y, p t x y ∂ν) = inner ℝ (∫ y, K.row a y ∂ν) (K.row (t-a) x) := by
  have i : Integrable (K.row a) ν :=
    (K.row_continuous ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [real_inner_comm, ← integral_inner i]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    dsimp
    rw [K.row_inner (sub_pos.mpr ht) ha,sub_add_cancel])

include K in
theorem measure_continuous :
    ContinuousOn (fun q : ℝ × X => ∫ y, p q.1 q.2 y ∂ν) (Ioi 0 ×ˢ univ) := by
  intro q hq
  have ht : 0 < q.1 := hq.1
  have ha := half_pos ht
  have hb := half_lt_self ht
  have c := K.rowD_joint 0 (continuousAt_fst.sub continuousAt_const)
    (continuousAt_snd (p := q)) (sub_pos.mpr hb)
  simp only [rowD_zero] at c
  apply ContinuousAt.continuousWithinAt
  apply ((continuousAt_const (y := ∫ y, K.row (q.1/2) y ∂ν)).inner c).congr
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hb)] with r hr
  exact (K.measure_pair ν ha hr r.2).symm

include K in
theorem measure_positive (hn : ν ≠ 0) {t : ℝ} (ht : 0 < t) (x : X) :
    0 < ∫ y, p t x y ∂ν := by
  have c : Continuous (p t x) :=
    (K.spatial t ht).comp (continuous_const.prodMk continuous_id)
  have i : Integrable (p t x) ν :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : 0 ≤ᵐ[ν] p t x := Eventually.of_forall fun y => (K.pos t ht x y).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae e) fun k => ?_
  let : (ae ν).NeBot := ae_neBot.mpr hn
  obtain ⟨y,hy⟩ := ((integral_eq_zero_iff_of_nonneg_ae e i).mp k.symm).exists
  exact (K.pos t ht x y).ne' hy

include K in
theorem measure_weak : D.Weak (Ioi 0) univ (fun t x => ∫ y, p t x y ∂ν) := by
  classical
  let W := (Ioi (0 : ℝ)) ×ˢ (univ : Set X)
  let u := fun t x => ∫ y, p t x y ∂ν
  let g := W.indicator (fun q => u q.1 q.2)
  have m : Measurable g := by
    convert (K.measure_continuous ν).measurable_piecewise (g := fun _ => 0)
      continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ) using 1
    ext q
    simp [g,W,u,indicator,piecewise]
  refine ⟨m,?_⟩
  intro J hj ho hi V hv hk hV
  obtain ⟨a,ha,hl⟩ : ∃ a : ℝ, 0 < a ∧ ∀ t ∈ J, a < t := by
    rcases J.eq_empty_or_nonempty with rfl|hn
    · exact ⟨1,one_pos,by simp⟩
    obtain ⟨t,ht⟩ := hj.exists_isLeast hn
    have e : 0 < t := hi ht.1
    exact ⟨t/2,half_pos e, fun _ hs => (half_lt_self e).trans_le (ht.2 hs)⟩
  let f := ∫ y, K.row a y ∂ν
  have hw : D.Weak (Ioi 0) univ (fun s x => g (s+a,x)) := by
    apply h.heat_weak_of_version f _ (m.comp (by fun_prop))
    intro s hs
    apply (K.heat_version hs f).trans
    refine Eventually.of_forall fun x => ?_
    have e := K.measure_pair ν ha (lt_add_of_pos_left a hs) x
    rw [add_sub_cancel_right] at e
    dsimp only
    unfold g
    rw [indicator_of_mem (show (s+a,x) ∈ W from ⟨add_pos hs ha,mem_univ _⟩)]
    exact e.symm
  have k := hw.translate (-a)
  have hJ : J ⊆ (fun t => -a+t) ⁻¹' Ioi 0 := fun t ht =>
    show 0 < -a+t by linarith [hl t ht]
  obtain ⟨w,l,z⟩ := k.2 J hj ho hJ V hv hk hV
  refine ⟨w,⟨l.1,?_⟩,z⟩
  filter_upwards [l.2] with s hs hsj
  filter_upwards [hs hsj] with x hx hxv
  rw [hx hxv,show -a+s+a = s by ring]
  exact indicator_of_mem (show (s,x) ∈ W from ⟨hi hsj,mem_univ _⟩) _


variable [SFinite μ]

include K in
theorem measure_solution (hn : ν ≠ 0) (hi : IsOpen I) (hs : I ⊆ Ioi 0)
    (hm : Measurable ((I ×ˢ univ).indicator (fun q : ℝ × X => u q.1 q.2)))
    (he : ∀ᵐ t ∂volume, t ∈ I → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν) :
    D.Weak I univ u ∧ Positive μ (I ×ˢ univ) u := by
  let w := fun t x => ∫ y, p t x y ∂ν
  have hw : D.Weak I univ w :=
    (K.measure_weak ν).restrict hi isOpen_univ hs Subset.rfl
  have a : ∀ᵐ q ∂(volume : Measure ℝ).prod μ,
      q ∈ I ×ˢ univ → w q.1 q.2 = u q.1 q.2 := by
    have e : ∀ᵐ q ∂(volume : Measure ℝ).prod μ,
        (I ×ˢ univ).indicator (fun z : ℝ × X => w z.1 z.2) q =
          (I ×ˢ univ).indicator (fun z : ℝ × X => u z.1 z.2) q := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hw.1 hm)).mpr
      filter_upwards [he] with t ht
      by_cases i : t ∈ I
      · filter_upwards [ht i] with x hx
        simpa [i,w] using hx.symm
      exact Eventually.of_forall fun x => by simp [i]
    filter_upwards [e] with q hq hmem
    rwa [indicator_of_mem hmem, indicator_of_mem hmem] at hq
  refine ⟨hw.congr hm a,?_⟩
  filter_upwards [a] with q hq hmem
  rw [← hq hmem]
  exact K.measure_positive ν hn (hs hmem.1) _

variable [Nonempty X] [μ.IsOpenPosMeasure]

include K in
theorem compact_positive_iff {T : ℝ} (hT : 0 < T) :
    D.PositiveWeak T u ↔
      Measurable ((Ioo 0 T ×ˢ univ).indicator (fun q : ℝ × X => u q.1 q.2)) ∧
      ∃ ρ : Measure X, ρ.Regular ∧ IsFiniteMeasure ρ ∧ ρ ≠ 0 ∧
        ∀ᵐ t ∂volume, t ∈ Ioo 0 T → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ρ := by
  constructor
  · intro hu
    obtain ⟨ρ,r,i,n,e,_⟩ := K.compact_positive_strip hT hu
    exact ⟨hu.1.1,ρ,r,i,n,e⟩
  rintro ⟨m,ρ,_,i,n,e⟩
  exact K.measure_solution ρ n isOpen_Ioo Ioo_subset_Ioi_self m e

include K in
theorem compact_positive_forever_iff :
    D.Weak (Ioi 0) univ u ∧ Positive μ (Ioi 0 ×ˢ univ) u ↔
      Measurable ((Ioi 0 ×ˢ univ).indicator (fun q : ℝ × X => u q.1 q.2)) ∧
      ∃ ρ : Measure X, ρ.Regular ∧ IsFiniteMeasure ρ ∧ ρ ≠ 0 ∧
        ∀ᵐ t ∂volume, 0 < t → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ρ := by
  constructor
  · rintro ⟨hw,hu⟩
    obtain ⟨ρ,r,i,n,e,_⟩ := K.compact_positive_forever hw hu
    exact ⟨hw.1,ρ,r,i,n,e⟩
  rintro ⟨m,ρ,_,i,n,e⟩
  exact K.measure_solution ρ n isOpen_Ioi Subset.rfl m e

end Kernel
end
end LiYau.FormData.IsDirichlet
