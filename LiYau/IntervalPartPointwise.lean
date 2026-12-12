import LiYau.IntervalPartFlow

/-! # Pointwise representatives of the exhausted heat kernel -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {t : ℝ} {x : X} {f : X → ℝ}

theorem heat_initial (c : Continuous f) (x : X) :
    Tendsto (fun r => heat r f x) (𝓝[>] 0) (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨p,hp,b⟩ := core_dense c (show 0 < ε/3 by positivity)
  obtain ⟨K,_,q⟩ := hp.bound
  have l : Tendsto (fun r : ℝ => r*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => r*K) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (by positivity : 0 < ε/3))]
    with r hr h
  have a : 0 < r := hr
  have d := (kernel_good a).contraction x (kernel_mass a x).le
    (f := fun z => p z - f z) (fun z => (b z).le)
  rw [(kernel_good a).act_sub
    (hp.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at d
  change |heat r p x - heat r f x| ≤ ε/3 at d
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_sub_le (heat r f x) (heat r p x) (f x))
    (by rw [abs_sub_comm (heat r f x)]
        linarith [abs_sub_le (heat r p x) (p x) (f x),gen_heat_error q hp.1 a x,b x])

lemma part_initial (ho : IsOpen U) (hx : x ∈ U) (c : Continuous f) :
    Tendsto (fun r => act (partKernel U r) f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨M,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have i := c.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have l : Tendsto (fun r => heat r f x - act (partKernel U r) f x) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have p := (part_mass_tendsto ho hx).mul_const M
    rw [zero_mul] at p
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ p
    filter_upwards [self_mem_nhdsWithin] with r hr
    have a : 0 < r := hr
    rw [heat,act,← integral_sub (row_integrable a i x) ((part_good ho a).applied i x),
      ← kernel_mass a x]
    have j := (kernel_slice a x).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub j (part_mass_int ho a x),← integral_mul_const]
    apply norm_integral_le_of_norm_le ((j.sub (part_mass_int ho a x)).mul_const M)
    exact ae_of_all _ fun y => by
      rw [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (part_le ho a x y))]
      exact mul_le_mul_of_nonneg_left (b y trivial) (sub_nonneg.mpr (part_le ho a x y))
  simpa only [sub_sub_cancel,sub_zero] using (heat_initial c x).sub l

noncomputable def partRow (ho : IsOpen U) (ht : 0 < t) (x : X) : H :=
  ((part_subHeat ho).row_mem ht x).toLp _

lemma partRow_ae (ho : IsOpen U) (ht : 0 < t) (x : X) :
    ⇑(partRow ho ht x) =ᵐ[volume] partKernel U t x :=
  ((part_subHeat ho).row_mem ht x).coeFn_toLp

lemma partRow_supported (ho : IsOpen U) (ht : 0 < t) (x : X) :
    Supported U (partRow ho ht x) := by
  filter_upwards [partRow_ae ho ht x] with y e hy
  exact e.trans (part_zero t (fun h => hy h.symm.1))

lemma part_row_pair (ho : IsOpen U) (ht : 0 < t) (x : X) (u : H) :
    inner ℝ (partRow ho ht x) u = act (partKernel U t) u x := by
  rw [H_pair]
  exact integral_congr_ae ((partRow_ae ho ht x).mono fun y e => congrArg (· * u y) e)

lemma part_row_shift (ho : IsOpen U) (ht : 0 < t) {s : ℝ} (hs : 0 < s) (x : X) :
    (part_subHeat ho).op s (partRow ho ht x) = partRow ho (add_pos ht hs) x := by
  apply Lp.ext
  filter_upwards [(part_subHeat ho).op_ae hs (partRow ho ht x),
    partRow_ae ho (add_pos ht hs) x] with z e d
  rw [e,d,act_congr (partRow_ae ho ht x),part_symm U _ x z,add_comm t s]
  exact ((part_subHeat ho).pairing hs ht z x).symm

lemma part_time_right (ho : IsOpen U) (ht : 0 < t) (x y : X) :
    Tendsto (fun r => partKernel U (t+r) x y) (𝓝[>] 0) (𝓝 (partKernel U t x y)) := by
  have a := half_pos ht
  have e {s : ℝ} (hs : 0 < s) :
      inner ℝ (partRow ho a x) (partRow ho hs y) = partKernel U (t/2+s) x y := by
    rw [part_row_pair,act_congr (partRow_ae ho hs y)]
    exact ((part_subHeat ho).pairing a hs x y).symm
  have l := tendsto_const_nhds (x := partRow ho a x) |>.inner (𝕜 := ℝ)
    (part_strong ho (partRow_supported ho a y))
  rw [e a,add_halves] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [part_row_shift ho a hr,e,← add_assoc,add_halves]

theorem part_row_continuous (ho : IsOpen U) (ht : 0 < t) (x : X) :
    Continuous (partKernel U t x) := by
  obtain ⟨_,e,_,f,c,l,z⟩ := part_row_trace ho ht x
  apply c.congr
  intro y
  by_cases hy : y ∈ U
  · apply tendsto_nhds_unique (part_initial ho hy c)
    apply (part_time_right ho ht x y).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [act_congr (l.symm.trans e),part_symm U _ x y,add_comm]
    exact (part_subHeat ho).pairing hr ht y x
  exact (z y hy).trans (part_zero t (fun h => hy h.symm.1)).symm

end LiYau.Interval
