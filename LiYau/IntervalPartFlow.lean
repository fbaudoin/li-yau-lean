import LiYau.IntervalPartRegularization

/-! # Evolution with the zero-trace Dirichlet form -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {u : H} {t : ℝ} {a b : F}

lemma ZeroTrace.sub (ha : ZeroTrace U a) (hb : ZeroTrace U b) : ZeroTrace U (a-b) := by
  obtain ⟨f,c,e,h⟩ := ha
  obtain ⟨g,d,l,k⟩ := hb
  refine ⟨f-g,c.sub d,?_,fun y hy => by simp [h y hy,k y hy]⟩
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (e.sub l)

theorem part_continuous (ho : IsOpen U) (hu : Supported U u) :
    ContinuousOn (fun s => (part_subHeat ho).op s u) (Ici 0) := by
  let h := part_subHeat ho
  have b (s t : ℝ) (ht : 0 ≤ t) (hst : t ≤ s) :
      dist (h.op s u) (h.op t u) ≤ dist (h.op (s-t) u) u := by
    have e : h.op s u = h.op t (h.op (s-t) u) := by
      rw [← h.op_add ht (sub_nonneg.mpr hst),add_sub_cancel]
    rw [e,dist_eq_norm,dist_eq_norm,← map_sub]
    exact h.op_norm _ _
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,k⟩ := Metric.tendsto_nhdsWithin_nhds.mp (part_strong ho hu) ε he
  refine ⟨δ,hd,fun s hs i => ?_⟩
  rcases lt_trichotomy t s with l|rfl|l
  · exact (b s t ht l.le).trans_lt (k (sub_pos.mpr l) (by simpa [Real.dist_eq] using i))
  · simpa using he
  rw [dist_comm]
  exact (b t s hs l.le).trans_lt (k (sub_pos.mpr l)
    (by simpa [Real.dist_eq,abs_sub_comm] using i))

lemma part_small_increment (ho : IsOpen U) (z : ZeroTrace U a) :
    Tendsto (fun r => ‖(part_subHeat ho).op r (form.j a) - form.j a‖^2 / r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let h := part_subHeat ho
  have l := part_loss_limit ho z
  have d : Tendsto (fun r : ℝ => r+r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun r : ℝ => r+r) by fun_prop).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_pos (show 0 < r from hr) hr
  have p := (l.sub (l.comp d)).const_mul 2
  rw [sub_self,mul_zero] at p
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  change 2 * (h.loss r (form.j a)/r - h.loss (r+r) (form.j a)/(r+r)) =
    ‖h.op r (form.j a) - form.j a‖^2 / r
  rw [h.loss_norm hp.le,SubHeat.loss,norm_sub_sq_real]
  field_simp
  ring

/-- A continuous L² path with the right weak equation for every zero-trace
test. The squared L² increment must be o(h) at positive times. -/
structure PartFlow (U : Set X) (w : ℝ → H) : Prop where
  cont : ContinuousOn w (Ici 0)
  small : ∀ t > 0, Tendsto (fun r => ‖w (t+r) - w t‖^2/r) (𝓝[>] 0) (𝓝 0)
  equation : ∀ t > 0, ∃ a : F, form.j a = w t ∧ ZeroTrace U a ∧
    ∀ b : F, ZeroTrace U b →
      Tendsto (fun r => inner ℝ (w t - w (t+r)) (form.j b)/r)
        (𝓝[>] 0) (𝓝 (form.energy a b))

theorem part_flow (ho : IsOpen U) (hu : Supported U u) :
    PartFlow U (fun t => (part_subHeat ho).op t u) := by
  let h := part_subHeat ho
  have l (t : ℝ) (ht : 0 < t) (r : ℝ) (hr : 0 < r) :
      h.op (t+r) u = h.op r (h.op t u) := by rw [add_comm,h.op_add hr.le ht.le]
  refine ⟨part_continuous ho hu,?_,?_⟩
  · intro t ht
    obtain ⟨a,e,z,_⟩ := part_regularization ho ht u
    have p := part_small_increment ho z
    rw [e] at p
    apply p.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [l t ht r hr]
  intro t ht
  obtain ⟨a,e,z,_⟩ := part_regularization ho ht u
  refine ⟨a,e,z,fun b hb => ?_⟩
  have p := part_bilinear ho z hb
  rw [e] at p
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [l t ht r hr]

end LiYau.Interval
