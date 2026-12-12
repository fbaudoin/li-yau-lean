import LiYau.IntervalPartFormula

/-! # Continuity in the graph norm and the right test equation for part orbits -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {U : Set X} {I : Set ℝ} {u : ℝ → X → ℝ} {v : ℝ → H} {f : ℝ → F} {t : ℝ}

lemma part_smooth_norm (ho : IsOpen U) (ht : 0 < t) (w : H) (a : F)
    (e : form.j a = (part_subHeat ho).op t w) :
    ‖a‖^2 ≤ ‖w‖^2 + ‖w‖^2/(2*t) := by
  obtain ⟨b,i,_,k⟩ := part_regularization ho ht w
  rw [← injective (i.trans e.symm),graph_norm,i]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((part_subHeat ho).op_norm _ _) 2) k

theorem PartVersion.lift (p : PartVersion I U u v) (ho : IsOpen U) (hi : IsOpen I) :
    ∃ f : ℝ → F, ContinuousOn f I ∧ ∀ t ∈ I, form.j (f t) = v t ∧ ZeroTrace U (f t) := by
  have B (t : ℝ) : ∃ a : F, t ∈ I → form.j a = v t ∧ ZeroTrace U a := by
    by_cases h : t ∈ I
    · obtain ⟨a,e,z⟩ := p.slice ho hi h
      exact ⟨a,fun _ => ⟨e,z⟩⟩
    exact ⟨0,fun j => (h j).elim⟩
  choose g k using B
  refine ⟨g,?_,k⟩
  intro t ht
  obtain ⟨s,hs,h⟩ := earlier_part_time hi ht
  let δ := t-s
  have hd : 0 < δ := sub_pos.mpr h
  have j : t-δ ∈ I := by simpa [δ] using hs
  have c := (p.cont.continuousAt (hi.mem_nhds j)).comp (f := fun r => r-δ)
    (show ContinuousAt (fun r : ℝ => r-δ) t by fun_prop)
  have l := ((c.tendsto.sub_const (v (t-δ))).norm.pow 2)
  simp only [Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at l
  have m := (l.add (l.div_const (2*δ))).sqrt
  rw [zero_div,add_zero,sqrt_zero] at m
  have w (r : ℝ) (i : r ∈ I) (y : r-δ ∈ I) : form.j (g r) = (part_subHeat ho).op δ (v (r-δ)) := by
    rw [(k r i).1,p.orbit _ y _ i (sub_le_self r hd.le) ho,sub_sub_cancel]
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ m
  filter_upwards [hi.mem_nhds ht,(show ContinuousAt (fun r : ℝ => r-δ) t by fun_prop).eventually
    (hi.mem_nhds j)] with r hr i
  apply le_sqrt_of_sq_le
  apply part_smooth_norm ho hd
  rw [map_sub,map_sub,w r hr i,w t ht j]

theorem PartVersion.right (p : PartVersion I U u v) (ho : IsOpen U) (hi : IsOpen I)
    (e : ∀ s ∈ I, form.j (f s) = v s ∧ ZeroTrace U (f s)) (ht : t ∈ I)
    (φ : F) (z : ZeroTrace U φ) :
    HasDerivWithinAt (fun r => form.mass φ (f r)) (-(form.energy (f t) φ)) (Ioi t) t := by
  have k : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun s : ℝ => s-t) by fun_prop).tendsto t).mono_left
        (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (show t < s from hs)
  have d := ((part_bilinear ho (e t ht).2 z).comp k).neg
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply (d.mono_left (nhdsWithin_mono _ sdiff_subset)).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht)] with s hs i
  have h : t < s := hs.1
  simp only [Function.comp_apply,slope_def_field]
  change -(inner ℝ (form.j (f t) - (part_subHeat ho).op (s-t) (form.j (f t))) (form.j φ) /
    (s-t)) = (inner ℝ (form.j φ) (form.j (f s)) - inner ℝ (form.j φ) (form.j (f t)))/(s-t)
  rw [(e s i).1,(e t ht).1,p.orbit t ht s i h.le ho,real_inner_comm (form.j φ),inner_sub_right]
  ring

end LiYau.Interval
