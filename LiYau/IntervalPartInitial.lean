import LiYau.IntervalPartCauchy

/-! # A bounded orbit admits an L² initial trace -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {U : Set X} {u : ℝ → X → ℝ} {a : H} {v : ℝ → H} {s t : ℝ}

lemma PartVersion.dist_sq (p : PartVersion (Ioi 0) U u v) (ho : IsOpen U)
    (hs : 0 < s) (h : s ≤ t) : dist (v s) (v t)^2 ≤ ‖v s‖^2 - ‖v t‖^2 := by
  let Q := part_subHeat ho
  let r := (t-s)/2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have e : v t = Q.op r (Q.op r (v s)) := by
    rw [← Q.op_add hr hr,show r+r = t-s from add_halves _]
    exact p.orbit s hs t (hs.trans_le h) h ho
  have l := pow_le_pow_left₀ (norm_nonneg _) (Q.op_norm r (Q.op r (v s))) 2
  rw [dist_eq_norm,norm_sub_sq_real,e,← Q.op_symm hr,real_inner_self_eq_norm_sq]
  linarith

lemma PartVersion.antitone (p : PartVersion (Ioi 0) U u v) (ho : IsOpen U) :
    AntitoneOn (fun t => ‖v t‖^2) (Ioi 0) := by
  intro s hs t _ h
  exact sub_nonneg.mp ((sq_nonneg _).trans (p.dist_sq ho hs h))

theorem PartVersion.supported_limit (p : PartVersion (Ioi 0) U u v) (ho : IsOpen U)
    (l : Tendsto v (𝓝[>] 0) (𝓝 a)) : Supported U a := by
  have d := dyadic_limit zero_lt_one
  obtain ⟨k,_,m⟩ := (tendstoInMeasure_of_tendsto_Lp (l.comp d)).exists_seq_tendsto_ae
  have e (n : ℕ) : Supported U (v (1 / 2^n)) := by
    obtain ⟨b,i,z⟩ := p.slice ho isOpen_Ioi (show (1:ℝ) / 2^n ∈ Ioi 0 from
      mem_Ioi.mpr (by positivity))
    rw [← i]
    exact z.supported
  filter_upwards [m,ae_all_iff.mpr e] with x h j hx
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun n => (j (k n) hx).symm))

theorem PartVersion.bounded_limit (p : PartVersion (Ioi 0) U u v) (ho : IsOpen U)
    (b : BddAbove ((fun t => ‖v t‖^2) '' Ioi 0)) :
    ∃ a : H, Supported U a ∧ Tendsto v (𝓝[>] 0) (𝓝 a) := by
  let M := sSup ((fun t => ‖v t‖^2) '' Ioi 0)
  have h := (p.antitone ho).tendsto_nhdsGT b
  suffices Cauchy (map v (𝓝[>] 0)) by
    obtain ⟨a,l⟩ := cauchy_map_iff_exists_tendsto.mp this
    exact ⟨a,p.supported_limit ho l,l⟩
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  let S := {t : ℝ | 0 < t ∧ M - ε^2 < ‖v t‖^2}
  have j : S ∈ 𝓝[>] (0:ℝ) := inter_mem self_mem_nhdsWithin
    (h (lt_mem_nhds (sub_lt_self M (sq_pos_of_pos he))))
  have k (s t : ℝ) (i : s ∈ S) (l : t ∈ S) (m : s ≤ t) : dist (v s) (v t) < ε := by
    have r : ‖v s‖^2 ≤ M := le_csSup b ⟨s,i.1,rfl⟩
    apply (sq_lt_sq₀ dist_nonneg he.le).mp
    linarith [p.dist_sq ho i.1 m,l.2]
  refine ⟨v '' S,image_mem_map j,?_⟩
  rintro _ ⟨s,i,rfl⟩ _ ⟨t,l,rfl⟩
  rcases le_total s t with m|m
  · exact k s t i l m
  rw [dist_comm]
  exact k t s l i m

/-- An essential bound on the L² norms of the zero-extended slices near zero. -/
def PartBounded (U : Set X) (u : ℝ → X → ℝ) : Prop :=
  ∃ M δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂volume, t ∈ Ioo 0 δ →
    ∃ b : H, ⇑b =ᵐ[volume] U.indicator (u t) ∧ ‖b‖ ≤ M

theorem part_initial_iff_bounded (ho : IsOpen U) (h : form.Weak (Ioi 0) U u)
    (z : PartTrace (Ioi 0) U u) :
    (∃ a : H, Supported U a ∧ PartInitial U u a) ↔ PartBounded U u := by
  obtain ⟨v,p⟩ := part_weak_version ho isOpen_Ioi ordConnected_Ioi h z
  constructor
  · rintro ⟨a,_,k⟩
    obtain ⟨δ,hd,l⟩ := k 1 one_pos
    refine ⟨1 + ‖a‖,δ,hd,?_⟩
    filter_upwards [l] with t i ht
    obtain ⟨b,e,d⟩ := i ht
    rw [dist_eq_norm] at d
    exact ⟨b,e,by linarith [norm_sub_norm_le b a]⟩
  rintro ⟨M,δ,hd,k⟩
  have m : BddAbove ((fun t => ‖v t‖^2) '' Ioi 0) := by
    refine ⟨M^2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨s,i,l,e⟩ := good_time (k.and p.agrees) (lt_min hd (show 0 < t from ht))
    obtain ⟨b,w,d⟩ := l ⟨i.1,(lt_min_iff.mp i.2).1⟩
    have q : v s = b := Lp.ext ((e i.1).trans w.symm)
    apply (p.antitone ho i.1 ht (lt_min_iff.mp i.2).2.le).trans
    simp only [q]
    exact pow_le_pow_left₀ (norm_nonneg _) d 2
  obtain ⟨a,i,j⟩ := p.bounded_limit ho m
  exact ⟨a,i,p.initial_iff.mpr j⟩

end LiYau.Interval
