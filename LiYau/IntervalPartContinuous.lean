import LiYau.IntervalPartPointwise

/-! # Joint continuity and loss of mass on all proper relative open sets -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {t : ℝ}

theorem part_row_map (ho : IsOpen U) (ht : 0 < t) :
    Continuous (partRow ho ht) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have c := kernel_good ht
  have p := show Continuous (fun z => √(dist x z * ((∑' i, timeBound 0 t i)/t))) by fun_prop
  have l := p.tendsto x
  simp only [dist_self,zero_mul,sqrt_zero] at l
  apply squeeze_zero (fun _ => norm_nonneg _) _ l
  intro z
  rw [← sqrt_sq (norm_nonneg _),norm_sq]
  apply sqrt_le_sqrt
  let C := dist x z * ((∑' i, timeBound 0 t i)/t)
  have e : (∫ _ : X, C) = C := by simp
  refine le_trans (integral_mono_ae (Lp.memLp (partRow ho ht z - partRow ho ht x)).integrable_sq
    (integrable_const _) ?_) e.le
  filter_upwards [Lp.coeFn_sub (partRow ho ht z) (partRow ho ht x),partRow_ae ho ht z,
    partRow_ae ho ht x] with y d a b
  rw [d,Pi.sub_apply,a,b,part_symm U t z y,part_symm U t x y]
  obtain ⟨v,hv,bv⟩ := (part_subHeat ho).row_form ht y
  obtain ⟨f,cf,hf,h⟩ := form_oscillation v
  have k : EqOn f (partKernel U t y) univ :=
    Measure.eqOn_of_ae_eq (by simpa using hf.symm.trans hv)
      cf.continuousOn (part_row_continuous ho ht y).continuousOn (by simp)
  rw [← k (mem_univ z),← k (mem_univ x)]
  exact (h x z).trans (mul_le_mul_of_nonneg_left (bv.trans
    (div_le_div_of_nonneg_right (c.le y y) ht.le)) dist_nonneg)

lemma part_action_continuous (ho : IsOpen U) (ht : 0 < t) (u : H) :
    Continuous (act (partKernel U t) u) :=
  ((part_row_map ho ht).inner (𝕜 := ℝ) (continuous_const (y := u))).congr
    fun x => part_row_pair ho ht x u

theorem part_continuousOn (ho : IsOpen U) :
    ContinuousOn (fun p : ℝ × X × X => partKernel U p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) := by
  rintro ⟨t,x,y⟩ ⟨ht,_⟩
  have hp : 0 < t := ht
  let a := t/3
  have ha : 0 < a := by unfold a; positivity
  let R := partRow ho ha
  let s := fun p : ℝ × X × X => p.1 - (a+a)
  have cs : Continuous s := by unfold s; fun_prop
  have b : 0 < s (t,x,y) := by change 0 < t-(a+a); unfold a; linarith
  let h := part_subHeat ho
  have e (p : ℝ × X × X) (k : 0 < s p) :
      inner ℝ (R p.2.1) (h.op (s p) (R p.2.2)) = partKernel U p.1 p.2.1 p.2.2 := by
    unfold h R
    rw [part_row_shift ho ha k,part_row_pair,act_congr (partRow_ae ho (add_pos ha k) p.2.2)]
    exact ((part_subHeat ho).pairing ha (add_pos ha k) p.2.1 p.2.2).symm.trans
      (by rw [show a+(a+s p) = p.1 by unfold s; ring])
  have cr : Continuous R := part_row_map ho ha
  have l : ContinuousAt (fun p : ℝ × X × X => h.op (s p) (R p.2.2)) (t,x,y) := by
    have d := ((part_continuous ho (partRow_supported ho ha y)).continuousAt
      (Ici_mem_nhds b)).comp (cs.continuousAt (x := (t,x,y)))
    have j : Tendsto (fun p : ℝ × X × X => h.op (s p) (R p.2.2 - R y))
        (𝓝 (t,x,y)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have m := (((cr.comp continuous_snd.snd).tendsto (t,x,y)).sub_const (R y)).norm
      change Tendsto _ _ (𝓝 ‖R y - R y‖) at m
      rw [sub_self,norm_zero] at m
      exact squeeze_zero (fun _ => norm_nonneg _) (fun p => h.op_norm _ _) m
    have m := j.add d.tendsto
    simp only [R,map_sub,Function.comp_apply,sub_add_cancel,zero_add] at m
    exact m
  apply ContinuousAt.continuousWithinAt
  apply (((cr.comp continuous_snd.fst).continuousAt).inner (𝕜 := ℝ) l).congr
  exact (cs.continuousAt.eventually (lt_mem_nhds b)).mono e

/-- After time two, at most half the mass survives in any proper open set. -/
theorem part_half_mass (ho : IsOpen U) (hp : U ≠ univ) (x : X) :
    (∫ y in U, partKernel U 2 x y) ≤ 1/2 := by
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hp
  have ht : (0:ℝ) < 2 := by norm_num
  let i := memLp_const (μ := (volume : Measure X)) (p := 2) (1:ℝ)
  let u := i.toLp _
  have e : ⇑u =ᵐ[volume] fun _ => 1 := i.coeFn_toLp
  have n : ‖u‖^2 = 1 := by
    rw [norm_sq]
    refine Eq.trans (integral_congr_ae (g := fun _ => 1) ?_) (by simp)
    filter_upwards [e] with z h
    rw [h,one_pow]
  obtain ⟨a,ea,⟨g,cg,eg,gz⟩,b⟩ := part_regularization ho ht u
  obtain ⟨f,cf,ef,d⟩ := form_oscillation a
  have l : EqOn f g univ := Measure.eqOn_of_ae_eq (by simpa using ef.symm.trans eg)
    cf.continuousOn cg.continuousOn (by simp)
  have w : EqOn f (act (partKernel U 2) u) univ := by
    rw [ea] at ef
    exact Measure.eqOn_of_ae_eq (by simpa using ef.symm.trans ((part_subHeat ho).op_ae ht u))
      cf.continuousOn (part_action_continuous ho ht u).continuousOn (by simp)
  have r := d y x
  rw [l (mem_univ y),gz y hy,sub_zero] at r
  have m : dist y x ≤ 1 := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_le]
    constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]
  rw [n] at b
  have q := r.trans (mul_le_mul m b (by rw [energy_self]; positivity) zero_le_one)
  have eq : f x = ∫ y in U, partKernel U 2 x y := by
    rw [w (mem_univ x),act_congr e,act,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        part_zero 2 (show ¬ linked U x z from fun l => hz l.symm.1))]
    simp
  rw [← eq]
  nlinarith

end LiYau.Interval
