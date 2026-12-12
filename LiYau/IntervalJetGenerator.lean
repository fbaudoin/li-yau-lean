import LiYau.IntervalApprox

/-! # Generator identities at every order of time differentiation -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {s t : ℝ} {f : X → ℝ}

lemma timeSeries_joint_meas (k : ℕ) (t : ℝ) :
    Measurable (Function.uncurry (timeSeries k t)) := by
  change Measurable (fun p : X × X => ∑' n, timeTerm k n t p.1 p.2)
  apply Measurable.tsum
  intro n
  apply Continuous.measurable
  unfold timeTerm term wave cosine
  fun_prop

lemma heatJet_meas (k : ℕ) (t : ℝ) (hf : Measurable f) :
    Measurable (heatJet k f t) :=
  (((timeSeries_joint_meas k t).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

lemma timeSeries_symm (k : ℕ) (t : ℝ) (x y : X) :
    timeSeries k t x y = timeSeries k t y x := by
  apply tsum_congr
  intro n
  unfold timeTerm term wave
  ring

lemma heat_timeSeries (k : ℕ) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    heat t (timeSeries k s x) y = timeSeries k (s+t) x y := by
  rw [← timeSeries_semigroup k hs ht x y]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by dsimp; rw [kernel_symm t y z,mul_comm]

/-- Freeze half the elapsed time. The remaining heat step puts any
time derivative of a kernel row into the generator domain. -/
theorem timeSeries_generator (k : ℕ) (ht : 0 < t) (x : X) :
    generator (timeSeries k t x) (timeSeries (k+1) t x) := by
  have h := half_pos ht
  have i := (timeSeries_slice k h x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  obtain ⟨a,b,ha,hb,hp⟩ := heat_poisson h i
  refine ⟨a,b,ha.trans (ae_of_all _ fun y => ?_),hb.trans (ae_of_all _ fun y => ?_),hp⟩
  · rw [heat_timeSeries k h h,add_halves]
  have d : HasDerivAt (fun r => heat r (timeSeries k (t/2) x) y)
      (heatJet 1 (timeSeries k (t/2) x) (t/2) y) (t/2) := by
    simpa only [heatJet,timeSeries_zero,heat] using timeSeries_integral_deriv 0 h y i
  apply d.unique
  have d' := (timeSeries_deriv k (add_pos h h) x y).comp (t/2)
    ((hasDerivAt_id' (t/2)).const_add (t/2))
  rw [mul_one,add_halves] at d'
  apply d'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with r hr
  exact heat_timeSeries k h hr x y

theorem heatJet_generator (k : ℕ) (ht : 0 < t) (hf : Integrable f volume) :
    generator (heatJet k f t) (heatJet (k+1) f t) := by
  choose a b ha hb hp using timeSeries_generator k ht
  have c (n) : Continuous (Function.uncurry (timeSeries n t)) :=
    (timeSeries_continuous n).comp_continuous (f := fun p => (t,p)) (by fun_prop)
      fun _ => ⟨ht,trivial⟩
  obtain ⟨cv,ev⟩ := continuous_rows (u := fun x => form.j (a x)) (c k) ha
  obtain ⟨cb,eb⟩ := continuous_rows (c (k+1)) hb
  have ca := poisson_continuous hp cv cb
  have i : Integrable (fun x => f x • a x) volume :=
    hf.smul_of_top_left (ca.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine ⟨_,_,?_,?_,poisson_integral ca cb hp hf⟩
  · rw [← form.j.integral_comp_comm i]
    simp only [map_smul]
    exact (ev f hf).mono fun y e => e.trans (integral_congr_ae (ae_of_all _ fun x =>
      congrArg (· * f x) (timeSeries_symm k t x y)))
  exact (eb f hf).mono fun y e => e.trans (integral_congr_ae (ae_of_all _ fun x =>
    congrArg (· * f x) (timeSeries_symm (k+1) t x y)))

end LiYau.Interval
