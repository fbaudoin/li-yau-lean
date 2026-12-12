import LiYau.IntervalPartLift

/-! # The integrated test equation for part orbits -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {U : Set X} {I J : Set ℝ} {u : ℝ → X → ℝ} {v : ℝ → H} {f : ℝ → F}

open scoped ContDiff

lemma part_integration_by_parts {M E : ℝ → ℝ} (hj : IsCompact J) (k : OrdConnected J)
    (cm : ContinuousOn M J) (ce : ContinuousOn E J)
    (hd : ∀ t ∈ J, HasDerivWithinAt M (-(E t)) (Ioi t) t)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hs : tsupport ζ ⊆ interior J) :
    (∫ t, deriv ζ t * M t) = ∫ t, ζ t * E t := by
  rcases J.eq_empty_or_nonempty with rfl|hn
  · have l : ζ = 0 := by
      ext t
      exact image_eq_zero_of_notMem_tsupport (fun h => (interior_subset (hs h)).elim)
    simp [l]
  let a := sInf J
  let b := sSup J
  have eq : J = Icc a b := Subset.antisymm
    (fun _ h => ⟨csInf_le hj.bddBelow h,le_csSup hj.bddAbove h⟩)
    (k.out (hj.sInf_mem hn) (hj.sSup_mem hn))
  have ab : a ≤ b := csInf_le hj.bddBelow (hj.sSup_mem hn)
  have s : tsupport ζ ⊆ Ioo a b := by rwa [eq,interior_Icc] at hs
  have y : Icc a b ⊆ J := eq.ge
  let A := fun t => deriv ζ t * M t
  let B := fun t => ζ t * E t
  have m := cm.mono y
  have ca : ContinuousOn A (Icc a b) := (hζ.continuous_deriv (by simp)).continuousOn.mul m
  have cb : ContinuousOn B (Icc a b) := hζ.continuous.continuousOn.mul (ce.mono y)
  have d (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (fun r => ζ r * M r) (A t - B t) (Ioi t) t := by
    have r := hd t (y (Ioo_subset_Icc_self ht))
    simpa only [A,B,mul_neg,sub_eq_add_neg,Pi.mul_def] using
      (((hζ.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt.mul r)
  have l := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t => ζ t * M t)
    (f' := fun t => A t - B t) ab
    (hζ.continuous.continuousOn.mul m) d
    (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]
        exact (ca.sub cb).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have za : ζ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl a (s h).1)
  have zb : ζ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl b (s h).2)
  rw [intervalIntegral.integral_of_le ab,← integral_Icc_eq_integral_Ioc,za,zb,zero_mul,zero_mul,
    sub_zero,integral_sub ca.integrableOn_Icc cb.integrableOn_Icc,sub_eq_zero] at l
  have r : (∫ t in Icc a b, A t) = ∫ t, A t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have n : deriv ζ t = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => ht (Ioo_subset_Icc_self (s (tsupport_deriv_subset h))))
    simp [A,n]
  have w : (∫ t in Icc a b, B t) = ∫ t, B t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have n : ζ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (Ioo_subset_Icc_self (s h)))
    simp [B,n]
  exact r.symm.trans (l.trans w)

theorem PartVersion.equation (p : PartVersion I U u v) (ho : IsOpen U) (hi : IsOpen I)
    (c : ContinuousOn f I) (e : ∀ s ∈ I, form.j (f s) = v s ∧ ZeroTrace U (f s))
    (hj : IsCompact J) (k : OrdConnected J) (i : J ⊆ I) : form.Equation J U f := by
  intro ζ hζ hs φ hφ
  have m : ContinuousOn (fun t => form.mass φ (f t)) J :=
    (form.mass φ).continuous.comp_continuousOn (c.mono i)
  have n : ContinuousOn (fun t => form.energy (f t) φ) J := by
    change ContinuousOn ((form.energy.flip φ) ∘ f) J
    exact (form.energy.flip φ).continuous.comp_continuousOn (c.mono i)
  have d (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt (fun r => form.mass φ (f r))
      (-(form.energy (f t) φ)) (Ioi t) t := p.right ho hi e (i ht) φ (test_zeroTrace hφ)
  exact part_integration_by_parts hj k m n d hζ hs

lemma PartVersion.window_lift (p : PartVersion I U u v) (c : ContinuousOn f I)
    (e : ∀ s ∈ I, form.j (f s) = v s ∧ ZeroTrace U (f s)) (hj : IsCompact J)
    (i : J ⊆ I) {V : Set X} (k : V ⊆ U) : form.Lift u J V (J.indicator f) := by
  constructor
  · apply (memLp_indicator_iff_restrict hj.measurableSet.nullMeasurableSet).mpr
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by simpa using hj.measure_lt_top⟩
    obtain ⟨C,hC⟩ := hj.exists_bound_of_continuousOn (c.mono i)
    exact MemLp.of_bound ((c.mono i).aestronglyMeasurable hj.measurableSet)
      C ((ae_restrict_mem hj.measurableSet).mono hC)
  filter_upwards [p.agrees] with t a ht
  rw [indicator_of_mem ht,(e _ (i ht)).1]
  filter_upwards [a (i ht)] with x b hx
  exact b.trans (indicator_of_mem (k hx) _)

theorem PartVersion.weak (p : PartVersion I U u v) (ho : IsOpen U) (hi : IsOpen I)
    (m : Measurable ((I ×ˢ U).indicator (Function.uncurry u))) :
    form.Weak I U u ∧ PartTrace I U u := by
  obtain ⟨f,c,e⟩ := p.lift ho hi
  refine ⟨⟨m,?_⟩,?_⟩
  · intro J hj k i V _ _ s
    have w := subset_closure.trans s
    exact ⟨_,p.window_lift c e hj i w,(p.equation ho hi c e hj k i).indicator_window Subset.rfl w⟩
  intro a b l
  refine ⟨_,p.window_lift c e isCompact_Icc l Subset.rfl,ae_of_all _ fun t ht => ?_⟩
  rw [indicator_of_mem ht]
  exact (e _ (l ht)).2

theorem part_weak_iff (ho : IsOpen U) (hi : IsOpen I) (hc : OrdConnected I) :
    form.Weak I U u ∧ PartTrace I U u ↔
      Measurable ((I ×ˢ U).indicator (Function.uncurry u)) ∧ ∃ v, PartVersion I U u v :=
  ⟨fun h => ⟨h.1.1,part_weak_version ho hi hc h.1 h.2⟩,
    fun ⟨m,_,p⟩ => p.weak ho hi m⟩

end LiYau.Interval
