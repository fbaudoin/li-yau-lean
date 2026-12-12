import LiYau.IntervalCutPath

/-! # Interior regularity in the Neumann form norm -/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
namespace LiYau.Interval

variable {I : Set ℝ} {U : Set X} {u v : ℝ → X → ℝ} {χ : X → ℝ}

lemma lift_derivative {a b : ℝ → F} (hi : IsOpen I) (ho : IsOpen U)
    (hl : Continuous χ) (hs : tsupport χ ⊆ U)
    (hu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U))
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (hd : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => u s x) (v t x) t)
    (ha : ∀ t ∈ I, ⇑(form.j (a t)) =ᵐ[volume] (fun x => χ x * u t x))
    (hb : ∀ t ∈ I, ⇑(form.j (b t)) =ᵐ[volume] (fun x => χ x * v t x))
    (cb : ContinuousOn b I) (t : ℝ) (ht : t ∈ I) : HasDerivAt a (b t) t := by
  obtain ⟨f,_,ef⟩ := continuous_cut ho hl hs hu
  obtain ⟨g,cg,eg⟩ := continuous_cut ho hl hs hv
  have E {a : ℝ → F} {f : ℝ → C(X,ℝ)} {u : ℝ → X → ℝ}
      (h : ∀ t ∈ I, ⇑(form.j (a t)) =ᵐ[volume] (fun x => χ x * u t x))
      (e : ∀ t ∈ I, ∀ x, f t x = χ x * u t x) (s) (hs : s ∈ I) :
      form.j (a s) = embed (f s) := by
    apply Lp.ext
    filter_upwards [h s hs,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (f s)] with x i j
    exact i.trans ((e s hs x).symm.trans j.symm)
  have D (s) (h : s ∈ I) (x : X) : HasDerivAt (fun r => f r x) (g s x) s := by
    rw [eg s h]
    by_cases hx : x ∈ U
    · exact ((hd s h x hx).const_mul (χ x)).congr_of_eventuallyEq
        ((hi.eventually_mem h).mono fun r hr => ef r hr x)
    have hz := image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
    rw [hz,zero_mul]
    exact (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      ((hi.eventually_mem h).mono fun r hr => by dsimp; rw [ef r hr x,hz,zero_mul])
  have H := intervalIntegral.integral_hasDerivAt_right (a := t)
    (IntervalIntegrable.refl (f := b)) (cb.stronglyMeasurableAtFilter hi t ht)
    (cb.continuousAt (hi.mem_nhds ht))
  apply (H.add_const (a t)).congr_of_eventuallyEq
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hi.mem_nhds ht)
  filter_upwards [ball_mem_nhds t hr] with s h
  have hI := ((convex_ball t r).ordConnected.uIcc_subset (mem_ball_self hr) h).trans hr'
  have ig := (cg.mono hI).intervalIntegrable (μ := volume)
  have eg' : (∫ y in t..s, g y) = f s - f t := by
    ext x
    let L := ContinuousMap.evalCLM ℝ (M := ℝ) x
    change L (∫ y in t..s, g y) = f s x - f t x
    rw [← L.intervalIntegral_comp_comm ig]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => f y x)
      (fun y hy => D y (hI hy) x) (L.continuous.comp_continuousOn (cg.mono hI)).intervalIntegrable
  apply injective
  change form.j (a s) = form.j ((∫ y in t..s, b y) + a t)
  rw [map_add,← form.j.intervalIntegral_comp_comm (cb.mono hI).intervalIntegrable,
    intervalIntegral.integral_congr (g := fun y => embed (g y)) (fun y hy => E hb eg y (hI hy)),
    embed.intervalIntegral_comp_comm ig,eg',map_sub,E ha ef s (hr' h),E ha ef t ht,sub_add_cancel]

lemma smooth_tower {a : ℕ → ℝ → F} (hi : IsOpen I)
    (hd : ∀ k t, t ∈ I → HasDerivAt (a k) (a (k+1) t) t) :
    ContDiffOn ℝ ∞ (a 0) I := by
  have H (n k : ℕ) : ContDiffOn ℝ n (a k) I := by
    induction n generalizing k with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun t ht => (hd k t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hi]
      exact ⟨fun t ht => (hd k t ht).differentiableAt.differentiableWithinAt,by simp,
        (ih (k+1)).congr (fun t ht => (hd k t ht).deriv)⟩
  exact contDiffOn_infty.mpr (fun n => H n 0)

/-- Interior smoothness in the form norm follows from the weak equation
and continuity of the chosen representative. No sign hypothesis is needed. -/
theorem weak_regular (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U)) :
    form.RegularOn I U u (timeSlice 1 u) := by
  have : IsLocallyFiniteMeasure energyStructure.μ :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure X))
  obtain ⟨_,_,hl⟩ := hw.time_derivatives (G := energyStructure) (S := localClass) (v := u)
    hi ho compatible dirichlet accepts_regular (regular_phi 1)
    (Real.one_le_exp (by norm_num)) one_pos hu (ae_of_all _ fun _ => rfl)
  let w := fun k => timeSlice k u
  have h0 : w 0 = u := by ext; simp [w,timeSlice]
  have hc (k) : ContinuousOn (fun q : ℝ × X => w k q.1 q.2) (I ×ˢ U) := (hl k).1
  have hd (k) (t) (ht : t ∈ I) (x) (hx : x ∈ U) :
      HasDerivAt (fun s => w k s x) (w (k+1) t x) t := (hl k).2.2 (t,x) ⟨ht,hx⟩
  refine ⟨hw,⟨w,h0,rfl,fun k => ⟨hc k,hd k⟩⟩,?_⟩
  intro χ L hχ _ hs
  choose a ca ea using fun k =>
    (weak_classical_all hi ho hw hu (ae_of_all _ fun _ => rfl) k).cut_path (hc k) ho hχ hs
  refine ⟨a 0,smooth_tower hi (fun k => lift_derivative hi ho hχ.continuous hs
    (hc k) (hc (k+1)) (hd k) (ea k) (ea (k+1)) (ca (k+1))),?_⟩
  intro t ht
  rw [← h0]
  exact ea 0 t ht

end LiYau.Interval
