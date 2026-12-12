import LiYau.IntervalClassicalLimit
import LiYau.IntervalTimeRegularity

/-! # The classical Neumann equation at every interior time -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {O : Set (ℝ × X)} {I : Set ℝ} {U : Set X} {u v : ℝ → X → ℝ}

theorem classical_of_approx (ho : IsOpen O) {f g : ℕ → ℝ → X → ℝ}
    (h : ∀ s z r, 0 < r → cyl s z r ⊆ O →
      ∀ᶠ n in atTop, localClass.Sol (cyl s z r) (f n) (g n))
    (hf : TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => f n q.1 q.2)
      (fun q => u q.1 q.2) atTop O)
    (hg : TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => g n q.1 q.2)
      (fun q => v q.1 q.2) atTop O) : ClassicalOn O u v := by
  have H (q : ℝ × X) (hq : q ∈ O) : ∃ K ∈ 𝓝 q, ClassicalOn K u v := by
    obtain ⟨r,hr,_,hs,_⟩ := SolClass.exists_cyl ho one_pos hq
    let s := q.1 + r^2/8
    have H : q ∈ ocyl s q.2 (r/2) :=
      ⟨⟨by unfold s; nlinarith,by unfold s; nlinarith⟩,mem_ball_self (half_pos hr)⟩
    have hk : IsCompact (cyl s q.2 r) := isCompact_Icc.prod (isCompact_closedBall _ _)
    exact ⟨_,(isOpen_Ioo.prod isOpen_ball).mem_nhds H,classical_limit hr (h _ _ _ hr hs)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hf _ hs hk)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hg _ hs hk)⟩
  choose K hn hc using H
  exact ⟨fun q hq => ((hc q hq).cont.continuousAt (hn q hq)).continuousWithinAt,
    fun q hq => (hc q hq).dx q (mem_of_mem_nhds (hn q hq)),
    fun q hq => (hc q hq).dxx q (mem_of_mem_nhds (hn q hq)),
    fun q hq => (hc q hq).neumann q (mem_of_mem_nhds (hn q hq))⟩

noncomputable def timeSlice (k : ℕ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  iteratedDeriv k (fun s => u s x) t

/-- All time derivatives solve the heat equation classically in space,
with continuous flux and zero normal derivative at included endpoints. -/
theorem weak_classical_all (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
      u q.1 q.2 = v q.1 q.2) (k : ℕ) :
    ClassicalOn (I ×ˢ U) (timeSlice k v) (timeSlice (k+1) v) := by
  have : IsLocallyFiniteMeasure energyStructure.μ :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure X))
  obtain ⟨w,hr,hl⟩ := hw.time_derivatives (G := energyStructure) (S := localClass) (v := v)
    hi ho compatible dirichlet accepts_regular (regular_phi 1)
    (Real.one_le_exp (by norm_num)) one_pos hv he
  exact classical_of_approx (f := fun n => w n k) (g := fun n => w n (k+1)) (hi.prod ho)
    (fun s z r hR hs => (hr s z r hR hs).mono fun n hn => hn k)
    (hl k).2.1 (hl (k+1)).2.1

theorem weak_classical (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U))
    (hd : ∀ q ∈ I ×ˢ U, HasDerivAt (fun t => u t q.2) (v q.1 q.2) q.1) :
    ClassicalOn (I ×ˢ U) u v := by
  have H := weak_classical_all hi ho hw hc (ae_of_all _ fun _ => rfl) 0
  have e : timeSlice 0 u = u := by ext; simp [timeSlice]
  rw [e] at H
  refine ⟨H.cont,H.dx,?_,H.neumann⟩
  intro q hq
  have he : timeSlice (0+1) u q.1 q.2 = v q.1 q.2 := by
    simp only [timeSlice,iteratedDeriv_succ,iteratedDeriv_zero]
    exact (hd q hq).deriv
  rw [← he]
  exact H.dxx q hq

theorem ClassicalOn.log_energy (h : ClassicalOn (I ×ˢ U) u v)
    (ho : IsOpen U) (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U))
    (hp : ∀ q ∈ I ×ˢ U, 0 < u q.1 q.2) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ x ∂volume.restrict U,
      gamma (fun y => Real.log (u t y)) x = (spatialFlux u (t,x) / u t x)^2 := by
  have H : ContinuousOn (u t) U := hc.comp (f := fun x => (t,x)) (by fun_prop)
    (fun _ hx => ⟨ht,hx⟩)
  have P : ContinuousOn (spatialDeriv (u t)) U :=
    h.cont.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hx => ⟨ht,hx⟩)
  have D (x) (hx : x ∈ U) := h.dx (t,x) ⟨ht,hx⟩
  have hf := dx_local_form (f := u t) (g := spatialDeriv (u t)) ho D P
  filter_upwards [local_gamma_log ho hf H (fun x hx => hp (t,x) ⟨ht,hx⟩),
    ae_restrict_of_ae interior_ae,ae_restrict_mem ho.measurableSet] with x e hi hx
  rw [e,gamma,slopeD_of_dx ho H hf hx hi (D x hx),div_pow]

end LiYau.Interval
