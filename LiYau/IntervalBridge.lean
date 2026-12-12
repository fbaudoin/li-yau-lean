import LiYau.IntervalStructure
import LiYau.Bridge

/-! # Bridge interpolation for the Neumann heat kernel on the unit interval

On a closed time window inside (0,t) both kernel factors and their time
derivatives are jointly continuous. This gives a uniform integrable bound
before applying the form identity to each differentiated term.
-/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {s t : ℝ} {φ : X → ℝ}

lemma kernel_lift (ht : 0 < t) (x : X) :
    ∃ u : F, ⇑(form.j u) =ᵐ[volume] kernel t x := by
  obtain ⟨u,_,hu,_⟩ := kernel_poisson ht x
  exact ⟨u,hu⟩

theorem weak_deriv (ht : 0 < t) (x : X) {g : X → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun z => timeSeries 1 t x z * g z) volume ∧
    HasDerivAt (fun r => ∫ z, kernel r x z * g z) (∫ z, timeSeries 1 t x z * g z) t := by
  have hi := hg.integrable (by norm_num)
  refine ⟨timeSeries_integrable 1 ht x hi,?_⟩
  simpa only [timeSeries_zero] using timeSeries_integral_deriv 0 ht x hi

/-- Differentiate the two rows at opposite speeds, before integration by parts. -/
theorem weighted_time_deriv {Φ Φ' : ℝ → ℝ}
    (hdΦ : ∀ u > 0, HasDerivAt Φ (Φ' u) u) (hcΦ : ContinuousOn Φ' (Ioi 0))
    (hc : Continuous φ) (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, φ z * (Φ (kernel r x z) * kernel (t-r) y z))
      (∫ z, timeSeries 1 s x z * (φ z * (Φ' (kernel s x z) * kernel (t-s) y z)) -
        timeSeries 1 (t-s) y z * (φ z * Φ (kernel s x z))) s := by
  obtain ⟨a,ha,has⟩ := exists_between hs.1
  obtain ⟨b,hsb,hb⟩ := exists_between hs.2
  have hw := Icc_mem_nhds has hsb
  have hpos : ∀ r ∈ Icc a b, 0 < r ∧ 0 < t-r :=
    fun _ hr => ⟨ha.trans_le hr.1,sub_pos.mpr (hr.2.trans_lt hb)⟩
  let W := Icc a b ×ˢ (univ : Set X)
  have hΦ : ContinuousOn Φ (Ioi 0) :=
    fun u hu => (hdΦ u hu).continuousAt.continuousWithinAt
  let D := fun r z => timeSeries 1 r x z * (φ z * (Φ' (kernel r x z) * kernel (t-r) y z)) -
    timeSeries 1 (t-r) y z * (φ z * Φ (kernel r x z))
  have hd : ContinuousOn (fun p : ℝ × X => D p.1 p.2) W := by
    have hu : MapsTo (fun p : ℝ × X => (p.1,x,p.2)) W (Ioi 0 ×ˢ univ) :=
      fun p hp => ⟨(hpos _ hp.1).1,mem_univ _⟩
    have hv : MapsTo (fun p : ℝ × X => (t-p.1,y,p.2)) W (Ioi 0 ×ˢ univ) :=
      fun p hp => ⟨(hpos _ hp.1).2,mem_univ _⟩
    have hφ := (hc.comp (continuous_snd (X := ℝ))).continuousOn (s := W)
    have cu : ContinuousOn (fun p : ℝ × X => (p.1,x,p.2)) W := by fun_prop
    have cv : ContinuousOn (fun p : ℝ × X => (t-p.1,y,p.2)) W := by fun_prop
    have hm : MapsTo (fun p : ℝ × X => kernel p.1 x p.2) W (Ioi 0) :=
      fun p hp => kernel_pos (hpos _ hp.1).1 x p.2
    have hu' : ContinuousOn (fun p : ℝ × X => kernel p.1 x p.2) W :=
      by simpa only [Function.comp_def] using kernel_continuous.comp cu hu
    have H := (((timeSeries_continuous 1).comp cu hu).mul
      (hφ.mul ((hcΦ.comp hu' hm).mul (kernel_continuous.comp cv hv)))).sub
      (((timeSeries_continuous 1).comp cv hv).mul (hφ.mul (hΦ.comp hu' hm)))
    simpa only [Function.comp_def,Pi.mul_def,Pi.sub_def,D] using H
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hd
  have hF : ∀ r ∈ Icc a b, Continuous (fun z => φ z * (Φ (kernel r x z) * kernel (t-r) y z)) :=
    fun r hr => hc.mul ((hΦ.comp_continuous (kernel_slice (hpos r hr).1 x)
      (kernel_pos (hpos r hr).1 x)).mul (kernel_slice (hpos r hr).2 y))
  have hD : Continuous (D s) := hd.comp_continuous (f := fun z => (s,z))
    (by fun_prop) (fun _ => ⟨mem_of_mem_nhds hw,mem_univ _⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => φ z * (Φ (kernel r x z) * kernel (t-r) y z)) (F' := D)
    (bound := fun _ => C) hw (Filter.Eventually.mono hw fun r hr => (hF r hr).aestronglyMeasurable)
    ((hF s (mem_of_mem_nhds hw)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hD.aestronglyMeasurable (ae_of_all _ fun z r hr => hC (r,z) ⟨hr,mem_univ _⟩)
    (integrable_const C) (ae_of_all _ fun z r hr => ?_)).2
  have hrow := (hdΦ _ (kernel_pos (hpos r hr).1 x z)).comp r
    (kernel_hasDerivAt (hpos r hr).1 x z)
  have h := (hrow.fun_mul
    ((kernel_hasDerivAt (hpos r hr).2 y z).comp_const_sub t r)).const_mul (φ z)
  convert h using 1
  · simp only [Function.comp_def]
  · simp only [D,Function.comp_apply]
    ring

/-- Differentiate the two rows at opposite speeds, before integration by parts. -/
theorem bridge_time_deriv (hc : Continuous φ) (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, φ z * (kernel r x z * kernel (t-r) y z))
      (∫ z, timeSeries 1 s x z * (φ z * kernel (t-s) y z) -
        timeSeries 1 (t-s) y z * (φ z * kernel s x z)) s := by
  simpa only [one_mul,id_eq] using weighted_time_deriv (Φ := id) (Φ' := fun _ => 1)
    (fun u _ => hasDerivAt_id u) continuousOn_const hc x y hs

/-- The two integrands in the weak Neumann identity are integrable separately. -/
lemma kernel_pairing (ht : 0 < t) (x : X) {g : X → ℝ} {v : F}
    (hv : ⇑(form.j v) =ᵐ[volume] g) :
    Integrable (fun z => timeSeries 1 t x z * g z) volume ∧
    Integrable (cross (kernel t x) g) volume ∧
    (∫ z, timeSeries 1 t x z * g z) = -∫ z, cross (kernel t x) g z := by
  obtain ⟨u,hu⟩ := kernel_lift ht x
  obtain ⟨hi,hd⟩ := weak_deriv ht x ((Lp.memLp (form.j v)).ae_eq hv)
  exact ⟨hi,(cross_energy hu hv).1,hd.unique (ibp_form hv x ht)⟩

/-- The cross-energy formula in Lemma bridge (a). -/
theorem bridge_cross (x y : X) (hs : s ∈ Ioo 0 t) :
    deriv (fun r => kernel r x y) t =
      -∫ z, cross (kernel s x) (kernel (t-s) y) z := by
  have hb := sub_pos.mpr hs.2
  obtain ⟨v,hv⟩ := kernel_lift hb y
  have h := timeSeries_semigroup 1 hs.1 hb x y
  rw [show s + (t-s) = t by ring,show (fun z => timeSeries 1 s x z * kernel (t-s) z y) =
      (fun z => timeSeries 1 s x z * kernel (t-s) y z) from
        funext fun z => by rw [kernel_symm (t-s) z y]] at h
  exact (kernel_hasDerivAt (hs.1.trans hs.2) x y).deriv.trans
    (h.symm.trans (kernel_pairing hs.1 x hv).2.2)

/-- The form version of Lemma bridge (b), for any continuous form test. -/
theorem bridge_pair_deriv (hc : Continuous φ) (hf : localForm univ φ)
    (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, φ z * (kernel r x z * kernel (t-r) y z))
      (∫ z, cross (kernel (t-s) y) (fun w => φ w * kernel s x w) z -
        cross (kernel s x) (fun w => φ w * kernel (t-s) y w) z) s := by
  have hb := sub_pos.mpr hs.2
  obtain ⟨u,hu⟩ := kernel_lift hs.1 x
  obtain ⟨v,hv⟩ := kernel_lift hb y
  obtain ⟨w,hw⟩ := localForm_lift hf
  obtain ⟨_,ha⟩ := (product_lift hw hu).1
  obtain ⟨_,hb'⟩ := (product_lift hw hv).1
  obtain ⟨i,j,e⟩ := kernel_pairing hs.1 x hb'
  obtain ⟨i',j',e'⟩ := kernel_pairing hb y ha
  have h := bridge_time_deriv hc x y hs
  rw [integral_sub i i',e,e',neg_sub_neg] at h
  rw [integral_sub j' j]
  exact h

noncomputable def bridgeKernel : BridgeKernel X where
  toGradientKernel := gradientKernel
  kernel_Floc _ ht x := localForm_iff.mpr (kernel_lift ht x)
  weak_deriv _ ht x _ hg := weak_deriv ht x hg
  Γb_symm _ _ _ _ := ae_of_all _ fun _ => mul_comm _ _
  Γb_leibniz a b ψ _ hb hψ _ _ _ := by
    obtain ⟨_,hu⟩ := localForm_lift hψ
    obtain ⟨_,hv⟩ := localForm_lift hb
    filter_upwards [(product_lift hu hv).2] with z hz
    change cross a (fun w => ψ w * b w) z = ψ z * cross a b z + b z * cross a ψ z
    unfold cross
    rw [hz]
    ring
  bridge_pair_deriv ψ hl _ _ _ x y _ hs := by
    obtain ⟨_,hk⟩ := hl
    exact bridge_pair_deriv hk.continuous (localForm_iff.mpr (lipschitz_lift hk)) x y hs

/-- Lemma bridge (b) after cancelling the terms involving both kernel gradients. -/
theorem bridge_deriv (hl : ∃ k, LipschitzWith k φ) (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, φ z * (kernel r x z * kernel (t-r) y z))
      (∫ z, kernel s x z * cross (kernel (t-s) y) φ z -
        kernel (t-s) y z * cross (kernel s x) φ z) s :=
  bridgeKernel.bridge_deriv φ hl (HasCompactSupport.of_compactSpace _)
    t (hs.1.trans hs.2) x y s hs

end LiYau.Interval
