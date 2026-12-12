import LiYau.FormLocalFoundations

/-! # Recovering the terminal time in the weak local Li–Yau estimate -/

open MeasureTheory Set Metric Filter Topology
open LiYau.FormData

namespace LiYau.LinkKernel

private lemma good_times {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    {a b t : ℝ} (ht : t ∈ Ioc a b) (hf : ContinuousAt f t)
    {P : ℝ → Prop} (hp : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a b), P s) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 t) ∧ ∀ n, τ n ∈ Ioo a b ∧ P (τ n) ∧
      dist (f (τ n)) (f t) < (1/2:ℝ)^n := by
  have ht' : t ∈ closure (Ioo a b) := by
    rw [closure_Ioo (ht.1.trans_le ht.2).ne]
    exact ⟨ht.1.le,ht.2⟩
  have step (n : ℕ) : ∃ s ∈ Ioo a b, P s ∧ dist (f s) (f t) < (1/2:ℝ)^n ∧
      dist s t < (1/2:ℝ)^n := by
    obtain ⟨r,hr,hf'⟩ := Metric.continuousAt_iff.mp hf ((1/2:ℝ)^n) (by positivity)
    let V := Ioo a b ∩ ball t (min r ((1/2:ℝ)^n))
    have ho : IsOpen V := isOpen_Ioo.inter isOpen_ball
    obtain ⟨z,hz,hzt⟩ := Metric.mem_closure_iff.mp ht' (min r ((1/2:ℝ)^n)) (by positivity)
    have hn : V.Nonempty := ⟨z,hz,mem_ball.mpr (by rwa [dist_comm])⟩
    have : NeZero ((volume : Measure ℝ).restrict V) :=
      ⟨mt Measure.restrict_eq_zero.mp (ho.measure_pos _ hn).ne'⟩
    obtain ⟨s,hs,hps⟩ := ((ae_restrict_mem ho.measurableSet).and
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hp)).exists
    have h := lt_min_iff.mp (mem_ball.mp hs.2)
    exact ⟨s,hs.1,hps,hf' h.1,h.2⟩
  choose τ hτ hpτ hfτ hd using step
  refine ⟨τ, tendsto_iff_dist_tendsto_zero.mpr ?_, fun n => ⟨hτ n,hpτ n,hfτ n⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun _ => dist_nonneg) (fun n => (hd n).le)

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : LinkKernel X)
  {D : FormData G.μ F} {s R C δ : ℝ} {o : X} {u ut : ℝ → X → ℝ}

set_option maxHeartbeats 800000 in
/-- Continuity of a cutoff lift in the form norm allows passage to every
time, including the upper endpoint. The spatial null set can depend on t. -/
theorem regular_time_limit (hc : Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
    (hR : 0 < R) (hu : G.S.Sol (cyl s o R) u ut)
    (hp : ∀ q ∈ cyl s o R, 0 < u q.1 q.2)
    {I : Set ℝ} {U : Set X} (hi : IsOpen I) (hs : cyl s o R ⊆ I ×ˢ U)
    (hreg : D.RegularOn I U u ut)
    (hb : ∀ᵐ a ∂(volume : Measure ℝ).restrict (Ioo (s-R^2/16) s),
      ∀ᵐ x ∂G.μ.restrict (ball o (R/4)),
        G.Γ (fun y => Real.log (u a y)) x - δ * (ut a x / u a x) ≤ C/R^2)
    {t : ℝ} (ht : t ∈ Ioc (s-R^2/16) s) :
    ∀ᵐ x ∂G.μ.restrict (ball o (R/4)),
      G.Γ (fun y => Real.log (u t y)) x - δ * (ut t x / u t x) ≤ C/R^2 := by
  let V := ball o (R/4)
  have sub (a : ℝ) (ha : a ∈ Ioc (s-R^2/16) s) (x : X) (hx : x ∈ V) :
      (a,x) ∈ cyl s o R :=
    ⟨⟨by nlinarith [ha.1],ha.2⟩,ball_subset_closedBall (ball_subset_ball (by linarith) hx)⟩
  have ti (a : ℝ) (ha : a ∈ Ioc (s-R^2/16) s) : a ∈ I :=
    (hs (sub a ha o (mem_ball_self (by positivity)))).1
  let χ := cutoff o (R/4) (R/4)
  have hr : 0 < R/4 := by positivity
  have hχ : tsupport χ ⊆ closedBall o R :=
    (tsupport_cutoff hr hr).trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨f,hf,he⟩ := hreg.2.2 χ _ (cutoff_lip hr)
    ((isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport _) hχ)
    (fun x hx => (hs (show (s,x) ∈ cyl s o R from ⟨⟨by nlinarith,le_rfl⟩,hχ hx⟩)).2)
  have chain (a : ℝ) (ha : a ∈ Ioc (s-R^2/16) s) :
      ∀ᵐ x ∂G.μ.restrict V, G.Γ (fun y => Real.log (u a y)) x =
        G.Γ (D.j (f a)) x / u a x ^ 2 := by
    have hh := G.S.chain_log hu hp a V isOpen_ball (by
      rintro ⟨b,x⟩ ⟨hb,hx⟩
      change b = a at hb
      subst b
      exact sub a ha x hx)
    rw [G.S_μ,G.S_Γ] at hh
    filter_upwards [hh,ae_restrict_of_ae (G.Γ_congr _ _ (he a (ti a ha))),
      G.Γ_local (fun x => χ x * u a x) (u a) V isOpen_ball
        (fun x hx => by simp [χ,cutoff_one (show x ∈ ball o (R/4) from hx)])] with x h h' h''
    rw [h,h',h'']
  obtain ⟨τ,hτ,hgood⟩ := good_times ht (hf.continuousOn.continuousAt (hi.mem_nhds (ti t ht))) hb
  have hlim := hc.rapid_density hd (a := fun n => f (τ n)) (b := f t) (fun n => (hgood n).2.2)
  have ha (n : ℕ) := Ioo_subset_Ioc_self (hgood n).1
  filter_upwards [chain t ht, ae_restrict_mem (show MeasurableSet V from measurableSet_ball),
    ae_restrict_of_ae hlim, ae_all_iff.mpr (fun n => chain _ (ha n)),
    ae_all_iff.mpr (fun n => (hgood n).2.1)] with x heq hx hl hcτ hbτ
  have htend : Tendsto (fun n => (τ n,x)) atTop (𝓝[cyl s o R] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun n => sub _ (ha n) x hx⟩
  obtain ⟨hcu,hct,_⟩ := G.S.sol_cont hu
  have hu' : Tendsto (fun n => u (τ n) x) atTop (𝓝 (u t x)) := (hcu _ (sub t ht x hx)).tendsto.comp htend
  have hv' : Tendsto (fun n => ut (τ n) x) atTop (𝓝 (ut t x)) := (hct _ (sub t ht x hx)).tendsto.comp htend
  have hn : u t x ≠ 0 := (hp _ (sub t ht x hx)).ne'
  rw [heq]
  apply le_of_tendsto ((hl.div (hu'.pow 2) (pow_ne_zero _ hn)).sub
    ((tendsto_const_nhds (x := δ)).mul (hv'.div hu' hn)))
  exact Eventually.of_forall fun n => by simpa only [Pi.div_apply,hcτ n] using hbτ n

end LiYau.LinkKernel
