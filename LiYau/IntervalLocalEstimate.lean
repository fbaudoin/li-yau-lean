import LiYau.IntervalHarnack
import LiYau.FormLocalFoundations

/-! # Local Li–Yau and Harnack for integrated Neumann solutions -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

lemma slopeD_of_dx {V : Set X} {f : X → ℝ} {a : ℝ} {x : X}
    (ho : IsOpen V) (hc : ContinuousOn f V) (hf : localForm V f)
    (hx : x ∈ V) (hi : (x:ℝ) ∈ Ioo (0:ℝ) 1) (hd : Dx f a x) : slopeD f x = a := by
  obtain ⟨W,hw,hx',h⟩ := hf hx
  obtain ⟨g,hg,he⟩ := (h.mono (show V ∩ W ⊆ W from inter_subset_right)).cont
  have H := ho.inter hw
  have e := Measure.eqOn_of_ae_eq he hg.continuousOn (hc.mono inter_subset_left)
    (by rw [H.interior_eq]; exact subset_closure)
  rw [slopeD,indicator_of_mem (hf hx)]
  have heq : ext f =ᶠ[𝓝 (x:ℝ)] extI f := by
    have H' := (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt (x := (x:ℝ))
    filter_upwards [H'.preimage_mem_nhds (H.mem_nhds
      (by rw [projIcc_of_mem _ x.property]; exact ⟨hx,hx'⟩))] with y hy
    exact (precise_eq H hg he hy).trans (e hy)
  exact heq.deriv_eq.trans (at_interior hi hd).deriv

theorem regular_local_li_yau (R₀ : ℝ) : localClass.LocLY R₀ 5760 2 := by
  intro s z R hR _ u v h hp t ht hts
  have hK : Icc (s-4*(R/2)^2) s ×ˢ closedBall z (2*(R/2)) = cyl s z R := by
    rw [show 4*(R/2)^2 = R^2 by ring,show 2*(R/2) = R by ring]
    rfl
  have ht' : t ∈ Icc (s-3*(R/2)^2) s := ⟨by nlinarith [sq_nonneg R],hts⟩
  have hsub : {t} ×ˢ ball z (R/4) ⊆ cyl s z R := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = t at ha
    subst a
    exact ⟨⟨by nlinarith [sq_nonneg R],hts⟩,ball_subset_closedBall
      (ball_subset_ball (by linarith : R/4 ≤ R) hx)⟩
  have H := localClass.chain_log h hp t _ isOpen_ball hsub
  have hf : localForm (ball z (R/4)) (u t) := localClass.sol_Floc h t _ isOpen_ball hsub
  have hc : ContinuousOn (u t) (ball z (R/4)) :=
    (localClass.sol_cont h).1.comp (f := fun x => (t,x)) (by fun_prop) (fun x hx => hsub ⟨rfl,hx⟩)
  obtain ⟨I,U,hi,ho,hk,hreg⟩ := (show LocalSol _ _ _ from h)
  rw [← hK] at hk hp
  have hI : Icc (s-4*(R/2)^2) s ⊆ I := fun l hl =>
    (hk (show (l,z) ∈ _ from ⟨hl,mem_closedBall_self (by positivity)⟩)).1
  have hs : closedBall z (2*(R/2)) ⊆ U := fun x hx =>
    (hk (show (s,x) ∈ _ from ⟨⟨by nlinarith [sq_nonneg R],le_rfl⟩,hx⟩)).2
  obtain ⟨V,hv,hv',hs'⟩ := enlarge (isCompact_closedBall _ _) ho hs
  obtain ⟨w,p,q,hj⟩ := hreg.classical hi ho hv hs'
  change ∀ᵐ y ∂volume.restrict (ball z (R/4)),
    gamma (fun y => Real.log (u t y)) y - 2 * (v t y / u t y) ≤ 5760/R^2
  change ∀ᵐ y ∂volume.restrict (ball z (R/4)),
    gamma (fun y => Real.log (u t y)) y = gamma (u t) y / u t y ^ 2 at H
  filter_upwards [H,ae_restrict_of_ae interior_ae,ae_restrict_mem isOpen_ball.measurableSet]
    with y e hy hx
  have hy' := ball_subset_closedBall (ball_subset_ball (by linarith : R/4 ≤ R/2) hx)
  have he := hj.local_li_yau (by positivity : 0 < R/2) hI hv'
    (fun l hl x hx => hp (l,x) ⟨hl,hx⟩) ht' hy'
  have hd := hj.base.dx t (hI ⟨by nlinarith [sq_nonneg R],hts⟩) y
    (hv' (closedBall_subset_closedBall (by linarith : R/2 ≤ 2*(R/2)) hy'))
  rw [e,gamma,slopeD_of_dx isOpen_ball hc hf hx hy hd,← div_pow]
  exact he.trans_eq (by ring)

/-- Same-point Harnack and backward gradient comparison in Theorem D(b). -/
theorem regular_HG (R : ℝ) : localClass.CondHG R 3 (Real.exp 2162)
    (8 * 8 * Real.exp 2162 * (1 + theta0 3 (Real.exp 2162))) (1/8) :=
  localClass.HG_of_PHI_PE (regular_phi R) (poisson_estimate R)
    (Real.one_le_exp (by norm_num)) (by norm_num)

theorem integrated_phi (R : ℝ) : form.WeakPHI R (Real.exp 2162) :=
  weak_phi (regular_phi R)

variable {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}

theorem continuous_version (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hp : ∀ᵐ y ∂(volume : Measure ℝ).prod (volume : Measure X),
      y ∈ I ×ˢ U → 0 ≤ u y.1 y.2) :
    ∃ v : ℝ → X → ℝ, ContinuousOn (fun y : ℝ × X => v y.1 y.2) (I ×ˢ U) ∧
      ∀ᵐ y ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
        u y.1 y.2 = v y.1 y.2 :=
  hw.continuous_version dirichlet (integrated_phi 1) one_pos (Real.exp_pos _) hi ho hp

theorem positive_version (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hp : FormData.Positive volume (I ×ˢ U) u) :
    ∃ v : ℝ → X → ℝ, form.Weak I U v ∧
      ContinuousOn (fun y : ℝ × X => v y.1 y.2) (I ×ˢ U) ∧
      (∀ᵐ y ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
        u y.1 y.2 = v y.1 y.2) ∧ ∀ y ∈ I ×ˢ U, 0 < v y.1 y.2 :=
  hw.positive_version dirichlet (integrated_phi 1) one_pos (Real.exp_pos _) hi ho hp

/-- The local interval case of Theorem D(c) from integrated tests, at every scale. -/
theorem local_weak_li_yau {s R : ℝ} {o : X} (hR : 0 < R) (hu : form.Cylinder s o R u) :
    ∃ (v : ℝ → X → ℝ) (w g : ℝ × X → ℝ),
      form.Weak (Ioo (s-R^2) s) (ball o R) v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (ocyl s o R),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s o R) ∧
      (∀ q ∈ ocyl s o R, 0 < v q.1 q.2) ∧
      ContinuousOn w (ocyl s o R) ∧
      (∀ q ∈ ocyl s o R, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
      Measurable g ∧ FormData.LogVersion energyStructure (Ioo (s-R^2) s) (ball o R) v g ∧
      (∀ K ⊆ ocyl s o R, IsCompact K →
        IntegrableOn g K ((volume : Measure ℝ).prod (volume : Measure X))) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (ocyl s o (R/4)),
        g q - 2 * (w q / v q.1 q.2) ≤ 5760/R^2 := by
  have : IsLocallyFiniteMeasure energyStructure.μ :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure X))
  exact energyStructure.transfer_local (S := localClass) (D := form) rfl rfl compatible
    dirichlet accepts_regular one_pos (Real.one_le_exp (by norm_num)) elliptic_continuity
    (regular_phi 1) (regular_local_li_yau R) s o R hR le_rfl u hu

end LiYau.Interval
