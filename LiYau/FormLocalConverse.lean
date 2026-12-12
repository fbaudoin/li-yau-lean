import LiYau.FormTimeLimit

/-! # Theorem D(c) for positive solutions of the integrated equation -/

open MeasureTheory Set Metric Filter Topology
open LiYau.FormData

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (G : LinkKernel X)

/-- The weak conclusion of Theorem D at a fixed scale. Only the estimate
on the open quarter cylinder is required to hold product-a.e. -/
def FormLocLY (D : FormData G.μ F) (R₀ C δ : ℝ) : Prop :=
  ∀ (s : ℝ) (o : X) (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ u, D.Cylinder s o R u → ∃ (v : ℝ → X → ℝ) (w g : ℝ × X → ℝ),
        D.Weak (Ioo (s-R^2) s) (ball o R) v ∧
        (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (ocyl s o R), u q.1 q.2 = v q.1 q.2) ∧
        ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s o R) ∧
        (∀ q ∈ ocyl s o R, 0 < v q.1 q.2) ∧
        ContinuousOn w (ocyl s o R) ∧
        (∀ q ∈ ocyl s o R, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
        Measurable g ∧ LogVersion G.toEnergyStructure (Ioo (s-R^2) s) (ball o R) v g ∧
        (∀ K ⊆ ocyl s o R, IsCompact K → IntegrableOn g K ((volume : Measure ℝ).prod G.μ)) ∧
        ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (ocyl s o (R/4)),
          g q - δ * (w q / v q.1 q.2) ≤ C/R^2

variable [BorelSpace X] [ProperSpace X] [SecondCountableTopology X]
  {D : FormData G.μ F} {R₀ C δ : ℝ}
  (hc : Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
  (hsol : ∀ s z r v vt, 0 < r → G.S.Sol (cyl s z r) v vt →
    ∃ I U, IsOpen I ∧ IsOpen U ∧ cyl s z r ⊆ I ×ˢ U ∧ D.RegularOn I U v vt)

include hc hd hsol

set_option maxHeartbeats 800000 in
/-- The weak estimate implies the regular one with the same scale and
constants. Regularity on a neighborhood supplies the continuous cutoff lift. -/
theorem locLY_of_form (h : G.FormLocLY D R₀ C δ) : G.S.LocLY R₀ C δ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  intro s o R hR hRR u ut hu hp t ht ht'
  obtain ⟨I,U,hi,ho,hs,hreg⟩ := hsol s o R u ut hR hu
  have hw : D.Cylinder s o R u :=
    ⟨ae_of_all _ hp,I,U,hi,ho,hs,hreg.1⟩
  obtain ⟨v,w,g,_,he,hv,_,_,hdv,_,hg,_,hb⟩ := h s o R hR hRR u hw
  have sub : ocyl s o R ⊆ cyl s o R := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hop : IsOpen (ocyl s o R) := isOpen_Ioo.prod isOpen_ball
  obtain ⟨hcu,_,hdu⟩ := G.S.sol_cont hu
  have eq := Measure.eqOn_of_ae_eq he (hcu.mono sub) hv (by
    rw [hop.interior_eq]
    exact subset_closure)
  rw [G.S_μ,G.S_Γ]
  apply G.regular_time_limit hc hd hR hu hp hi hs hreg _ (show t ∈ Ioc _ _ from ⟨ht,ht'⟩)
  unfold ocyl at hb
  rw [← Measure.prod_restrict,show s-(R/4)^2 = s-R^2/16 by ring] at hb
  have hJ : Ioo (s-R^2/16) s ⊆ Ioo (s-R^2) s := Ioo_subset_Ioo (by nlinarith) le_rfl
  have hV : ball o (R/4) ⊆ ball o R := ball_subset_ball (by linarith)
  filter_upwards [Measure.ae_ae_of_ae_prod hb,ae_restrict_of_ae_restrict_of_subset hJ hg,
    ae_restrict_mem measurableSet_Ioo] with a ha hg' ha'
  have e (x : X) (hx : x ∈ ball o (R/4)) : u a x = v a x :=
    eq (show (a,x) ∈ ocyl s o R from ⟨hJ ha',hV hx⟩)
  filter_upwards [ha,ae_restrict_of_ae_restrict_of_subset hV hg',ae_restrict_mem measurableSet_ball,
    G.Γ_local (fun y => Real.log (u a y)) (fun y => Real.log (v a y)) (ball o (R/4))
      isOpen_ball (fun y hy => by rw [e y hy])] with x hx hxg hx' hxΓ
  have hm : (a,x) ∈ ocyl s o R := ⟨hJ ha',hV hx'⟩
  have heq : (fun b => u b x) =ᶠ[𝓝 a] (fun b => v b x) := by
    filter_upwards [isOpen_Ioo.mem_nhds (hJ ha')] with b hba
    exact eq (show (b,x) ∈ ocyl s o R from ⟨hba,hV hx'⟩)
  have ed : ut a x = w (a,x) := (hdu _ (sub hm)).unique ((hdv _ hm).congr_of_eventuallyEq heq)
  change g (a,x) = G.Γ (fun y => Real.log (v a y)) x at hxg
  rw [hxΓ,← hxg,ed,e x hx']
  exact hx

variable [GeodesicSpace X] [CompleteSpace F]

/-- Theorem D(c), equivalently stated with positive weak solutions and
a space-time a.e. estimate. No kernel Li–Yau input is used for the converse. -/
theorem localChar_i_iff_c_form (hrg : D.AcceptsRegular G.S) (hpo : D.AcceptsPoisson G.S)
    (hR₀ : 0 < R₀) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R₀ ^ 2) δ) ↔
    (∃ C δ : ℝ, 0 < C ∧ 1 ≤ δ ∧ G.FormLocLY D R₀ C δ) := by
  constructor
  · intro h
    obtain ⟨C,δ,_,hδ,hweak⟩ := G.local_weak_foundations hc hd hrg hpo hR₀ h
    refine ⟨max C 1,δ,lt_of_lt_of_le one_pos (le_max_right _ _),hδ,?_⟩
    intro s o R hR hRR u hu
    obtain ⟨v,w,g,hv,he,hcv,hp,hw,hdv,hm,hg,hi,hb⟩ := hweak s o R hR hRR u hu
    refine ⟨v,w,g,hv,he,hcv,hp,hw,hdv,hm,hg,hi,?_⟩
    exact hb.mono fun _ hx => hx.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rintro ⟨C,δ,hC,hδ,h⟩
  exact G.locLY_to_i hR₀ hC.le hδ (G.locLY_of_form hc hd hsol h)

end LiYau.LinkKernel
