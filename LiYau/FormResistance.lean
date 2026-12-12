import LiYau.FormElliptic
import LiYau.FormDirichlet

/-! # A sufficient criterion for elliptic continuity from the continuous core -/

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [BorelSpace X] [μ.IsOpenPosMeasure]

/-- A local resistance bound on core elements suffices. For each ball the
constant may depend on its center and radius. This stronger criterion
does not apply to arbitrary higher-dimensional Dirichlet spaces. -/
theorem elliptic_of_resistance (hd : D.IsDirichlet)
    (hR : ∀ z : X, ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : F, ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      ⇑(D.j a) =ᵐ[μ] f → ∀ x ∈ ball z R, ∀ y ∈ ball z R,
        (f x - f y)^2 ≤ C * D.energy a a) : D.EllipticContinuity := by
  classical
  intro z R hr a _
  obtain ⟨C,hC,hb⟩ := hR z R hr
  obtain ⟨u,hu,ha⟩ := mem_closure_iff_seq_limit.mp (hd.core (a 0))
  choose f hf hs hj using hu
  obtain ⟨p,hp,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (D.j.continuous.continuousAt.tendsto.comp ha)).exists_seq_tendsto_ae
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f (p n) x) atTop (𝓝 (D.j (a 0) x)) := by
    filter_upwards [hlim,ae_all_iff.mpr hj] with x hx he
    exact hx.congr' (Eventually.of_forall fun n => he (p n))
  have : NeZero (μ.restrict (ball z R)) :=
    ⟨mt Measure.restrict_eq_zero.mp (isOpen_ball.measure_pos μ
      (show (ball z R).Nonempty from ⟨z,mem_ball_self hr⟩)).ne'⟩
  obtain ⟨y,hy,hy'⟩ := ((ae_restrict_mem (μ := μ) (measurableSet_ball (x := z) (ε := R))).and
    (ae_restrict_of_ae hpt)).exists
  have hc (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ ball z R,
      dist (f (p m) x) (f (p n) x) < ε := by
    have ht : Tendsto (fun r : ℝ => C*r^2) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ => C*r^2) := by fun_prop
      simpa using hcont.tendsto 0
    obtain ⟨δ,hδ,hd'⟩ := Metric.eventually_nhds_iff.mp
      (ht.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos he))))
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (ha.comp hp.tendsto_atTop).cauchySeq δ hδ
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy'.cauchySeq (ε/2) (half_pos he)
    refine ⟨max M N,fun m hm n hn x hx => ?_⟩
    have h₁ : dist (u (p m)) (u (p n)) < δ := hM m (le_trans (le_max_left _ _) hm)
      n (le_trans (le_max_left _ _) hn)
    have h₂ := hN m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have h₃ := hd' (show dist (dist (u (p m)) (u (p n))) 0 < δ by simpa using h₁)
    rw [dist_eq_norm,hd.graph] at h₃
    have heq : ⇑(D.j (u (p m) - u (p n))) =ᵐ[μ] (f (p m) - f (p n)) := by
      rw [map_sub]
      exact (Lp.coeFn_sub _ _).trans ((hj _).sub (hj _))
    have h₄ := hb _ _ ((hf _).sub (hf _)) ((hs _).sub (hs _)) heq x hx y hy
    simp only [Pi.sub_apply] at h₄
    rw [Real.dist_eq,abs_lt] at h₂ ⊢
    have h₅ := h₄.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg _)) hC) h₃)
    constructor <;> nlinarith
  have lim (x : X) : ∃ r : ℝ, x ∈ ball z R → Tendsto (fun n => f (p n) x) atTop (𝓝 r) := by
    by_cases hx : x ∈ ball z R
    · have h : CauchySeq (fun n => f (p n) x) := by
        refine Metric.cauchySeq_iff.mpr fun ε he => ?_
        obtain ⟨N,hN⟩ := hc ε he
        exact ⟨N,fun m hm n hn => hN m hm n hn x hx⟩
      obtain ⟨r,h'⟩ := cauchySeq_tendsto_of_complete h
      exact ⟨r,fun _ => h'⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose v hv using lim
  have hunif : TendstoUniformlyOn (fun n => f (p n)) v atTop (ball z R) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := hc (ε/2) (half_pos he)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    exact lt_of_le_of_lt (le_of_tendsto ((hv x hx).dist tendsto_const_nhds)
      ((eventually_ge_atTop N).mono fun m hm => (hN m hm n hn x hx).le)) (half_lt_self he)
  refine ⟨v,hunif.continuousOn (Frequently.of_forall fun n => (hf _).continuousOn),?_⟩
  filter_upwards [ae_restrict_of_ae hpt,ae_restrict_mem measurableSet_ball] with x hx hx'
  exact tendsto_nhds_unique hx (hv x hx')

end LiYau.FormData
