import LiYau.IntervalDerivativeLimit

/-! # Uniform convergence of spatial fluxes on smaller cylinders -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

noncomputable def spatialFlux (u : ℝ → X → ℝ) (q : ℝ × X) := spatialDeriv (u q.1) q.2

structure ClassicalOn (K : Set (ℝ × X)) (u v : ℝ → X → ℝ) : Prop where
  cont : ContinuousOn (spatialFlux u) K
  dx : ∀ q ∈ K, Dx (u q.1) (spatialFlux u q) q.2
  dxx : ∀ q ∈ K, Dx (spatialDeriv (u q.1)) (v q.1 q.2) q.2
  neumann : ∀ q ∈ K, q.2 = 0 ∨ q.2 = 1 → spatialFlux u q = 0

variable {s r : ℝ} {z : X} {u v : ℝ → X → ℝ}

theorem classical_cyl (_hr : 0 < r) (h : localClass.Sol (cyl s z r) u v) :
    ClassicalOn (cyl s z r) u v := by
  obtain ⟨I,U,hi,ho,hs,h⟩ := (show LocalSol _ _ _ from h)
  have H : closedBall z r ⊆ U := fun x hx =>
    (hs (show (s,x) ∈ cyl s z r from ⟨⟨by nlinarith [sq_nonneg r],le_rfl⟩,hx⟩)).2
  obtain ⟨V,hv,hv',hs'⟩ := enlarge (isCompact_closedBall _ _) ho H
  obtain ⟨w,p,q,hj⟩ := h.classical hi ho hv hs'
  have e (t) (ht : t ∈ I) : EqOn (spatialDeriv (u t)) (p t) V :=
    fun x hx => (hj.base.dx t ht x hx).value
  have E : EqOn (spatialFlux u) (fun y : ℝ × X => p y.1 y.2) (cyl s z r) :=
    fun y hy => e _ (hs hy).1 (hv' hy.2)
  refine ⟨(hj.cp.mono fun y hy => ⟨(hs hy).1,hv' hy.2⟩).congr E,?_,?_,?_⟩
  · intro y hy
    rw [E hy]
    exact hj.base.dx _ (hs hy).1 _ (hv' hy.2)
  · intro y hy
    exact (hj.base.dxx _ (hs hy).1 _ (hv' hy.2)).congr hv (hv' hy.2) (e _ (hs hy).1)
  · rintro ⟨t,x⟩ hy he
    rw [E hy]
    change x = 0 ∨ x = 1 at he
    rcases he with rfl|rfl
    · exact hj.base.left t (hs hy).1 (hv' hy.2)
    · exact hj.base.right t (hs hy).1 (hv' hy.2)

lemma flux_slope (hr : 0 < r) (h : localClass.Sol (cyl s z r) u v)
    {t : ℝ} (ht : t ∈ Icc (s-r^2) s) :
    ∀ᵐ x ∂volume.restrict (ball z r), slopeD (u t) x = spatialFlux u (t,x) := by
  have H : {t} ×ˢ ball z r ⊆ cyl s z r :=
    Set.prod_mono (singleton_subset_iff.mpr ht) ball_subset_closedBall
  have hc : ContinuousOn (u t) (ball z r) := (localClass.sol_cont h).1.comp
    (f := fun x => (t,x)) (by fun_prop) fun _ hx => H ⟨rfl,hx⟩
  filter_upwards [ae_restrict_of_ae interior_ae,ae_restrict_mem measurableSet_ball] with x hi hx
  exact slopeD_of_dx isOpen_ball hc (localClass.sol_Floc h t _ isOpen_ball H) hx hi
    ((classical_cyl hr h).dx (t,x) (H ⟨rfl,hx⟩))

lemma flux_stability {f g : ℝ → X → ℝ} {ε : ℝ} (hr : 0 < r)
    (hu : localClass.Sol (cyl s z r) u v) (hf : localClass.Sol (cyl s z r) f g)
    (hm : ∀ q ∈ cyl s z r, |u q.1 q.2 - f q.1 q.2| ≤ ε)
    (hn : ∀ q ∈ cyl s z r, |v q.1 q.2 - g q.1 q.2| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc (s-r^2) s) {x : X} (hx : x ∈ ball z (r/2)) :
    |spatialFlux u (t,x) - spatialFlux f (t,x)| ≤ 8*(ε/(r/2)+r/2*ε) := by
  have H : {t} ×ˢ ball z (2*(r/2)) ⊆ cyl s z r := by
    rw [show 2*(r/2) = r by ring]
    exact Set.prod_mono (singleton_subset_iff.mpr ht) ball_subset_closedBall
  have he := slope_stability hu hf (half_pos hr) H
    (fun y hy => hm (t,y) (H ⟨rfl,hy⟩)) (fun y hy => hn (t,y) (H ⟨rfl,hy⟩))
  let D := fun y => |spatialFlux u (t,y) - spatialFlux f (t,y)|
  let B := 8*(ε/(r/2)+r/2*ε)
  have hsub : ball z (r/2) ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
  have e : (fun y => min (D y) B) =ᵐ[volume.restrict (ball z (r/2))] D := by
    filter_upwards [he,ae_restrict_of_ae_restrict_of_subset hsub (flux_slope hr hu ht),
      ae_restrict_of_ae_restrict_of_subset hsub (flux_slope hr hf ht)] with y h h1 h2
    rw [h1,h2] at h
    exact min_eq_left h
  have hc : ContinuousOn D (ball z (r/2)) :=
    ((classical_cyl hr hu).cont.sub (classical_cyl hr hf).cont).abs.comp
      (f := fun y => (t,y)) (by fun_prop) fun y hy => ⟨ht,ball_subset_closedBall (hsub hy)⟩
  exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq e (hc.inf continuousOn_const) hc
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) hx)

end LiYau.Interval
