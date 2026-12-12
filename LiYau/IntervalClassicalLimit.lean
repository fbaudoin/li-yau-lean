import LiYau.IntervalFluxLimit

/-! # Closure of the interval heat equation under uniform approximation -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {s r : ℝ} {z : X} {u v : ℝ → X → ℝ} {f g : ℕ → ℝ → X → ℝ}

theorem flux_cauchy (hr : 0 < r)
    (h : ∀ᶠ n in atTop, localClass.Sol (cyl s z r) (f n) (g n))
    (hf : TendstoUniformlyOn (fun n (q : ℝ × X) => f n q.1 q.2)
      (fun q => u q.1 q.2) atTop (cyl s z r))
    (hg : TendstoUniformlyOn (fun n (q : ℝ × X) => g n q.1 q.2)
      (fun q => v q.1 q.2) atTop (cyl s z r)) :
    UniformCauchySeqOn (fun n => spatialFlux (f n)) atTop (ocyl s z (r/2)) := by
  let C := 8*(1/(r/2)+r/2)
  have hc : 0 < C := by unfold C; positivity
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  let d := ε/(2*C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨i,hi⟩ := Metric.uniformCauchySeqOn_iff.mp hf.uniformCauchySeqOn d hd
  obtain ⟨j,hj⟩ := Metric.uniformCauchySeqOn_iff.mp hg.uniformCauchySeqOn d hd
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  refine ⟨max (max i j) k,?_⟩
  rintro m hm n hn ⟨t,x⟩ ⟨ht,hx⟩
  simp only [max_le_iff] at hm hn
  have ht' : t ∈ Icc (s-r^2) s := ⟨by nlinarith [ht.1,sq_nonneg r],ht.2.le⟩
  rw [Real.dist_eq]
  have H := flux_stability (ε := d) hr (hk m hm.2) (hk n hn.2)
    (fun q hq => by rw [← Real.dist_eq]; exact (hi m hm.1.1 n hn.1.1 q hq).le)
    (fun q hq => by rw [← Real.dist_eq]; exact (hj m hm.1.2 n hn.1.2 q hq).le) ht' hx
  refine H.trans_lt ?_
  rw [show 8*(d/(r/2)+r/2*d) = C*d by unfold C; ring,
    show C*d = ε/2 by unfold d; field_simp]
  exact half_lt_self he

lemma slice_uniform {F : ℕ → ℝ × X → ℝ} {G : ℝ × X → ℝ} {I : Set ℝ}
    {V : Set X} {t : ℝ} (h : TendstoUniformlyOn F G atTop (I ×ˢ V)) (ht : t ∈ I) :
    TendstoUniformlyOn (fun n x => F n (t,x)) (fun x => G (t,x)) atTop V :=
  (h.comp (fun x => (t,x))).mono (fun _ hx => ⟨ht,hx⟩)

theorem classical_limit (hr : 0 < r)
    (h : ∀ᶠ n in atTop, localClass.Sol (cyl s z r) (f n) (g n))
    (hf : TendstoUniformlyOn (fun n (q : ℝ × X) => f n q.1 q.2)
      (fun q => u q.1 q.2) atTop (cyl s z r))
    (hg : TendstoUniformlyOn (fun n (q : ℝ × X) => g n q.1 q.2)
      (fun q => v q.1 q.2) atTop (cyl s z r)) :
    ClassicalOn (ocyl s z (r/2)) u v := by
  let O := ocyl s z (r/2)
  have hs : O ⊆ cyl s z r := (SolClass.ocyl_subset_cyl _ _ _).trans
    (cyl_mono (half_pos hr).le (half_le_self hr.le))
  have H := flux_cauchy hr h hf hg
  let p := fun q => limUnder atTop (fun n => spatialFlux (f n) q)
  have hp : TendstoUniformlyOn (fun n => spatialFlux (f n)) p atTop O :=
    H.tendstoUniformlyOn_of_tendsto fun q hq =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (H.cauchySeq hq))
  have cp := hp.continuousOn (h.mono fun _ hn => (classical_cyl hr hn).cont.mono hs).frequently
  have dx (q : ℝ × X) (hq : q ∈ O) : Dx (u q.1) (p q) q.2 := by
    have H' := slice_uniform hp hq.1
    exact dx_limit (F := fun n => f n q.1) (g := fun y => p (q.1,y)) isOpen_ball
      (fun y hy => hf.tendsto_at (hs (show (q.1,y) ∈ O from ⟨hq.1,hy⟩))) H'
      (cp.comp (f := fun y => (q.1,y)) (by fun_prop) (fun _ hy => ⟨hq.1,hy⟩))
      (h.mono fun n hn y hy => (classical_cyl hr hn).dx (q.1,y) (hs ⟨hq.1,hy⟩)) hq.2
  have e : EqOn (spatialFlux u) p O := fun q hq => (dx q hq).value
  have hu := hp.congr_right e.symm
  have cv := (hg.mono hs).continuousOn
    (h.mono fun n hn => (localClass.sol_cont hn).2.1.mono hs).frequently
  refine ⟨cp.congr e,fun q hq => by rw [e hq]; exact dx q hq,?_,?_⟩
  · intro q hq
    exact dx_limit (F := fun n => spatialDeriv (f n q.1)) (g := v q.1) isOpen_ball
      (fun y hy => hu.tendsto_at (show (q.1,y) ∈ O from ⟨hq.1,hy⟩))
      (slice_uniform (hg.mono hs) hq.1)
      (cv.comp (f := fun y => (q.1,y)) (by fun_prop) (fun _ hy => ⟨hq.1,hy⟩))
      (h.mono fun n hn y hy => (classical_cyl hr hn).dxx (q.1,y) (hs ⟨hq.1,hy⟩)) hq.2
  intro q hq he
  exact tendsto_nhds_unique (hu.tendsto_at hq) (tendsto_const_nhds.congr'
    (h.mono fun n hn => ((classical_cyl hr hn).neumann q (hs hq) he).symm))

end LiYau.Interval
