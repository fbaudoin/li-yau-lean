import LiYau.IntervalGeneratorCore

/-! # Local Poisson calculus and continuous representatives on the interval -/

open MeasureTheory Set Metric Filter Topology
namespace LiYau.Interval

variable {U : Set X} {f g f' g' : X → ℝ}

private lemma map_lin_ae (L : F →L[ℝ] H) (a b : F) (r s : ℝ) :
    ∀ᵐ x ∂volume, L (r • a + s • b) x = r * L a x + s * L b x := by
  rw [map_add,map_smul,map_smul]
  filter_upwards [Lp.coeFn_add (r • L a) (s • L b),Lp.coeFn_smul r (L a),
    Lp.coeFn_smul s (L b)] with x e h k
  rw [e,Pi.add_apply,h,k,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]

lemma Spatial.lin (h : Spatial U f g) (k : Spatial U f' g') (r s : ℝ) :
    Spatial U (fun x => r * f x + s * f' x) (fun x => r * g x + s * g' x) := by
  intro V hv hs
  obtain ⟨a,b,ha,hb,p,hp,p0,p1,ep⟩ := h V hv hs
  obtain ⟨c,d,hc,hd,q,hq,q0,q1,eq⟩ := k V hv hs
  refine ⟨_,_,(ha.smul r).add (hc.smul s),(hb.smul r).add (hd.smul s),
    fun t => r * p t + s * q t,(hp.const_mul r).add (hq.const_mul s),
    by simp [p0,q0],by simp [p1,q1],?_⟩
  filter_upwards [ep,eq,ae_restrict_of_ae (map_lin_ae grad a c r s),
    ae_restrict_of_ae (map_lin_ae form.j b d r s),ae_restrict_of_ae (ac_deriv_ae hp),
    ae_restrict_of_ae (ac_deriv_ae hq)] with x l m e i u v
  rw [e,l.1,m.1,((u.hasDerivAt.const_mul r).fun_add (v.hasDerivAt.const_mul s)).deriv,
    l.2,m.2,i]
  exact ⟨rfl,rfl⟩

lemma Spatial.const (U : Set X) (c : ℝ) : Spatial U (fun _ => c) (fun _ => 0) := by
  obtain ⟨a,b,ha,hb,h⟩ := generator.const c
  obtain ⟨p,hp,p0,p1,ep,ed⟩ := (poisson_iff a b).mp h
  intro V _ _
  have hz : ⇑(form.j 0) =ᵐ[volume] (fun _ => 0) := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  refine ⟨a,0,ae_restrict_of_ae ha,ae_restrict_of_ae hz,p,hp,p0,p1,ae_restrict_of_ae ?_⟩
  filter_upwards [ep,ed,hb,hz] with x e d l m
  exact ⟨e,d.trans (l.trans m.symm)⟩

lemma Spatial.congr (h : Spatial U f g) (e : ∀ᵐ x ∂volume, x ∈ U → f x = f' x) :
    Spatial U f' g := by
  intro V hv hs
  obtain ⟨a,b,ha,hb,hp⟩ := h V hv hs
  refine ⟨a,b,?_,hb,hp⟩
  unfold Matches at *
  filter_upwards [ha,ae_restrict_of_ae e,ae_restrict_mem hv.measurableSet] with x l m i
  exact l.trans (m (hs (subset_closure i)))

lemma Spatial.global (h : Spatial univ f g) : generator f g := by
  obtain ⟨a,b,ha,hb,hp⟩ := h univ isOpen_univ (subset_univ _)
  unfold Matches at ha hb
  rw [Measure.restrict_univ] at ha hb
  exact ⟨a,form.j b,ha,hb,fun v =>
    hp.parts isOpen_univ v ⟨univ,isCompact_univ,Subset.rfl,by simp⟩⟩

theorem localForm.continuous_rep (h : localForm U f) :
    ContinuousOn (precise f) U ∧ ∀ᵐ x ∂volume, x ∈ U → f x = precise f x := by
  constructor
  · intro x hx
    obtain ⟨V,hv,hxv,k⟩ := h hx
    obtain ⟨p,hp,he⟩ := k.cont
    exact (hp.continuousAt.congr ((hv.eventually_mem hxv).mono fun _ hy =>
      (precise_eq hv hp he hy).symm)).continuousWithinAt
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxU : x ∈ U := by
    by_contra hn
    exact hx fun h => absurd h hn
  obtain ⟨V,hv,hxv,k⟩ := h hxU
  obtain ⟨p,hp,he⟩ := k.cont
  refine ⟨_ ∩ V,inter_mem_nhdsWithin _ (hv.mem_nhds hxv),?_⟩
  have l : ∀ᵐ y ∂volume, y ∈ V → p y = f y := (ae_restrict_iff' hv.measurableSet).mp he
  rw [ae_iff] at l
  refine measure_mono_null (fun z hz => ?_) l
  simp only [mem_inter_iff, mem_ofPred_eq] at hz ⊢
  exact fun m => hz.1 fun _ => (m hz.2).symm.trans (precise_eq hv hp he hz.2).symm

end LiYau.Interval
