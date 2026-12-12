import LiYau.IntervalLink

/-! # Continuous Neumann data, approximation and compactly supported tests -/

open MeasureTheory Set Filter Topology Metric
namespace LiYau.Interval

variable {f g h k : X → ℝ} {U V : Set X}

/-- Continuous functions whose weak Neumann generator has a continuous version. -/
def NeumannCore (f : X → ℝ) : Prop := Continuous f ∧ ∃ g, Continuous g ∧ generator f g

lemma generator.slope_cont (p : generator f g) :
    ∃ q : X → ℝ, Continuous q ∧ slopeD f =ᵐ[volume] q := by
  obtain ⟨a,b,e,_,i⟩ := p
  obtain ⟨q,hq,_,_,dq,_⟩ := (poisson_iff _ _).mp i
  exact ⟨_,acContinuous hq,(slopeD_form e).trans dq⟩

lemma generator.add (p : generator f g) (q : generator h k) :
    generator (fun x => f x + h x) (fun x => g x + k x) := by
  obtain ⟨a,b,ea,eb,ha⟩ := p
  obtain ⟨c,d,ec,ed,hc⟩ := q
  refine ⟨a+c,b+d,?_,(Lp.coeFn_add _ _).trans (eb.add ed),?_⟩
  · rw [map_add]
    exact (Lp.coeFn_add _ _).trans (ea.add ec)
  intro v
  let L : H →L[ℝ] ℝ := innerSL ℝ (form.j v)
  change L (b+d) + form.energy (a+c) v = 0
  rw [map_add,map_add form.energy]
  have i : L b + form.energy a v = 0 := ha v
  have j : L d + form.energy c v = 0 := hc v
  change L b + L d + (form.energy a v + form.energy c v) = 0
  linarith

lemma generator.scale (p : generator f g) (r : ℝ) :
    generator (fun x => r * f x) (fun x => r * g x) := by
  obtain ⟨a,b,ea,eb,ha⟩ := p
  refine ⟨r • a,r • b,?_,?_,?_⟩
  · rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (ea.mono fun _ i => congrArg (r * ·) i)
  · exact (Lp.coeFn_smul _ _).trans (eb.mono fun _ i => congrArg (r * ·) i)
  intro v
  let L : H →L[ℝ] ℝ := innerSL ℝ (form.j v)
  let M := form.energy.flip v
  change L (r • b) + M (r • a) = 0
  rw [map_smul,map_smul,← smul_add,show L b + M a = 0 from ha v,smul_zero]

lemma generator.const (c : ℝ) : generator (fun _ => c) (fun _ => 0) := by
  have h : generator (fun _ => 1) (fun _ => 0) := by
    refine ⟨mode 0,(-rate 0) • form.j (mode 0),?_,?_,mode_poisson 0⟩
    · simpa [Filter.EventuallyEq,cosine,freq] using mode_value 0
    simp [rate,freq]
    exact Lp.coeFn_zero ℝ 2 (volume : Measure X)
  simpa using h.scale c

lemma NeumannCore.product (p : NeumannCore f) (q : NeumannCore h) :
    NeumannCore (fun x => f x * h x) := by
  obtain ⟨cf,g,cg,i⟩ := p
  obtain ⟨ch,k,ck,j⟩ := q
  obtain ⟨u,cu,eu⟩ := i.slope_cont
  obtain ⟨v,cv,ev⟩ := j.slope_cont
  refine ⟨cf.mul ch,fun x => f x*k x + h x*g x + 2*(u x*v x),by fun_prop,
    (i.product j).congr EventuallyEq.rfl ?_⟩
  filter_upwards [eu,ev] with x a b
  rw [cross,a,b]

lemma NeumannCore.bound (p : NeumannCore f) :
    ∃ K : ℝ, 0 ≤ K ∧ generatorBound f K := by
  obtain ⟨_,g,cg,a,b,ea,eb,hp⟩ := p
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  exact ⟨K,(norm_nonneg _).trans (hK 0 trivial),a,b,ea,hp,
    eb.mono fun x e => by rw [e]; exact hK x trivial⟩

lemma cosine_core (n : ℕ) : NeumannCore (cosMap n) := by
  refine ⟨(cosMap n).continuous,fun x => -rate n * cosMap n x,by fun_prop,
    mode n,_,mode_value n,?_,mode_poisson n⟩
  exact (Lp.coeFn_smul _ _).trans ((mode_value n).mono fun _ i => congrArg (-rate n * ·) i)

lemma polynomial_core {p : C(X,ℝ)} (hp : p ∈ polynomials) : NeumannCore p := by
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨n,rfl⟩ := hx; exact cosine_core n
  | zero => exact ⟨continuous_const,_,continuous_const,generator.const 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,_,b,p⟩ := hx
    obtain ⟨c,_,d,q⟩ := hy
    exact ⟨a.add c,_,b.add d,p.add q⟩
  | smul r x _ hx =>
    obtain ⟨a,_,b,p⟩ := hx
    exact ⟨continuous_const.mul a,_,continuous_const.mul b,p.scale r⟩

theorem core_dense (cf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ p, NeumannCore p ∧ ∀ x, |p x - f x| < ε := by
  let F : C(X,ℝ) := ⟨f,cf⟩
  have h : F ∈ closure (polynomials : Set C(X,ℝ)) := by
    change F ∈ polynomials.topologicalClosure
    rw [cos_dense]
    trivial
  obtain ⟨p,hp,e⟩ := Metric.mem_closure_iff.mp h ε he
  rw [dist_comm,dist_eq_norm] at e
  exact ⟨p,polynomial_core hp,fun x => ((p-F).norm_coe_le_norm x).trans_lt e⟩


theorem NeumannCore.transition_comp (p : NeumannCore f) :
    NeumannCore (transition ∘ f) := by
  obtain ⟨cf,g,cg,i⟩ := p
  obtain ⟨q,cq,eq⟩ := i.slope_cont
  obtain ⟨a,b,ea,eb,hp⟩ := i
  let D := deriv transition
  let E := deriv D
  have c : ContDiff ℝ 1 D := transition_smooth.deriv'
  have ce : Continuous E := c.continuous_deriv le_rfl
  have d (r) : HasDerivAt transition (D r) r :=
    (transition_smooth.differentiable (by norm_num) r).hasDerivAt
  have e (r) : HasDerivAt D (E r) r := (c.differentiable (by norm_num) r).hasDerivAt
  have l := (slopeD_chain (fun _ => mem_univ _) (fun r _ => d r) c.continuous.continuousOn
    cf (localForm_iff.mpr ⟨a,ea⟩)).1
  obtain ⟨w,hw⟩ := localForm_lift l
  let k := fun x => D (f x) * g x + E (f x) * q x ^ 2
  have ck : Continuous k :=
    ((c.continuous.comp cf).mul cg).add ((ce.comp cf).mul (cq.pow 2))
  have m := ck.memLp_of_hasCompactSupport (μ := volume) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨transition_smooth.continuous.comp cf,k,ck,w,m.toLp k,hw,m.coeFn_toLp,
    poisson_chain cf ea hp d e ce hw ?_⟩
  filter_upwards [m.coeFn_toLp,eq,eb] with x i j k'
  rw [i,gamma,j,k']

theorem core_cutoff (ho : IsOpen U) (hs : closure V ⊆ U) :
    ∃ χ : X → ℝ, NeumannCore χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ V, χ x = 1) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨ρ,_,hl,hρ,h1⟩ := local_cutoff ho hs
  obtain ⟨p,hp,e⟩ := core_dense hl.continuous (by norm_num : (0:ℝ) < 1/4)
  refine ⟨_,hp.transition_comp,Subset.trans (closure_mono ?_) hρ,?_,
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩⟩
  · intro x hx
    by_contra hn
    have z : ρ x = 0 := not_not.mp hn
    exact hx (transition_zero (by linarith [(abs_lt.mp (e x)).2]))
  intro x hx
  exact transition_one (by linarith [(abs_lt.mp (e x)).1,h1 x hx])

theorem core_dense_on (cf : Continuous f) (ho : IsOpen U) (hs : tsupport f ⊆ U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p, NeumannCore p ∧ tsupport p ⊆ U ∧ ∀ x, |p x - f x| < ε := by
  obtain ⟨V,_,h,h'⟩ := enlarge (isClosed_tsupport f).isCompact ho hs
  obtain ⟨χ,c,j,k,b⟩ := core_cutoff ho h'
  obtain ⟨p,q,d⟩ := core_dense cf he
  refine ⟨_,c.product q,tsupport_mul_subset_left.trans j,fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · rw [k x (h hx),one_mul]
    exact d x
  have z := image_eq_zero_of_notMem_tsupport hx
  have l := d x
  rw [z,sub_zero] at l
  rw [z,sub_zero,abs_mul,abs_of_nonneg (b x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b x).2).trans_lt l

lemma generator.support (p : generator f g) (cg : Continuous g) :
    tsupport g ⊆ tsupport f := by
  let W := (tsupport f)ᶜ
  have ho : IsOpen W := (isClosed_tsupport f).isOpen_compl
  have h := p.locality ho (c := 0) (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  have e : EqOn g (fun _ => 0) W := Measure.eqOn_of_ae_eq h cg.continuousOn
    continuousOn_const (by rw [ho.interior_eq]; exact subset_closure)
  exact closure_minimal (fun x hx => by by_contra hn; exact hx (e hn)) (isClosed_tsupport _)

end LiYau.Interval
