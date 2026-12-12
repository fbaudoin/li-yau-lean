import LiYau.IntervalCutKernel
import LiYau.IntervalBorel

/-! # The Neumann generator on representatives and localization by products -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

def generator (f g : X → ℝ) : Prop :=
  ∃ (a : F) (b : H), ⇑(form.j a) =ᵐ[volume] f ∧ ⇑b =ᵐ[volume] g ∧ Poisson a b

variable {f g χ h : X → ℝ} {U : Set X}

lemma generator.congr (p : generator f g) (e : f =ᵐ[volume] χ) (d : g =ᵐ[volume] h) :
    generator χ h := by
  obtain ⟨a,b,i,j,hp⟩ := p
  exact ⟨a,b,i.trans e,j.trans d,hp⟩

lemma generator.memLp (p : generator f g) : MemLp f 2 volume ∧ MemLp g 2 volume := by
  obtain ⟨a,b,i,j,_⟩ := p
  exact ⟨(Lp.memLp (form.j a)).ae_eq i,(Lp.memLp b).ae_eq j⟩

lemma generatorBound_iff {K : ℝ} : generatorBound f K ↔
    ∃ g, generator f g ∧ Measurable g ∧ ∀ᵐ x ∂volume, |g x| ≤ K := by
  constructor
  · rintro ⟨a,b,ha,hp,hb⟩
    exact ⟨b,⟨a,b,ha,EventuallyEq.rfl,hp⟩,(Lp.stronglyMeasurable b).measurable,hb⟩
  rintro ⟨g,⟨a,b,ha,hb,hp⟩,_,hK⟩
  refine ⟨a,b,ha,hp,?_⟩
  filter_upwards [hb,hK] with x e d
  rwa [e]

lemma generator.locality (p : generator f g) (ho : IsOpen U) {c : ℝ}
    (e : ∀ x ∈ U, f x = c) : ∀ᵐ x ∂volume.restrict U, g x = 0 := by
  obtain ⟨a,b,ha,hb,hp⟩ := p
  obtain ⟨q,hq,_,_,dq,db⟩ := (poisson_iff a b).mp hp
  obtain ⟨v,hv,dv⟩ := of_ac hq db
  have z := grad_local a ho (c := c) (ha.mono fun x i hx => i.trans (e x hx))
  have z' := grad_local v ho (c := 0) (by
    filter_upwards [z,hv,dq] with x i j k hx
    rw [j,← k,i hx])
  rw [dv] at z'
  rw [ae_restrict_iff' ho.measurableSet]
  filter_upwards [z',hb] with x i j hx
  exact j.symm.trans (i hx)

lemma form_factor {a : F} (ha : ⇑(form.j a) =ᵐ[volume] f) (b : H) :
    MemLp (fun x => f x * b x) 2 volume := by
  obtain ⟨q,hq,e,_⟩ := representative a
  exact (bounded_factor (acContinuous hq) b).ae_eq
    ((EventuallyEq.trans (EventuallyEq.symm e) ha).mono fun _ i => congrArg (· * _) i)

lemma generator.cross_memLp (p : generator χ h) {a : F} (ha : ⇑(form.j a) =ᵐ[volume] f) :
    MemLp (cross χ f) 2 volume := by
  obtain ⟨u,b,hu,_,hp⟩ := p
  obtain ⟨q,hq,_,_,e,_⟩ := (poisson_iff u b).mp hp
  apply (bounded_factor (acContinuous hq) (grad a)).ae_eq
  filter_upwards [slopeD_form hu,slopeD_form ha,e] with x i j k
  rw [cross,i,j,k]

theorem generator.product_local (p : generator χ h) (hs : tsupport χ ⊆ U)
    {a : F} {b : H} (ha : ⇑(form.j a) =ᵐ[volume] f) (hb : ⇑b =ᵐ[volume] g)
    (hp : LocalPoisson U a b) :
    generator (fun x => χ x * f x) (fun x => χ x * g x + f x * h x + 2 * cross χ f x) := by
  have m := p.cross_memLp ha
  obtain ⟨u,d,hu,hd,hq⟩ := p
  obtain ⟨⟨w,hw⟩,dw⟩ := product_lift hu ha
  have mm : MemLp (fun x => χ x * g x + f x * h x + 2 * cross χ f x) 2 volume := by
    apply (((form_factor hu b).add (form_factor ha d)).add (m.const_mul (2:ℝ))).ae_eq
    filter_upwards [hb,hd] with x i j
    simp [i,j]
  refine ⟨w,mm.toLp _,hw,mm.coeFn_toLp,?_⟩
  intro v
  have hv : ⇑(form.j v) =ᵐ[volume] ⇑(form.j v) := EventuallyEq.rfl
  obtain ⟨⟨r,hr⟩,dr⟩ := product_lift hu hv
  obtain ⟨⟨s,hs'⟩,ds⟩ := product_lift ha hv
  have t : form.Test U r := by
    refine ⟨tsupport χ,(isClosed_tsupport χ).isCompact,hs,?_⟩
    filter_upwards [hr] with x i hx
    rw [i,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have e := hp r t
  have l := hq s
  obtain ⟨ir,er⟩ := cross_energy ha hr
  obtain ⟨is',es⟩ := cross_energy hu hs'
  obtain ⟨iw,ew⟩ := cross_energy hw hv
  have i := ((Lp.memLp b).integrable_mul (Lp.memLp (form.j r)))
  have j := ((Lp.memLp d).integrable_mul (Lp.memLp (form.j s)))
  erw [er,← integral_add i ir] at e
  erw [es,← integral_add j is'] at l
  have z := congrArg₂ (· + ·) e l
  erw [zero_add,← integral_add (i.add ir) (j.add is')] at z
  erw [ew,← integral_add ((Lp.memLp (mm.toLp _)).integrable_mul (Lp.memLp (form.j v))) iw,← z]
  apply integral_congr_ae
  filter_upwards [mm.coeFn_toLp,hb,hd,hr,hs',dr,ds,dw] with x y i' j' r' s' u' v' w'
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [y,i',j',r',s',cross,cross,cross,cross,u',v',w']
  ring


theorem generator.product (p : generator χ h) (q : generator f g) :
    generator (fun x => χ x * f x) (fun x => χ x * g x + f x * h x + 2 * cross χ f x) := by
  obtain ⟨_,_,a,b,e⟩ := q
  exact p.product_local (subset_univ _) a b (fun v _ => e v)

theorem generator.spatial_product (p : generator χ h) (ho : IsOpen U)
    (hs : tsupport χ ⊆ U) (hf : Spatial U f g) :
    generator (fun x => χ x * f x) (fun x => χ x * g x + f x * h x + 2 * cross χ f x) := by
  obtain ⟨V,hv,hk,hv'⟩ := enlarge (isClosed_tsupport χ).isCompact ho hs
  obtain ⟨a,d,ha,hd,flux⟩ := hf V hv hv'
  have e : ⇑(form.j a) =ᵐ[volume] ⇑(form.j a) := EventuallyEq.rfl
  have j : ⇑(form.j d) =ᵐ[volume] ⇑(form.j d) := EventuallyEq.rfl
  have l := p.product_local hk e j (flux.parts hv)
  have he : ⇑(form.j a) =ᵐ[volume.restrict V] f := ha
  have z := p.locality (isClosed_tsupport χ).isOpen_compl (c := 0)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨u,_,hu,_⟩ := p
  have dz := grad_local u (isClosed_tsupport χ).isOpen_compl (c := 0)
    (hu.mono fun _ eq hx => eq.trans (image_eq_zero_of_notMem_tsupport hx))
  rw [ae_restrict_iff' (isClosed_tsupport χ).isOpen_compl.measurableSet] at z
  unfold Matches Filter.EventuallyEq at ha hd
  rw [ae_restrict_iff' hv.measurableSet] at ha hd
  apply l.congr
  · filter_upwards [ha] with x i
    by_cases hx : x ∈ tsupport χ
    · rw [i (hk hx)]
    simp [image_eq_zero_of_notMem_tsupport hx]
  filter_upwards [ha,hd,z,dz,slopeD_form hu] with x i j' k m n
  by_cases hx : x ∈ tsupport χ
  · rw [i (hk hx),j' (hk hx),cross,cross,slopeD_eq hv (hk hx) he]
  simp [image_eq_zero_of_notMem_tsupport hx,k hx,cross,n,m hx]

end LiYau.Interval
