import LiYau.IntervalLocalPoisson
import LiYau.IntervalMatch
import LiYau.FormCaloric

/-! # The spatial equation at every time of a smooth local form lift -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

variable {I : Set ℝ} {U V : Set X} {g : ℝ → F} {v : ℝ → X → ℝ}


private theorem abstract_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : FormData (volume : Measure X) E) (hl : D.Local) {g : ℝ → E} (hi : IsOpen I) (hw : D.Weak I U v)
    (hv : IsOpen V) (hs : closure V ⊆ U) (hc : ContDiffOn ℝ ∞ g I)
    (hg : ∀ t ∈ I, ⇑(D.j (g t)) =ᵐ[volume.restrict V] v t) (t : ℝ) (ht : t ∈ I) :
    ∀ φ, D.Test V φ → D.mass φ (deriv g t) + D.energy (g t) φ = 0 := by
  intro φ hφ
  obtain ⟨a,b,_,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds ht)
  let J := Icc a b
  have hj : IsCompact J := isCompact_Icc
  have ho : IsOpen (interior J) := isOpen_interior
  obtain ⟨f,hf,he⟩ := hw.2 J hj ordConnected_Icc hsub V hv isClosed_closure.isCompact hs
  let m := fun s => D.mass φ (g s)
  let d := fun s => D.mass φ (deriv g s)
  let e := fun s => D.energy (g s) φ
  have cm : ContinuousOn m I := (D.mass φ).continuous.comp_continuousOn hc.continuousOn
  have cd : ContinuousOn d I := (D.mass φ).continuous.comp_continuousOn
    (hc.deriv_of_isOpen hi (m := ∞) (by simp)).continuousOn
  have ce : ContinuousOn e I := (D.energy.flip φ).continuous.comp_continuousOn hc.continuousOn
  have hde : ContinuousOn (fun s => d s + e s) (interior J) :=
    (cd.add ce).mono (interior_subset.trans hsub)
  have heq : ∀ᵐ s ∂volume, s ∈ J → D.mass φ (f s) = m s ∧ D.energy (f s) φ = e s := by
    filter_upwards [hf.2] with s h hj'
    have h' := hg s (hsub hj')
    unfold EventuallyEq at h'
    rw [ae_restrict_iff' hv.measurableSet] at h'
    have eq : ∀ᵐ x ∂volume, x ∈ V → D.j (f s) x = D.j (g s) x := by
      filter_upwards [h hj',h'] with x h1 h2 hx
      exact (h1 hx).trans (h2 hx).symm
    exact ⟨FormData.mass_congr hφ eq,FormData.energy_congr hl hv hφ eq⟩
  suffices hh : (fun s => d s + e s) =ᵐ[volume.restrict (interior J)] fun _ => 0 from
    Measure.eqOn_of_ae_eq hh hde continuousOn_const (by rw [ho.interior_eq]; exact subset_closure)
      (mem_interior_iff_mem_nhds.mpr hn)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hde.locallyIntegrableOn ho.measurableSet)
  intro ζ hζ _ hz
  have hζs : tsupport ζ ⊆ J := hz.trans interior_subset
  have hds := (tsupport_deriv_subset (f := ζ)).trans hζs
  have int {p q : ℝ → ℝ} (hp : Continuous p) (hq : ContinuousOn q I)
      (hs' : tsupport p ⊆ J) : Integrable (fun s => p s * q s) volume := by
    apply (ContinuousOn.integrableOn_compact hj (hp.continuousOn.mul (hq.mono hsub))
      (μ := volume)).integrable_of_forall_notMem_eq_zero
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs' x) hx)]
  have hd : ∀ x ∈ tsupport ζ, HasDerivAt m (d x) x := fun x hx =>
    (D.mass φ).hasFDerivAt.comp_hasDerivAt x
      ((hc.differentiableOn (by simp)).differentiableAt (hi.mem_nhds (hsub (hζs hx)))).hasDerivAt
  have hh := he ζ hζ hz φ hφ
  have h : (∫ s, deriv ζ s * m s) = ∫ s, ζ s * e s := by
    refine Eq.trans (integral_congr_ae ?_) (hh.trans (integral_congr_ae ?_))
    · filter_upwards [heq] with s h
      by_cases hj' : s ∈ J
      · rw [(h hj').1]
      simp [image_eq_zero_of_notMem_tsupport (mt (@hds s) hj')]
    · filter_upwards [heq] with s h
      by_cases hj' : s ∈ J
      · rw [(h hj').2]
      simp [image_eq_zero_of_notMem_tsupport (mt (@hζs s) hj')]
  simp only [smul_eq_mul,mul_add]
  rw [integral_add (int hζ.continuous cd hζs) (int hζ.continuous ce hζs),
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := ζ) (u' := deriv ζ) (v := m) (v' := d)
      (fun x _ => ((hζ.differentiable (by simp)) x).hasDerivAt) hd
      (int hζ.continuous cd hζs) (int (hζ.continuous_deriv (by simp)) cm hds)
      (int hζ.continuous cm hζs),h,neg_add_cancel]

theorem slice_equation (hi : IsOpen I) (hw : form.Weak I U v)
    (hv : IsOpen V) (hs : closure V ⊆ U) (hc : ContDiffOn ℝ ∞ g I)
    (hg : ∀ t ∈ I, Matches V (g t) (v t)) (t : ℝ) (ht : t ∈ I) :
    LocalPoisson V (g t) (form.j (deriv g t)) := by
  intro φ hφ
  rw [← form.mass_eq]
  exact abstract_slice form dirichlet.locality hi hw hv hs hc hg t ht φ hφ

end LiYau.Interval
