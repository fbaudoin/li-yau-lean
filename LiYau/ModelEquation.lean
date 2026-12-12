import LiYau.ModelForm

/-! # The integrated equation forces a zero classical derivative on Unit -/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace LiYau.Model

theorem derivative_zero_one {I : Set ℝ} (hi : IsOpen I) {v vt : ℝ → Unit → ℝ}
    (hw : D1.Weak I univ v) (hv : ContinuousOn (fun s => v s ()) I)
    (ht : ContinuousOn (fun s => vt s ()) I)
    (hd : ∀ t ∈ I, HasDerivAt (fun s => v s ()) (vt t ()) t)
    (t : ℝ) (hti : t ∈ I) : vt t () = 0 := by
  obtain ⟨a,b,_,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds hti)
  let J := Icc a b
  have hj : IsCompact J := isCompact_Icc
  have ho : IsOpen (interior J) := isOpen_interior
  have hc := ht.mono (interior_subset.trans hsub)
  suffices hh : (fun s => vt s ()) =ᵐ[(volume : Measure ℝ).restrict (interior J)] fun _ => 0 from
    Measure.eqOn_of_ae_eq hh hc continuousOn_const (by rw [ho.interior_eq]; exact subset_closure)
      (mem_interior_iff_mem_nhds.mpr hn)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hc.locallyIntegrableOn ho.measurableSet)
  intro ζ hζ _ hz
  have hs : tsupport ζ ⊆ J := hz.trans interior_subset
  have hds := (tsupport_deriv_subset (f := ζ)).trans hs
  have int {f g : ℝ → ℝ} (hf : Continuous f) (hg : ContinuousOn g I)
      (hs' : tsupport f ⊆ J) : Integrable (f * g) volume := by
    apply (ContinuousOn.integrableOn_compact hj (hf.continuousOn.mul (hg.mono hsub))
      (μ := volume)).integrable_of_forall_notMem_eq_zero
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs' x) hx)]
  simp only [smul_eq_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u := ζ) (u' := deriv ζ)
    (v := fun s => v s ()) (v' := fun s => vt s ())
    (fun x _ => ((hζ.differentiable (by simp)) x).hasDerivAt)
    (fun x hx => hd x (hsub (hs hx))) (int hζ.continuous ht hs)
    (int (hζ.continuous_deriv (by simp)) hv hds) (int hζ.continuous hv hs)]
  obtain ⟨⟨w,hw'⟩,he⟩ := ((FormData.weak_iff_tests dirichlet_one.locality isOpen_univ).mp hw).2
    J hj ordConnected_Icc hsub univ isOpen_univ (by simp) (subset_univ _)
  have he' := he w hw' ζ hζ hz 1 (test_one (mem_univ _))
  simp only [Measure.restrict_univ,int1,eval_one,mul_one] at he'
  have e (x : ℝ) : D1.energy (w x) 1 = 0 := rfl
  simp only [e,mul_zero,integral_zero] at he'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hds x) hx)])] at he'
  rw [he',neg_zero]

end LiYau.Model
