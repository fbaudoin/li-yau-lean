import LiYau.IntervalPIKernel

/-! # The chain rule for bounded Neumann generators -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {f : X → ℝ} {K L A B : ℝ} {Φ D E : ℝ → ℝ}

/-- Test the Poisson equation against the derivative of the composition
times a form test. This identifies the new generator in the weak sense. -/
theorem poisson_chain {a w : F} {b d : H}
    (hc : Continuous f) (ha : ⇑(form.j a) =ᵐ[volume] f) (hp : Poisson a b)
    (hD : ∀ t, HasDerivAt Φ (D t) t) (hE : ∀ t, HasDerivAt D (E t) t)
    (ce : Continuous E) (hw : ⇑(form.j w) =ᵐ[volume] Φ ∘ f)
    (hd : ⇑d =ᵐ[volume] fun x => D (f x) * b x + E (f x) * gamma f x) :
    Poisson w d := by
  have hf := localForm_iff.mpr ⟨a,ha⟩
  have cd : Continuous D := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have dw := (slopeD_chain (fun _ => mem_univ _) (fun t _ => hD t) cd.continuousOn hc hf).2
  obtain ⟨h,dk⟩ := slopeD_chain (fun _ => mem_univ _) (fun t _ => hE t) ce.continuousOn hc hf
  obtain ⟨k,hk⟩ := localForm_lift h
  intro v
  have hv : ⇑(form.j v) =ᵐ[volume] ⇑(form.j v) := EventuallyEq.rfl
  obtain ⟨⟨u,hu⟩,du⟩ := product_lift hk hv
  obtain ⟨i,e⟩ := cross_energy hw hv
  obtain ⟨j,l⟩ := cross_energy ha hu
  have h0 := hp u
  erw [l,← integral_add ((Lp.memLp b).integrable_mul (Lp.memLp (form.j u))) j] at h0
  erw [e,← integral_add ((Lp.memLp d).integrable_mul (Lp.memLp (form.j v))) i,← h0]
  apply integral_congr_ae
  filter_upwards [hd,hu,du,dw,dk] with x m n p q r
  simp only [Pi.mul_apply]
  rw [m,n,cross,cross,q,p,r,gamma,Function.comp_apply]
  ring

theorem generatorBound.chain (h : generatorBound f K)
    (hg : ∀ᵐ x ∂volume, gamma f x ≤ L)
    (hD : ∀ t, HasDerivAt Φ (D t) t) (hE : ∀ t, HasDerivAt D (E t) t)
    (ce : Continuous E) (ba : ∀ t, |D t| ≤ A) (bb : ∀ t, |E t| ≤ B) :
    generatorBound (Φ ∘ f) (A*K + B*L) ∧
      ∀ᵐ x ∂volume, gamma (Φ ∘ f) x ≤ A^2 * L := by
  obtain ⟨a,b,ha,hp,hb⟩ := h
  obtain ⟨p,hp',he,_⟩ := representative a
  let g : X → ℝ := fun x => p x
  have hc : Continuous g := acContinuous hp'
  have e : ⇑(form.j a) =ᵐ[volume] g := he
  have hg' : ∀ᵐ x ∂volume, gamma g x ≤ L := by
    filter_upwards [hg,slopeD_form e,slopeD_form ha] with x h j k
    rwa [gamma,j,← k]
  have cd : Continuous D := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  obtain ⟨hl,dh⟩ := gamma_chain (fun _ => mem_univ _) (fun t _ => hD t) cd.continuousOn
    hc (localForm_iff.mpr ⟨a,e⟩)
  obtain ⟨w,hw⟩ := localForm_lift hl
  have hw' : ⇑(form.j w) =ᵐ[volume] Φ ∘ f :=
    hw.trans ((e.symm.trans ha).mono fun _ eq => congrArg Φ eq)
  have pa : 0 ≤ A := (abs_nonneg _).trans (ba 0)
  have pb : 0 ≤ B := (abs_nonneg _).trans (bb 0)
  constructor
  · let d := fun x => D (g x) * b x + E (g x) * gamma g x
    have bd : ∀ᵐ x ∂volume, |d x| ≤ A*K + B*L := by
      filter_upwards [hb,hg'] with x h j
      apply le_trans (abs_add_le _ _)
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ gamma g x from sq_nonneg _)]
      exact add_le_add (mul_le_mul (ba _) h (abs_nonneg _) pa)
        (mul_le_mul (bb _) j (sq_nonneg _) pb)
    have m : MemLp d 2 volume := MemLp.of_bound
      (((cd.comp hc).aestronglyMeasurable.mul (Lp.memLp b).aestronglyMeasurable).add
        ((ce.comp hc).aestronglyMeasurable.mul ((slopeD_meas g).pow_const 2).aestronglyMeasurable))
      (A*K+B*L) (by simpa only [Real.norm_eq_abs] using bd)
    refine ⟨w,m.toLp _,hw',poisson_chain hc e hp hD hE ce hw m.coeFn_toLp,?_⟩
    filter_upwards [m.coeFn_toLp,bd] with x i j
    rwa [i]
  filter_upwards [dh,hg',slopeD_form hw,slopeD_form hw'] with x i j k l
  rw [gamma,l,← k,← gamma,i]
  exact mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) (ba (g x)) 2)
    j (sq_nonneg _) (sq_nonneg _)

end LiYau.Interval
