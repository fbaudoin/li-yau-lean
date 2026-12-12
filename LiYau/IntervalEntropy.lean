import LiYau.IntervalBridge
import LiYau.LogTimeUpper

/-! # Entropy interpolation for the Neumann interval

Strict positivity allows a twice continuously differentiable transform
on the positive half-line, including unregularized logarithmic entropy.
-/

open MeasureTheory Set Filter

namespace LiYau.Interval

variable {b u : X → ℝ} {I : Set ℝ} {Φ Φ' Φ'' : ℝ → ℝ} {s t ε : ℝ}

theorem cross_chain (hi : ∀ z, u z ∈ I)
    (hd : ∀ r ∈ I, HasDerivAt Φ (Φ' r) r) (hc : ContinuousOn Φ' I)
    (h : Continuous u) (hu : localForm univ u) (b : X → ℝ) :
    ∀ᵐ z ∂volume, cross b (Φ ∘ u) z = Φ' (u z) * cross b u z := by
  filter_upwards [(slopeD_chain hi hd hc h hu).2] with z hz
  rw [cross,cross,hz]
  ring

theorem cross_prod_chain (hi : ∀ z, u z ∈ I)
    (hd : ∀ r ∈ I, HasDerivAt Φ (Φ' r) r) (hc : ContinuousOn Φ' I)
    (h : Continuous u) (hu : localForm univ u) (hb : localForm univ b) :
    ∀ᵐ z ∂volume, cross (fun w => b w * Φ (u w)) u z =
      Φ (u z) * cross b u z + b z * Φ' (u z) * gamma u z := by
  obtain ⟨hl,he⟩ := slopeD_chain hi hd hc h hu
  obtain ⟨_,hv⟩ := localForm_lift hl
  obtain ⟨_,hw⟩ := localForm_lift hb
  filter_upwards [(product_lift hw hv).2,he] with z hp hz
  change cross (fun w => b w * (Φ ∘ u) w) u z = _
  rw [cross,cross,gamma,hp,hz,Function.comp_apply]
  ring

/-- Differentiate the pairing against the backward kernel and apply the
Neumann form identity to each time derivative separately. -/
theorem phi_pair_deriv (h1 : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    (h2 : ∀ r > 0, HasDerivAt Φ' (Φ'' r) r) (hc : ContinuousOn Φ'' (Ioi 0))
    (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, kernel (t-r) y z * Φ (kernel r x z))
      (∫ z, cross (kernel (t-s) y) (fun w => Φ (kernel s x w)) z -
        cross (fun w => kernel (t-s) y w * Φ' (kernel s x w)) (kernel s x) z) s := by
  have ht := sub_pos.mpr hs.2
  have hc' : ContinuousOn Φ' (Ioi 0) :=
    fun r hr => (h2 r hr).continuousAt.continuousWithinAt
  have hu := localForm_iff.mpr (kernel_lift hs.1 x)
  have hi : ∀ z, kernel s x z ∈ Ioi (0:ℝ) := kernel_pos hs.1 x
  have h := kernel_slice hs.1 x
  obtain ⟨_,ha⟩ := localForm_lift (slopeD_chain hi h1 hc' h hu).1
  obtain ⟨_,hd⟩ := localForm_lift (slopeD_chain hi h2 hc h hu).1
  obtain ⟨_,hb⟩ := kernel_lift ht y
  obtain ⟨_,he⟩ := (product_lift hb hd).1
  obtain ⟨i,j,e⟩ := kernel_pairing hs.1 x he
  obtain ⟨i',j',e'⟩ := kernel_pairing ht y ha
  have H := weighted_time_deriv h1 hc' (φ := fun _ => 1) continuous_const x y hs
  simp only [one_mul,mul_comm (Φ _) (kernel _ _ _),mul_comm (Φ' _) (kernel _ _ _)] at H
  have symm : ∀ f g : X → ℝ, cross f g = cross g f :=
    fun _ _ => funext fun _ => mul_comm _ _
  simp only [Function.comp_def] at i j e i' j' e'
  rw [symm _ (kernel s x),integral_sub j' j]
  rw [integral_sub i i',e,e',neg_sub_neg] at H
  exact H

/-- Kernel-row interpolation for any C² transform on the positive half-line. -/
theorem phi_deriv (h1 : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    (h2 : ∀ r > 0, HasDerivAt Φ' (Φ'' r) r) (hc : ContinuousOn Φ'' (Ioi 0))
    (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, kernel (t-r) y z * Φ (kernel r x z))
      (-∫ z, kernel (t-s) y z * (Φ'' (kernel s x z) * gamma (kernel s x) z)) s := by
  have hc' : ContinuousOn Φ' (Ioi 0) :=
    fun r hr => (h2 r hr).continuousAt.continuousWithinAt
  have hu := localForm_iff.mpr (kernel_lift hs.1 x)
  have hb := localForm_iff.mpr (kernel_lift (sub_pos.mpr hs.2) y)
  have hi : ∀ z, kernel s x z ∈ Ioi (0:ℝ) := kernel_pos hs.1 x
  have h := kernel_slice hs.1 x
  refine (phi_pair_deriv h1 h2 hc x y hs).congr_deriv ?_
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [cross_chain hi h1 hc' h hu (kernel (t-s) y),
    cross_prod_chain hi h2 hc h hu hb] with z a b
  simp only [Function.comp_def] at a
  rw [a,b]
  ring

theorem ent_pair_deriv (hε : 0 ≤ ε) (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, kernel (t-r) y z * Fe ε (kernel r x z))
      (∫ z, cross (kernel (t-s) y) (fun w => Fe ε (kernel s x w)) z -
        cross (fun w => kernel (t-s) y w * Fe1 ε (kernel s x w)) (kernel s x) z) s :=
  phi_pair_deriv (fun _ hr => Fe_hasDerivAt (add_pos_of_pos_of_nonneg hr hε))
    (fun _ hr => EntropyKernel.Fe1_hasDerivAt (add_pos_of_pos_of_nonneg hr hε))
    (EntropyKernel.Fe2_continuousOn.mono (Ioi_subset_Ioi (neg_nonpos.mpr hε))) x y hs

noncomputable def entropyKernel : EntropyKernel X where
  toBridgeKernel := bridgeKernel
  ibp_kernel _ ht x y _ hr := by
    obtain ⟨_,hv⟩ := kernel_lift ht y
    exact ibp_form hv x hr
  Γb_chain _ _ _ b _ _ hu _ h hi hd hc := cross_chain hi hd hc h hu b
  Γb_prod_chain _ _ _ _ _ hb hu _ h hi hd hc := cross_prod_chain hi hd hc h hu hb
  ent_pair_deriv _ hε _ _ x y _ hs := ent_pair_deriv hε.le x y hs

/-- The entropy derivative at ε = 0, obtained directly on positive kernel rows. -/
theorem entropy_deriv (x y : X) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ z, kernel (t-r) y z * (kernel r x z * Real.log (kernel r x z)))
      (-∫ z, kernel (t-s) y z * ((kernel s x z)⁻¹ * gamma (kernel s x) z)) s := by
  apply phi_deriv (Φ := fun v => v * Real.log v) (Φ' := fun v => Real.log v + 1)
    (Φ'' := fun v => v⁻¹) _ _ _ x y hs
  · intro r hr
    simpa only [one_mul,mul_inv_cancel₀ hr.ne'] using
      (hasDerivAt_id' r).fun_mul (Real.hasDerivAt_log hr.ne')
  · exact fun _ hr => (Real.hasDerivAt_log hr.ne').add_const 1
  · exact continuousOn_id.inv₀ fun _ hr => (show (0:ℝ) < _ from hr).ne'

theorem entropy_antitone (t : ℝ) (x y : X) :
    AntitoneOn (fun r => ∫ z, kernel (t-r) y z * (kernel r x z * Real.log (kernel r x z)))
      (Ioo 0 t) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun _ hs => (entropy_deriv x y hs).continuousAt.continuousWithinAt)
    (fun _ hs => (entropy_deriv x y (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  have h := interior_subset hs
  rw [(entropy_deriv x y h).deriv]
  exact neg_nonpos.mpr (integral_nonneg fun z =>
    mul_nonneg (kernel_pos (sub_pos.mpr h.2) y z).le
      (mul_nonneg (inv_nonneg.mpr (kernel_pos h.1 x z).le) (sq_nonneg _)))

end LiYau.Interval
