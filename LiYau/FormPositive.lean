import LiYau.FormEvolution
import LiYau.FormStrip

/-! # Strict positivity from a.e. positivity and regular comparison -/

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : LinkKernel X)
  {D : FormData G.μ F} {A Λ δ T : ℝ} {u v : ℝ → X → ℝ}
  (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
  (hc : FormData.Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
  (hr : D.AcceptsRegular G.S) (hw : D.PositiveWeak T u)
  (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ))
  (he : ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
    u q.1 q.2 = v q.1 q.2)

include hA hΛ hδ hLY hc hd hr hw hv he

/-- An earlier open box contains a point of strict positivity. Compare it
to the given point using a radius chosen from the time difference. -/
theorem form_strict_pos (t : ℝ) (ht : t ∈ Ioo 0 T) (x : X) : 0 < v t x := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  let m := (volume : Measure ℝ).prod G.μ
  let U := Ioo 0 T ×ˢ (univ : Set X)
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hp : ∀ᵐ q ∂m.restrict U, 0 < v q.1 q.2 := by
    filter_upwards [he,(ae_restrict_iff' ho.measurableSet).mpr hw.2] with q h h'
    exact h ▸ h'
  have hn : ∀ q ∈ U, 0 ≤ v q.1 q.2 := by
    have hh : (fun q : ℝ × X => max (v q.1 q.2) 0) =ᵐ[m.restrict U]
        fun q => v q.1 q.2 := hp.mono fun _ h => max_eq_left h.le
    have h := Measure.eqOn_of_ae_eq hh (hv.sup continuousOn_const) hv
      (by rw [ho.interior_eq]; exact subset_closure)
    exact fun q hq => max_eq_left_iff.mp (h hq)
  obtain ⟨r₀,C,_,hr0,_,hC,_,hphi,_⟩ := G.i_to_PHI_PE one_pos
    ⟨A+Λ,δ,by linarith,hδ,G.toHeatKernelSpace.LY_mono hLY (by linarith) (by norm_num; linarith)⟩
  let r := min r₀ (Real.sqrt t/4)
  have ht0 := ht.1
  have hT := ht.2
  have hr' : 0 < r := by unfold r; positivity
  have hrt : 9*r^2 < t := by
    have h : r ≤ Real.sqrt t/4 := min_le_right _ _
    nlinarith [Real.sq_sqrt ht0.le]
  let V := Ioo (t-2*r^2) (t-r^2) ×ˢ ball x (r/2)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_ball
  have hsub : V ⊆ U := by
    rintro q ⟨⟨h,h'⟩,_⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,mem_univ _⟩
  have hne : V.Nonempty :=
    ⟨(t-3*r^2/2,x),⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,mem_ball_self (by positivity)⟩
  have hμ : m V ≠ 0 := (hV.measure_pos _ hne).ne'
  have : NeZero (m.restrict V) := ⟨mt Measure.restrict_eq_zero.mp hμ⟩
  obtain ⟨⟨s,y⟩,hmem,hsy⟩ := ((ae_restrict_mem (μ := m) hV.measurableSet).and
    (ae_restrict_of_ae_restrict_of_subset hsub hp)).exists
  obtain ⟨hs,hs'⟩ : t-2*r^2 < s ∧ s < t-r^2 := hmem.1
  let ρ := Real.sqrt ((t-s)/2)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith)
  have hsq : ρ^2 = (t-s)/2 := Real.sq_sqrt (by nlinarith)
  have hρr : ρ ≤ r := by nlinarith
  have hy : dist y x < r/2 := mem_ball.mp hmem.2
  have hz := G.kernel_sol x (cyl t x (2*ρ)) (by
    rintro q ⟨⟨h,_⟩,_⟩
    nlinarith)
  have hcmp := SolClass.WeakSolData.compare_of_approx (hw.1.approx hc hd hr hv he)
    hphi x hρ (hρr.trans (min_le_left _ _)) (by nlinarith : 9*ρ^2 < t) hT
    (G.S.sol_affine hz 0 0) 1 0 (by
      rintro q ⟨⟨h,h'⟩,_⟩
      simpa using hn q ⟨⟨by nlinarith,h'.trans_lt hT⟩,mem_univ _⟩)
    (x := y) (by nlinarith)
  rw [show t-2*ρ^2=s by linarith] at hcmp
  simp only [one_mul,zero_mul,add_zero] at hcmp
  exact pos_of_mul_pos_right (lt_of_lt_of_le hsy hcmp) (by linarith : 0 ≤ C)

variable [Nonempty X]

theorem positive_form_representation (hT : 0 < T) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ Ioo 0 T, ∀ x,
      Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν :=
  G.representation_from_form hA hΛ hδ hLY hc hd hr hw.1 hv
    (G.form_strict_pos hA hΛ hδ hLY hc hd hr hw hv he) he hT

theorem positive_form_LY (hT : 0 < T) :
    ∃ w : ℝ → X → ℝ,
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
      ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (v t x)) ∧
        ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t :=
  G.positive_LY_from_form hA hΛ hδ hLY hc hd hr hw.1 hv
    (G.form_strict_pos hA hΛ hδ hLY hc hd hr hw hv he) he hT

end LiYau.LinkKernel
