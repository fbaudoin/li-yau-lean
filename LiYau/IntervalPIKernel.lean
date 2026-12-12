import LiYau.IntervalDuhamel
import LiYau.IntervalJump

/-! # Local jump energy and the interval PIKernel -/

open MeasureTheory Set Filter Topology Metric
namespace LiYau.Interval

variable {U V : Set X} {f : X → ℝ} {t : ℝ}

lemma linked_constant (ho : IsOpen U) {p : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval p 0 1)
    (hz : ∀ᵐ (z : X) ∂volume.restrict U, deriv p z = 0)
    {x y : X} (h : linked U x y) : p x = p y := by
  let S := {z : X | z ∈ U ∧ p x = p z}
  let T := {z : X | z ∈ U ∧ p x ≠ p z}
  have os : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨hu,he⟩
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hu
    have l := ac_lip (x := z) (r := r) (k := 0) hp (by
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hz] with w hw
      simp [hw])
    refine ⟨r,hr,fun w hw => ⟨hs hw,he.trans ?_⟩⟩
    have d := l.dist_le_mul z (mem_ball_self hr) w hw
    simpa using d
  have ot : IsOpen T := ho.inter (isOpen_ne_fun continuous_const (acContinuous hp))
  have sub : connectedComponentIn U x ⊆ S ∪ T := by
    intro z hz
    have hu := connectedComponentIn_subset U x hz
    by_cases e : p x = p z
    · exact Or.inl ⟨hu,e⟩
    exact Or.inr ⟨hu,e⟩
  have g : connectedComponentIn U x ⊆ S :=
    IsPreconnected.subset_left_of_subset_union os ot
      (disjoint_left.mpr fun _ a b => b.2 a.2) sub
      ⟨x,mem_connectedComponentIn h.1,h.1,rfl⟩ isPreconnected_connectedComponentIn
  exact (g h.2).2

/-- Truncate the gradient, preserving increments inside each component. -/
theorem local_increments (ho : IsOpen U) (hv : IsOpen V) (hs : closure U ⊆ V)
    (hf : localForm V f) :
    ∃ (b : F) (g : X → ℝ), ⇑(form.j b) =ᵐ[volume] g ∧ Continuous g ∧
      ENNReal.ofReal (form.energy b b) = (∫⁻ x in U, ENNReal.ofReal (gamma f x)) ∧
      ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂volume.restrict U,
        linked U x y → f x - f y = g x - g y := by
  obtain ⟨χ,k,hl,hχ,h1⟩ := local_cutoff hv hs
  obtain ⟨a,ha⟩ := cut_lift hl hχ hf
  have ea : ⇑(form.j a) =ᵐ[volume.restrict U] f := by
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem ho.measurableSet] with x e hx
    rw [e,h1 x hx,one_mul]
  have m := MemLp.indicator ho.measurableSet.nullMeasurableSet (Lp.memLp (grad a))
  obtain ⟨b,hb⟩ := grad_surjective (m.toLp _)
  have eb : ⇑(grad b) =ᵐ[volume] U.indicator ⇑(grad a) := by rw [hb]; exact m.coeFn_toLp
  obtain ⟨q,hq,eq,_⟩ := representative b
  refine ⟨b,fun y => q y,eq,acContinuous hq,?_,?_⟩
  · rw [energy_self,norm_sq,ofReal_integral_eq_lintegral_ofReal
      (Lp.memLp (grad b)).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    calc
      _ = ∫⁻ x, U.indicator (fun z => ENNReal.ofReal (grad a z ^ 2)) x := by
        apply lintegral_congr_ae
        filter_upwards [eb] with x e
        by_cases hx : x ∈ U <;> simp [e,hx]
      _ = _ := by
        rw [lintegral_indicator ho.measurableSet]
        apply lintegral_congr_ae
        filter_upwards [slopeD_lift ho ea] with x e
        rw [gamma,e]
  obtain ⟨p,hp,ep,dp⟩ := representative (a-b)
  have hz : ∀ᵐ (x : X) ∂volume.restrict U, deriv p x = 0 := by
    rw [map_sub] at dp
    filter_upwards [ae_restrict_of_ae dp,ae_restrict_of_ae (Lp.coeFn_sub (grad a) (grad b)),
      ae_restrict_of_ae eb,ae_restrict_mem ho.measurableSet] with x e d l hx
    rw [e,d,Pi.sub_apply,l,indicator_of_mem hx,sub_self]
  have e : ∀ᵐ (x : X) ∂volume.restrict U, p x = f x - q x := by
    rw [map_sub] at ep
    filter_upwards [ae_restrict_of_ae ep,ae_restrict_of_ae (Lp.coeFn_sub (form.j a) (form.j b)),
      ea,ae_restrict_of_ae eq] with x i j k l
    rw [← i,j,Pi.sub_apply,k,l]
  filter_upwards [e] with x ex
  filter_upwards [e] with y ey h
  linarith [linked_constant ho hp hz h]


theorem killed_energy (ho : IsOpen U) (hv : IsOpen V) (hs : closure U ⊆ V)
    (hf : localForm V f) (ht : 0 < t) :
    (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (killed U t x y) *
      ENNReal.ofReal ((f x - f y)^2)) ≤
      ENNReal.ofReal (2*t) * ∫⁻ x in U, ENNReal.ofReal (gamma f x) := by
  obtain ⟨b,g,hb,hc,e,d⟩ := local_increments ho hv hs hf
  rw [← e,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*t)]
  apply le_trans _ (global_jump hb hc ht)
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := U)) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [d] with x dx
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := U)) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [dx] with y dy
  by_cases h : linked U x y
  · rw [dy h]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (killed_le ho ht x y)) _
  simp [killed_zero t h]

noncomputable def piKernel : PIKernel X where
  toCKernel := cKernel
  pU := killed
  pU_meas := killed_meas
  pU_nonneg := killed_nonneg
  pU_le _ ho _ ht := killed_le ho ht
  Lb := generatorBound
  duhamel _ ho _ hc hb _ hs _ h _ ht := ae_of_all _ fun x hx => by
    rw [← hx]
    exact killed_duhamel ho hc hb hs h ht x
  energy _ _ ho _ hv hs _ hf _ ht := killed_energy ho hv hs hf ht

end LiYau.Interval
