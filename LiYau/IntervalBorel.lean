import LiYau.IntervalCompatibility
import LiYau.IntervalEveryTime

/-! # A Borel solution class and canonical extensions from open products -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {I : Set ℝ} {U : Set X} {u v f g : ℝ → X → ℝ} {K : Set (ℝ × X)}

lemma Regular.congr (h : Regular I U u v) (hi : IsOpen I)
    (hu : ∀ t ∈ I, ∀ x ∈ U, f t x = u t x)
    (hv : ∀ t ∈ I, ∀ x ∈ U, g t x = v t x) : Regular I U f g := by
  obtain ⟨w,rfl,rfl,hw⟩ := h.1
  let z : ℕ → ℝ → X → ℝ
    | 0 => f
    | 1 => g
    | n+2 => w (n+2)
  have he (k : ℕ) (t) (ht : t ∈ I) (x) (hx : x ∈ U) : z k t x = w k t x := by
    match k with
    | 0 => exact hu t ht x hx
    | 1 => exact hv t ht x hx
    | _+2 => rfl
  refine ⟨⟨z,rfl,rfl,fun k => ⟨(hw k).1.congr (fun q hq => he k _ hq.1 _ hq.2),?_⟩⟩,?_⟩
  · intro t ht x hx
    rw [he _ _ ht _ hx]
    exact ((hw k).2 t ht x hx).congr_of_eventuallyEq
      ((hi.eventually_mem ht).mono fun s hs => he k s hs x hx)
  intro V ho hs
  obtain ⟨a,ha⟩ := h.2 V ho hs
  refine ⟨a,ha.smooth,?_,ha.equation⟩
  intro t ht
  filter_upwards [ha.matches_on t ht,ae_restrict_mem ho.measurableSet] with x e hx
  exact e.trans (hu t ht x (hs (subset_closure hx))).symm

noncomputable def zeroExtend (I : Set ℝ) (U : Set X) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  (I ×ˢ U).indicator (fun q => u q.1 q.2) (t,x)

lemma zeroExtend_eq :
    ∀ t ∈ I, ∀ x ∈ U, zeroExtend I U u t x = u t x :=
  fun _ h _ hx => indicator_of_mem (show (_,_) ∈ I ×ˢ U from ⟨h,hx⟩) _

lemma zeroExtend_meas (hi : IsOpen I) (ho : IsOpen U)
    (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U)) (t : ℝ) :
    Measurable (zeroExtend I U u t) := by
  classical
  have H : Measurable ((I ×ˢ U).indicator (fun q => u q.1 q.2)) := by
    convert hc.measurable_piecewise (continuousOn_const (c := (0:ℝ)))
      (hi.prod ho).measurableSet using 1
    ext q
    by_cases h : q ∈ I ×ˢ U <;> simp [Set.piecewise,h]
  exact H.comp (measurable_const.prodMk measurable_id)

/-- Measurability of every global spatial slice, including off the solution domain. -/
def BorelSol (K : Set (ℝ × X)) (u v : ℝ → X → ℝ) : Prop :=
  localClass.Sol K u v ∧ ∀ t, Measurable (u t) ∧ Measurable (v t)

noncomputable def borelClass : SolClass X where
  μ := volume
  Γ := gamma
  Γ_nonneg := localClass.Γ_nonneg
  Sol := BorelSol
  sol_mono h hs := ⟨localClass.sol_mono h.1 hs,h.2⟩
  sol_cont h := localClass.sol_cont h.1
  sol_affine h a c := ⟨localClass.sol_affine h.1 a c,fun t =>
    ⟨(measurable_const.mul (h.2 t).1).add measurable_const,measurable_const.mul (h.2 t).2⟩⟩
  sol_add h h' := ⟨localClass.sol_add h.1 h'.1,fun t =>
    ⟨(h.2 t).1.add (h'.2 t).1,(h.2 t).2.add (h'.2 t).2⟩⟩
  sol_dt := by
    rintro K u v ⟨h,hm⟩
    obtain ⟨w,I,U,hi,ho,hk,hr⟩ := localClass.sol_dt h
    exact ⟨zeroExtend I U w,⟨I,U,hi,ho,hk,hr.congr hi (fun _ _ _ _ => rfl)
      zeroExtend_eq⟩,fun t => ⟨(hm t).2,zeroExtend_meas hi ho hr.cont.2.1 t⟩⟩
  Poisson V a b := Spatial V a b ∧ Measurable a ∧ Measurable b
  slice h t V ho hs := ⟨localClass.slice h.1 t V ho hs,h.2 t⟩
  Floc := localForm
  Floc_zero := localClass.Floc_zero
  Floc_add := localClass.Floc_add
  Floc_smul := localClass.Floc_smul
  Γ_meas := localClass.Γ_meas
  Γ_add_le := localClass.Γ_add_le
  Γ_smul := localClass.Γ_smul
  sol_Floc h := localClass.sol_Floc h.1
  riemann h := localClass.riemann h.1
  chain_log h := localClass.chain_log h.1

theorem accepts_extension (hi : IsOpen I) (ho : IsOpen U)
    (h : form.RegularOn I U u v) (hs : K ⊆ I ×ˢ U) :
    borelClass.Sol K (zeroExtend I U u) (zeroExtend I U v) := by
  have hr : Regular I U u v := ⟨h.2.1,fun V hv hV => regular_path hi ho hv hV h⟩
  exact ⟨⟨I,U,hi,ho,hs,hr.congr hi zeroExtend_eq zeroExtend_eq⟩,fun t =>
    ⟨zeroExtend_meas hi ho hr.cont.1 t,zeroExtend_meas hi ho hr.cont.2.1 t⟩⟩

theorem borel_accepts_poisson : form.AcceptsPoisson borelClass := by
  intro z r hr a b h
  exact ⟨accepts_poisson z r hr a b h,(Lp.stronglyMeasurable _).measurable,
    (Lp.stronglyMeasurable _).measurable⟩

theorem borel_phi (R : ℝ) : borelClass.PHI R (Real.exp 2162) :=
  fun s z r hr hs u v h => regular_phi R s z r hr hs u v h.1

theorem borel_pe (R : ℝ) : borelClass.PE R 8 :=
  fun z r hr hs f g M N h => poisson_estimate R z r hr hs f g M N h.1

theorem borel_locLY (R : ℝ) : borelClass.LocLY R 5760 2 :=
  fun s z r hr hs u v h => regular_local_li_yau R s z r hr hs u v h.1

theorem borel_poisson_meas (U : Set X) (f g : X → ℝ) (h : borelClass.Poisson U f g) :
    Measurable f ∧ Measurable g := h.2

theorem borel_poisson_mono (U V : Set X) (f g : X → ℝ) (h : borelClass.Poisson U f g)
    (_ : IsOpen V) (hs : V ⊆ U) : borelClass.Poisson V f g :=
  ⟨fun W hw he => h.1 W hw (he.trans hs),h.2⟩

theorem borel_poisson_energy (U : Set X) (f g : X → ℝ) (h : borelClass.Poisson U f g)
    (ho : IsOpen U) (K : Set X) (hk : IsCompact K) (hs : K ⊆ U) :
    ∫⁻ x in K, ENNReal.ofReal (gamma f x) ∂volume < ⊤ := by
  obtain ⟨V,hv,hk',hs'⟩ := enlarge hk ho hs
  obtain ⟨a,_,ha,_⟩ := h.1 V hv hs'
  have e : (∫⁻ x in K, ENNReal.ofReal (gamma f x)) =
      ∫⁻ x in K, ENNReal.ofReal (grad a x ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hk' (slopeD_lift hv
      (show ⇑(form.j a) =ᵐ[volume.restrict V] f from ha))] with x hx
    rw [gamma,hx]
  rw [e,← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (grad a)).integrable_sq.integrableOn
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

end LiYau.Interval
