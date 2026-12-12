import LiYau.IntervalKilled
import LiYau.IntervalPoincare
import LiYau.IntervalBridge

/-! # Generator bounds and survival on relative open sets -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

def generatorBound (χ : X → ℝ) (K : ℝ) : Prop :=
  ∃ (a : F) (b : H), ⇑(form.j a) =ᵐ[volume] χ ∧ Poisson a b ∧ ∀ᵐ y ∂volume, |b y| ≤ K

variable {χ : X → ℝ} {K t : ℝ} {U : Set X}

theorem generatorBound.heat_lower (h : generatorBound χ K) (hc : Continuous χ)
    (ht : 0 < t) (x : X) : χ x - t*K ≤ heat t χ x := by
  obtain ⟨a,b,ha,hp,hb⟩ := h
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have he : χ =ᵐ[volume] (fun y => min (χ y) (heat t χ y + t*K)) := by
    obtain ⟨s,hs,hs',hs''⟩ := heat_subsequence (localForm_iff.mpr ⟨a,ha⟩)
    filter_upwards [hs''] with y hy
    let g := fun r => heat r χ y + r*K
    have d (r : ℝ) (hr : 0 < r) :
        HasDerivAt g ((∫ z, kernel r y z * b z) + K) r := by
      obtain ⟨w,hw⟩ := kernel_lift hr y
      have e : (∫ z, kernel r y z * b z) = -∫ z, cross (kernel r y) χ z := by
        rw [← (cross_energy hw ha).2]
        have sym : form.energy w a = form.energy a w := by
          rw [energy_integral,energy_integral]
          exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
        rw [sym,← eq_neg_of_add_eq_zero_left (hp w)]
        exact integral_congr_ae (hw.mono fun z hz => by dsimp; rw [hz,mul_comm])
      rw [e]
      simpa [g,heat,Pi.add_def] using (ibp_form ha y hr).add ((hasDerivAt_id' r).mul_const K)
    have m : MonotoneOn g (Ioi 0) := by
      have dif : DifferentiableOn ℝ g (Ioi 0) :=
        fun r hr => (d r hr).differentiableAt.differentiableWithinAt
      apply monotoneOn_of_deriv_nonneg (convex_Ioi _) dif.continuousOn (dif.mono interior_subset)
      intro r hr
      have hpos : 0 < r := interior_subset hr
      rw [(d r hpos).deriv]
      have l := integral_mono_ae (((kernel_slice hpos y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const (-K))
        (row_integrable hpos ((Lp.memLp b).integrable (by norm_num)) y)
        (hb.mono fun z hz => mul_le_mul_of_nonneg_left (abs_le.mp hz).1 (kernel_pos hpos y z).le)
      rw [integral_mul_const,kernel_mass hpos] at l
      linarith
    apply (min_eq_left _).symm
    have lim : Tendsto (fun n => g (s n)) atTop (𝓝 (χ y)) := by
      simpa using hy.add (hs'.mul_const K)
    exact le_of_tendsto lim ((hs'.eventually (gt_mem_nhds ht)).mono fun n hn =>
      m (hs n) ht (le_of_lt hn))
  have eq := (Continuous.ae_eq_iff_eq volume hc
    (hc.min ((heat_continuous ht hi).add continuous_const))).mp he
  exact sub_le_iff_le_add.mpr (min_eq_left_iff.mp (congrFun eq x).symm)


lemma generatorBound.restrict_component (h : generatorBound χ K) (ho : IsOpen U)
    (hs : tsupport χ ⊆ U) (x : X) :
    ∃ f : X → ℝ, generatorBound f K ∧ (Continuous χ → Continuous f) ∧
      f = (connectedComponentIn U x).indicator χ := by
  let C := connectedComponentIn U x
  have oc : IsOpen C := ho.connectedComponentIn
  have od : IsOpen (U \ C) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨hy,hn⟩
    refine ⟨connectedComponentIn U y,fun z hz =>
      ⟨connectedComponentIn_subset U y hz,fun e => hn ?_⟩,ho.connectedComponentIn,
      mem_connectedComponentIn hy⟩
    unfold C at *
    rw [connectedComponentIn_eq e,← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy
  obtain ⟨V,hv,hv1,hv2⟩ := enlarge ((isClosed_tsupport χ).inter od.isClosed_compl).isCompact
    oc (fun y hy => by by_contra hn; exact hy.2 ⟨hs hy.1,hn⟩)
  obtain ⟨ρ,k,hl,hr,h1⟩ := local_cutoff oc hv2
  let η := fun z => max (min (ρ z) 1) 0
  have l : LipschitzWith _ η := (hl.min (LipschitzWith.const 1)).max (LipschitzWith.const 0)
  have he (y) (hy : y ∈ V) : η y = 1 := by simp [η,h1 y hy]
  have ez (y) (hy : y ∉ tsupport ρ) : η y = 0 := by
    simp [η,image_eq_zero_of_notMem_tsupport hy]
  have hv' (y) (hy : y ∈ tsupport χ) (e : y ∈ C) : y ∈ V :=
    hv1 ⟨hy,fun d => d.2 e⟩
  refine ⟨fun y => η y * χ y,?_,fun hc => l.continuous.mul hc,?_⟩
  · obtain ⟨a,b,ha,hp,hb⟩ := h
    obtain ⟨c,hc⟩ := lipschitz_lift l
    obtain ⟨⟨w,hw⟩,dw⟩ := product_lift hc ha
    have m := bounded_factor l.continuous b
    refine ⟨w,m.toLp _,hw,?_,?_⟩
    · intro v
      obtain ⟨⟨u,hu⟩,du⟩ := product_lift hc (v := v) (g := ⇑(form.j v)) EventuallyEq.rfl
      have ei : (∫ y, m.toLp _ y * form.j v y) = ∫ y, b y * form.j u y := by
        apply integral_congr_ae
        filter_upwards [hu,m.coeFn_toLp] with y e d
        rw [e,d]; ring
      rw [ei,(cross_energy hw (v := v) (g := ⇑(form.j v)) EventuallyEq.rfl).2,
        eq_neg_of_add_eq_zero_left (hp u),(cross_energy ha hu).2,neg_add_eq_zero]
      apply integral_congr_ae
      have z := grad_local c hv (c := 1) (hc.mono fun y e hy => e.trans (he y hy))
      have z' := grad_local c (isClosed_tsupport ρ).isOpen_compl (c := 0)
        (hc.mono fun y e hy => e.trans (ez y hy))
      have z'' := grad_local a (isClosed_tsupport χ).isOpen_compl (c := 0)
        (ha.mono fun _ e hy => e.trans (image_eq_zero_of_notMem_tsupport hy))
      filter_upwards [dw,du,z,z',z'',slopeD_form hc,slopeD_form ha] with y d e j i o sc sa
      unfold cross
      rw [d,e,sc,sa]
      by_cases hy : y ∈ tsupport χ
      · have g : grad c y = 0 := by
          by_cases H : y ∈ C
          · exact j (hv' y hy H)
          exact i (fun q => H (hr q))
        rw [g]; ring
      rw [o hy,image_eq_zero_of_notMem_tsupport hy]; ring
    filter_upwards [hb,m.coeFn_toLp] with y hy e
    rw [e,abs_mul,abs_of_nonneg (show 0 ≤ η y from le_max_right _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (max_le (min_le_right _ _) zero_le_one)).trans hy
  ext y
  by_cases hy : y ∈ C
  · rw [indicator_of_mem hy]
    by_cases hχ : y ∈ tsupport χ
    · rw [he y (hv' y hχ hy),one_mul]
    rw [image_eq_zero_of_notMem_tsupport hχ,mul_zero]
  rw [indicator_of_notMem hy,ez y (fun e => hy (hr e)),zero_mul]


theorem killed_duhamel (ho : IsOpen U) (hc : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hs : tsupport χ ⊆ U)
    (h : generatorBound χ K) (ht : 0 < t) (x : X) :
    χ x - t*K ≤ ∫ y in U, killed U t x y := by
  have hk : 0 ≤ K := by
    obtain ⟨_,b,_,_,e⟩ := h
    obtain ⟨y,hy⟩ := e.exists
    exact (abs_nonneg _).trans hy
  apply killed_mass_lower ho hc hb hk _ ht x
  intro s hpos y
  by_cases hy : y ∈ U
  · obtain ⟨f,hf,cf,ef⟩ := h.restrict_component ho hs y
    have e := hf.heat_lower (cf hc) hpos y
    rw [ef,indicator_of_mem (mem_connectedComponentIn hy)] at e
    apply le_trans e
    apply le_of_eq
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ connectedComponentIn U y
    · simp [survive,linked,hy,hz]
    simp [survive,linked,hz]
  rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from fun e => hy (hs e))]
  exact le_trans (sub_nonpos.mpr (mul_nonneg hpos.le hk))
    (integral_nonneg fun z => mul_nonneg (survive_nonneg U 0 hpos y z) (hb z).1)

end LiYau.Interval
