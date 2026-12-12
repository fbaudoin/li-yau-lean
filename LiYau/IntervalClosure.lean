import LiYau.IntervalPoincare

/-! # Closedness on relatively open subsets of the interval -/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace LiYau.Interval

variable {U V : Set X} {f g χ : X → ℝ} {a : F}

lemma slopeD_sub (hf : localForm U f) (hg : localForm U g) :
    ∀ᵐ x ∂volume.restrict U, slopeD (fun z => f z - g z) x = slopeD f x - slopeD g x := by
  have hd : localForm U (fun z => f z - g z) := by
    simpa [sub_eq_add_neg] using local_lin 1 (-1) hf hg
  filter_upwards [slopeD_add hd hg] with x e
  simp only [sub_add_cancel] at e
  rw [e,add_sub_cancel_right]

lemma cut_bound (hv : IsOpen V) {k : ℝ≥0} (hl : LipschitzWith k χ)
    (hs : tsupport χ ⊆ V) {M : ℝ} (hm : ∀ x, |χ x| ≤ M)
    (hf : OnPatch V f) (ha : ⇑(form.j a) =ᵐ[volume] (fun x => χ x * f x)) :
    ENNReal.ofReal (‖a‖^2) ≤
      ENNReal.ofReal (2*M^2) * (∫⁻ x in V, ENNReal.ofReal (gamma f x)) +
      ENNReal.ofReal (M^2+2*(k:ℝ)^2) * (∫⁻ x in V, ENNReal.ofReal (f x ^ 2)) := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := lipschitz_lift hl
  have hh : ⇑(form.j a) =ᵐ[volume] (fun x => χ x * form.j b x) := by
    filter_upwards [ha,(ae_restrict_iff' hv.measurableSet).mp hb] with x e d
    by_cases h : x ∈ V
    · rw [e,d h]
    simp [e,image_eq_zero_of_notMem_tsupport (mt (@hs x) h)]
  have he : ‖a‖^2 = ∫ x, form.j a x ^ 2 + grad a x ^ 2 := by
    rw [graph_norm,energy_self,norm_sq,norm_sq,integral_add
      (Lp.memLp (form.j a)).integrable_sq (Lp.memLp (grad a)).integrable_sq]
  have z : ∀ᵐ x ∂volume, x ∈ (tsupport χ)ᶜ → form.j a x = 0 :=
    ha.mono fun x e h => by simp [e,image_eq_zero_of_notMem_tsupport h,zero_mul]
  have hL : ∀ᵐ x ∂volume, gamma χ x ≤ (k:ℝ)^2 := by
    simpa using (local_lipschitz isOpen_univ hl.lipschitzOnWith).2
  have A : Integrable (fun x => form.j a x ^ 2 + grad a x ^ 2) volume := (Lp.memLp (form.j a)).integrable_sq.add (Lp.memLp (grad a)).integrable_sq
  rw [he,ofReal_integral_eq_lintegral_ofReal A (ae_of_all _ fun x => add_nonneg
    (sq_nonneg _) (sq_nonneg _)),← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_const_mul' _ _ (by finiteness),← lintegral_add_left (by
      unfold gamma; exact measurable_const.mul ((slopeD_meas f).pow_const 2).ennreal_ofReal),
    ← lintegral_indicator hv.measurableSet]
  apply lintegral_mono_ae
  filter_upwards [z,grad_local a (isClosed_tsupport χ).isOpen_compl z,ha,slopeD_form hh,
    (product_lift hc (v := b) EventuallyEq.rfl).2,hL,(ae_restrict_iff' hv.measurableSet).mp hb]
    with x e d i j m l q
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx,← j,m,q hx,slopeD_eq hv hx hb,i,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by unfold gamma; positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have H := sq_le_sq.mpr ((hm x).trans (le_abs_self M))
    unfold gamma at *
    nlinarith only [sq_nonneg (χ x * slopeD f x - f x * slopeD χ x),
      mul_le_mul_of_nonneg_right H (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_right H (sq_nonneg (slopeD f x)),
      mul_le_mul_of_nonneg_right l (sq_nonneg (f x))]
  have hn : x ∈ (tsupport χ)ᶜ := mt (@hs x) hx
  simp [e hn,d hn,hx]

variable {v : ℕ → X → ℝ} {w : X → ℝ}

def EnergyCauchy (U : Set X) (v : ℕ → X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ m,
    ∫⁻ x in U, ENNReal.ofReal (gamma (fun z => v n z - v m z) x) ≤ ENNReal.ofReal ε

lemma energy_tendsto (hf : ∀ n, localForm U (v n)) (h : EnergyCauchy U v) :
    Tendsto (fun p : ℕ × ℕ => ∫⁻ x in U,
      ENNReal.ofReal (gamma (fun z => v p.1 z - v p.2 z) x)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have H := ENNReal.tendsto_ofReal (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [ENNReal.ofReal_zero] at H
  obtain ⟨ε,hε,he⟩ := (eventually_mem_nhdsWithin.and (H.eventually (gt_mem_nhds hδ))).exists
  obtain ⟨N,hN⟩ := h ε hε
  filter_upwards [eventually_ge_atTop (N,N)] with p hp
  rcases le_total p.2 p.1 with h'|h'
  · exact (hN p.2 hp.2 p.1 h').trans he.le
  refine le_trans (le_of_eq ?_) ((hN p.1 hp.1 p.2 h').trans he.le)
  apply lintegral_congr_ae
  filter_upwards [slopeD_sub (hf p.1) (hf p.2),slopeD_sub (hf p.2) (hf p.1)] with x e d
  rw [gamma,gamma,e,d,sub_sq_comm]

lemma value_tendsto (hv : IsOpen V) (hf : ∀ n, OnPatch V (v n))
    (hb : ∃ C, ∀ n, ∀ x ∈ V, |v n x| ≤ C)
    (ht : ∀ x ∈ V, Tendsto (fun n => v n x) atTop (𝓝 (w x))) :
    Tendsto (fun p : ℕ × ℕ => ∫⁻ x in V, ENNReal.ofReal ((v p.1 x - v p.2 x)^2)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have hm (n) : AEMeasurable (v n) (volume.restrict V) := by
    obtain ⟨a,ha⟩ := hf n
    exact (Lp.stronglyMeasurable _).measurable.aemeasurable.congr ha
  have h0 : (∫⁻ _ : X in V, (0:ENNReal)) = 0 := by simp
  rw [← h0]
  apply tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ENNReal.ofReal ((C+C)^2))
  · exact Eventually.of_forall fun p => (((hm p.1).sub (hm p.2)).pow_const 2).ennreal_ofReal
  · refine Eventually.of_forall fun p => (ae_restrict_mem hv.measurableSet).mono fun x hx => ?_
    apply ENNReal.ofReal_le_ofReal
    exact sq_le_sq.mpr (((abs_sub _ _).trans (add_le_add (hC p.1 x hx) (hC p.2 x hx))).trans
      (le_abs_self _))
  · rw [lintegral_const]; finiteness
  · filter_upwards [ae_restrict_mem hv.measurableSet] with x hx
    have h1 : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ e => e.1
    have h2 : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ e => e.2
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      ((((ht x hx).comp h1).sub ((ht x hx).comp h2)).pow 2)

lemma lifted_limit (ho : IsOpen U) (hv : IsOpen V) (hs : closure V ⊆ U)
    (hf : ∀ n, localForm U (v n)) (hb : ∃ C, ∀ n, ∀ x ∈ U, |v n x| ≤ C)
    (ht : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (w x))) (h : EnergyCauchy U v) :
    ∃ (a : ℕ → F) (b : F), (∀ n, Matches V (a n) (v n)) ∧ Matches V b w ∧
      Tendsto a atTop (𝓝 b) := by
  obtain ⟨χ,k,hl,hχ,h1⟩ := local_cutoff ho hs
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuous.continuousOn
  obtain ⟨W,hw,hk,hW⟩ := enlarge (isClosed_tsupport χ).isCompact ho hχ
  have H : W ⊆ U := subset_closure.trans hW
  obtain ⟨η,_,he,hη,h2⟩ := local_cutoff ho hW
  have hp (n) : OnPatch W (v n) := by
    obtain ⟨c,hc⟩ := cut_lift he hη (hf n)
    exact ⟨c,EventuallyEq.trans (ae_restrict_of_ae hc)
      ((ae_restrict_mem hw.measurableSet).mono fun x hx => by simp [h2 x hx])⟩
  choose a ha using fun n => cut_lift hl hχ (hf n)
  have Hv := value_tendsto hw hp (by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C,fun n x hx => hC n x (H hx)⟩) (fun x hx => ht x (H hx))
  have Hg := energy_tendsto (U := W) (v := v) (fun n => H.trans (hf n)) (by
    intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨N,fun m hm n hn => (lintegral_mono_set H).trans (hN m hm n hn)⟩)
  have B := (ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (2*M^2)))
    (Or.inr (by simp)) Hg (Or.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (M^2+2*(k:ℝ)^2)))
    (Or.inr (by simp)) Hv (Or.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero,add_zero] at B
  have L : Tendsto (fun p : ℕ × ℕ => ENNReal.ofReal (‖a p.1 - a p.2‖^2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds B
      (fun _ => bot_le) ?_
    intro p
    obtain ⟨c,hc⟩ := hp p.1
    obtain ⟨d,hd⟩ := hp p.2
    apply cut_bound (a := a p.1 - a p.2) hw hl hk (fun x => hm x (mem_univ _))
      (f := fun x => v p.1 x - v p.2 x)
    · exact ⟨c-d,Matches.sub (show Matches W c _ from hc) hd⟩
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (form.j (a p.1)) (form.j (a p.2)),ha p.1,ha p.2] with x e i j
    rw [e,Pi.sub_apply,i,j,mul_sub]
  have ca : CauchySeq a := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    simpa [dist_eq_norm,ENNReal.toReal_ofReal] using
      ((ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp L).sqrt
  obtain ⟨b,hb'⟩ := cauchySeq_tendsto_of_complete ca
  have e (n) : Matches V (a n) (v n) := EventuallyEq.trans (ae_restrict_of_ae (ha n))
    ((ae_restrict_mem hv.measurableSet).mono fun x hx => by simp [h1 x hx])
  refine ⟨a,b,e,?_,hb'⟩
  obtain ⟨p,hp',ep⟩ := (tendstoInMeasure_of_tendsto_Lp
    (form.j.continuous.continuousAt.tendsto.comp hb')).exists_seq_tendsto_ae
  unfold Matches
  filter_upwards [ae_restrict_of_ae ep,ae_all_iff.mpr e,ae_restrict_mem hv.measurableSet]
    with x d i hx
  exact tendsto_nhds_unique d (((ht x (hs (subset_closure hx))).comp hp'.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (i (p n)).symm))

end LiYau.Interval
