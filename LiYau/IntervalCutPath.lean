import LiYau.IntervalClassical

/-! # Continuous form lifts after spatial localization -/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace LiYau.Interval

variable {I : Set ℝ} {U : Set X} {u v : ℝ → X → ℝ} {χ : X → ℝ}

lemma continuous_cut (ho : IsOpen U) (hl : Continuous χ) (hs : tsupport χ ⊆ U)
    (hu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U)) :
    ∃ f : ℝ → C(X,ℝ), ContinuousOn f I ∧ ∀ t ∈ I, ∀ x, f t x = χ x * u t x := by
  let g : I × X → ℝ := fun q => χ q.2 * u q.1 q.2
  have H : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases h : q.2 ∈ tsupport χ
    · apply (hl.continuousAt.comp continuous_snd.continuousAt).mul
      have hc : ContinuousAt (fun z : I × X => ((z.1:ℝ),z.2)) q := by fun_prop
      apply (hu ((q.1:ℝ),q.2) ⟨q.1.property,hs h⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩)
      exact (continuous_snd.continuousAt.eventually (ho.eventually_mem (hs h))).mono
        fun z hz => ⟨z.1.property,hz⟩
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [continuous_snd.continuousAt.eventually
        ((isClosed_tsupport χ).isOpen_compl.eventually_mem h)] with z hz
      simp [g,image_eq_zero_of_notMem_tsupport hz]
  let a : C(I × X,ℝ) := ⟨g,H⟩
  classical
  refine ⟨fun t => if h : t ∈ I then a.curry ⟨t,h⟩ else 0,?_,fun t ht x => by
    simp only [dite_eq_left ht]; rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  simpa [Set.domRestrict] using a.curry.continuous

lemma weighted_continuous (w : H) :
    ∃ M : C(X,ℝ) → H, Continuous M ∧ ∀ f, ∀ᵐ x ∂volume, M f x = f x * w x := by
  let M := fun f : C(X,ℝ) => (bounded_factor f.continuous w).toLp _
  have he (f : C(X,ℝ)) : ∀ᵐ x ∂volume, M f x = f x * w x :=
    (bounded_factor f.continuous w).coeFn_toLp
  refine ⟨M,?_,he⟩
  apply LipschitzWith.continuous (K := ‖w‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm,mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (M f) (M g),he f,he g] with x e a b
  rw [e,Pi.sub_apply,a,b,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((f-g).norm_coe_le_norm x) (norm_nonneg _)

lemma cut_lift {f : X → ℝ} {k : ℝ≥0} (hl : LipschitzWith k χ) (hs : tsupport χ ⊆ U)
    (hf : localForm U f) : ∃ a : F, ⇑(form.j a) =ᵐ[volume] (fun x => χ x * f x) := by
  apply localForm_lift
  obtain ⟨c,hc⟩ := lipschitz_lift hl
  intro x _
  by_cases hx : x ∈ tsupport χ
  · obtain ⟨W,hw,hx',a,ha⟩ := hf (hs hx)
    obtain ⟨d,hd⟩ := (product_lift hc (u := c) (v := a) EventuallyEq.rfl).1
    exact ⟨W,hw,hx',d,EventuallyEq.trans (ae_restrict_of_ae hd)
      (ha.mono fun y hy => congrArg (χ y * ·) hy)⟩
  refine ⟨(tsupport χ)ᶜ,(isClosed_tsupport _).isOpen_compl,hx,0,?_⟩
  rw [map_zero]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure X)),
    ae_restrict_mem (isClosed_tsupport χ).measurableSet.compl] with y e hy
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem ClassicalOn.cut_path (h : ClassicalOn (I ×ˢ U) u v)
    (hu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U))
    (ho : IsOpen U) {k : ℝ≥0} (hl : LipschitzWith k χ) (hs : tsupport χ ⊆ U) :
    ∃ a : ℝ → F, ContinuousOn a I ∧ ∀ t ∈ I, ⇑(form.j (a t)) =ᵐ[volume]
      (fun x => χ x * u t x) := by
  obtain ⟨V,hv,hk,hv'⟩ := enlarge (isClosed_tsupport χ).isCompact ho hs
  obtain ⟨η,l,he,hs',h1⟩ := local_cutoff ho hv'
  have H (t) (ht : t ∈ I) : localForm U (u t) :=
    dx_local_form (g := spatialDeriv (u t)) ho (fun x hx => h.dx (t,x) ⟨ht,hx⟩)
      (h.cont.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hx => ⟨ht,hx⟩))
  choose! a ha using fun t ht => cut_lift hl hs (H t ht)
  obtain ⟨c,hc⟩ := lipschitz_lift hl
  obtain ⟨f,cf,ef⟩ := continuous_cut ho hl.continuous hs hu
  obtain ⟨p,cp,ep⟩ := continuous_cut (u := fun t => spatialDeriv (u t)) ho hl.continuous hs h.cont
  obtain ⟨g,cg,eg⟩ := continuous_cut ho he.continuous hs' hu
  obtain ⟨M,cm,em⟩ := weighted_continuous (grad c)
  have ej (t) (ht : t ∈ I) : form.j (a t) = embed (f t) := by
    apply Lp.ext
    filter_upwards [ha t ht,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (f t)] with x e d
    exact e.trans ((ef t ht x).symm.trans d.symm)
  have ed (t) (ht : t ∈ I) : grad (a t) = embed (p t) + M (g t) := by
    obtain ⟨b,hb⟩ := cut_lift he hs' (H t ht)
    have ee : ⇑(form.j (a t)) =ᵐ[volume] (fun x => χ x * (η x * u t x)) := by
      filter_upwards [ha t ht] with x e
      by_cases hx : x ∈ tsupport χ
      · rw [e,h1 x (hk hx),one_mul]
      simp [e,image_eq_zero_of_notMem_tsupport hx]
    have ez := grad_local c (isClosed_tsupport χ).isOpen_compl (c := 0)
      (hc.mono fun _ e hx => e.trans (image_eq_zero_of_notMem_tsupport hx))
    have ev : (fun x => η x * u t x) =ᵐ[volume.restrict V] u t :=
      (ae_restrict_mem hv.measurableSet).mono fun x hx => by dsimp; rw [h1 x hx,one_mul]
    apply Lp.ext
    filter_upwards [slopeD_form ee,(product_lift hc hb).2,slopeD_form hc,
      Lp.coeFn_add (embed (p t)) (M (g t)),em (g t),interior_ae,ez,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (p t)] with x e d r s m i z y
    change embed (p t) x = p t x at y
    rw [← e,d,r,s,Pi.add_apply,m,y,ep t ht,eg t ht]
    by_cases hx : x ∈ tsupport χ
    · have hU := hs hx
      have ht' : ContinuousOn (u t) U :=
        hu.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hy => ⟨ht,hy⟩)
      rw [slopeD_eq hv (hk hx) ev,slopeD_of_dx ho ht' (H t ht) hU i (h.dx (t,x) ⟨ht,hU⟩)]
      rfl
    simp [image_eq_zero_of_notMem_tsupport hx,z hx]
  refine ⟨a,?_,ha⟩
  have C : ContinuousOn (fun t => WithLp.toLp 2 (embed (f t),embed (p t) + M (g t))) I :=
    (WithLp.prod_continuous_toLp 2 LiYau.Interval.H LiYau.Interval.H).comp_continuousOn
      ((embed.continuous.comp_continuousOn cf).prodMk
        ((embed.continuous.comp_continuousOn cp).add (cm.comp_continuousOn cg)))
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_induced_rng.mpr
  rw [← show (I.domRestrict (fun t => WithLp.toLp 2 (embed (f t),embed (p t) + M (g t)))) =
      (Subtype.val ∘ I.domRestrict a) by
    ext1 t
    change WithLp.toLp 2 (embed (f t),embed (p t) + M (g t)) = (a t).val
    rw [← ej t t.property,← ed t t.property]; rfl]
  exact continuousOn_iff_continuous_domRestrict.mp C

end LiYau.Interval
