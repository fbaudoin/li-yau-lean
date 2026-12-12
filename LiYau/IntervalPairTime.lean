import LiYau.IntervalVariance

/-! # Differentiating the variance pairing on the reflecting interval -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

noncomputable def heatJet (k : ℕ) (f : X → ℝ) (r : ℝ) (y : X) :=
  ∫ z, timeSeries k r y z * f z

lemma heatJet_cont (k : ℕ) {f : X → ℝ} (hf : Integrable f volume) :
    ContinuousOn (fun q : ℝ × X => heatJet k f q.1 q.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  change 0 < t at ht
  have hw : ∀ᶠ q : ℝ × X in 𝓝 (t,x), t/2 < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self ht))
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun q : ℝ × X => ∫ z, timeSeries k q.1 q.2 z * f z) (t,x)
  refine continuousAt_of_dominated (F := fun (q : ℝ × X) (z : X) =>
    timeSeries k q.1 q.2 z * f z)
    (hw.mono fun q h => (timeSeries_integrable k ((half_pos ht).trans h) q.2 hf).aestronglyMeasurable)
    ?_ (hf.norm.const_mul (∑' n, timeBound k (t/2) n)) ?_
  · filter_upwards [hw] with q h
    apply ae_of_all
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (timeSeries_bound k (half_pos ht) h.le q.2 z) (norm_nonneg _)
  apply ae_of_all
  intro z
  have hc := (timeSeries_continuous k).continuousAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (t,x,z) ∈ Ioi 0 ×ˢ univ from ⟨ht,mem_univ _⟩))
  have hmap : ContinuousAt (fun q : ℝ × X => (q.1,q.2,z)) (t,x) := by fun_prop
  have H := hc.comp (f := fun q : ℝ × X => (q.1,q.2,z)) hmap
  simp only [Function.comp_def] at H
  exact H.mul continuousAt_const

lemma pair_time {A B A' B' : ℝ → X → ℝ}
    (cA : ContinuousOn (fun q : ℝ × X => A q.1 q.2) (Ioi 0 ×ˢ univ))
    (cB : ContinuousOn (fun q : ℝ × X => B q.1 q.2) (Ioi 0 ×ˢ univ))
    (cA' : ContinuousOn (fun q : ℝ × X => A' q.1 q.2) (Ioi 0 ×ˢ univ))
    (cB' : ContinuousOn (fun q : ℝ × X => B' q.1 q.2) (Ioi 0 ×ˢ univ))
    (dA : ∀ r > 0, ∀ y, HasDerivAt (fun z => A z y) (A' r y) r)
    (dB : ∀ r > 0, ∀ y, HasDerivAt (fun z => B z y) (B' r y) r)
    {s t : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ y, A r y * B (t-r) y ^ 2)
      (∫ y, A' s y * B (t-s) y ^ 2 - 2 * (B' (t-s) y * (A s y * B (t-s) y))) s := by
  obtain ⟨a,ha,has⟩ := exists_between hs.1
  obtain ⟨b,hsb,hb⟩ := exists_between hs.2
  have hw := Icc_mem_nhds has hsb
  let W := Icc a b ×ˢ (univ : Set X)
  have hp (r) (hr : r ∈ Icc a b) : 0 < r ∧ 0 < t-r :=
    ⟨ha.trans_le hr.1,sub_pos.mpr (hr.2.trans_lt hb)⟩
  have m : W ⊆ Ioi (0:ℝ) ×ˢ (univ : Set X) := fun q hq => ⟨(hp _ hq.1).1,trivial⟩
  have n : MapsTo (fun q : ℝ × X => (t-q.1,q.2)) W (Ioi 0 ×ˢ univ) :=
    fun q hq => ⟨(hp _ hq.1).2,trivial⟩
  have A0 := cA.mono m
  have B0 := cB.comp (by fun_prop) n
  let D := fun r y => A' r y * B (t-r) y ^ 2 -
    2 * (B' (t-r) y * (A r y * B (t-r) y))
  have hd : ContinuousOn (fun q : ℝ × X => D q.1 q.2) W :=
    ((cA'.mono m).mul (B0.pow 2)).sub (continuousOn_const.mul ((cB'.comp (by fun_prop) n).mul (A0.mul B0)))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hd
  have hF (r) (hr : r ∈ Icc a b) : Continuous (fun y => A r y * B (t-r) y ^ 2) :=
    (A0.mul (B0.pow 2)).comp_continuous (f := fun y => (r,y)) (by fun_prop) (fun _ => ⟨hr,trivial⟩)
  have hD : Continuous (D s) := hd.comp_continuous (f := fun y => (s,y))
    (by fun_prop) (fun _ => ⟨mem_of_mem_nhds hw,trivial⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => A r y * B (t-r) y ^ 2) (F' := D)
    (bound := fun _ => C) hw (Filter.Eventually.mono hw fun r hr => (hF r hr).aestronglyMeasurable)
    ((hF s (mem_of_mem_nhds hw)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hD.aestronglyMeasurable (ae_of_all _ fun y r hr => hC (r,y) ⟨hr,trivial⟩)
    (integrable_const C) (ae_of_all _ fun y r hr => ?_)).2
  convert (dA r (hp r hr).1 y).fun_mul (((dB _ (hp r hr).2 y).comp_const_sub t r).pow 2) using 1
  simp [D]
  ring

theorem heat_pair_time {f g : X → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {s t : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ y, heat r g y * heat (t-r) f y ^ 2)
      (∫ y, heatJet 1 g s y * heat (t-s) f y ^ 2 -
        2 * (heatJet 1 f (t-s) y * (heat s g y * heat (t-s) f y))) s := by
  have d {u : X → ℝ} (hu : Integrable u volume) (l : ℝ) (hl : 0 < l) (y : X) :
      HasDerivAt (fun z => heat z u y) (heatJet 1 u l y) l := by
    simpa only [timeSeries_zero,heat,heatJet] using timeSeries_integral_deriv 0 hl y hu
  have c {u : X → ℝ} (hu : Integrable u volume) :
      ContinuousOn (fun q : ℝ × X => heat q.1 u q.2) (Ioi 0 ×ˢ univ) := by
    simpa only [heatJet,timeSeries_zero,heat] using heatJet_cont 0 hu
  exact pair_time (A := fun r => heat r g) (B := fun r => heat r f)
    (A' := heatJet 1 g) (B' := heatJet 1 f) (c hg) (c hf)
    (heatJet_cont 1 hg) (heatJet_cont 1 hf) (d hg) (d hf) hs

lemma heat_indicator {E : Set X} (hE : MeasurableSet E) (s : ℝ) (x : X) :
    heat s (E.indicator (fun _ => 1)) x = ∫ z in E, kernel s z x := by
  rw [heat,← integral_indicator hE]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases h : z ∈ E <;> simp [h,kernel_symm s x z]

theorem set_pair_time {f : X → ℝ} (hf : Integrable f volume)
    {E : Set X} (hE : MeasurableSet E) {s t : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => ∫ y, (∫ x in E, kernel r x y) * heat (t-r) f y ^ 2)
      (∫ y, heatJet 1 (E.indicator (fun _ => 1)) s y * heat (t-s) f y ^ 2 -
        2 * (heatJet 1 f (t-s) y * ((∫ x in E, kernel s x y) * heat (t-s) f y))) s := by
  have H := heat_pair_time hf ((integrable_const (1:ℝ)).indicator hE) hs
  simp only [heat_indicator hE] at H
  exact H

/-- Integration by parts for the forward and backward generator terms. -/
theorem poisson_pair {a v b d : X → ℝ} {A V : F} {B D : H}
    (ha : ⇑(form.j A) =ᵐ[volume] a) (hv : ⇑(form.j V) =ᵐ[volume] v)
    (hb : ⇑B =ᵐ[volume] b) (hd : ⇑D =ᵐ[volume] d)
    (hA : Poisson A B) (hV : Poisson V D) :
    (∫ y, b y * v y ^ 2 - 2 * (d y * (a y * v y))) =
      ∫ y, 2 * cross (fun x => a x * v x) v y - cross a (fun x => v x ^ 2) y := by
  obtain ⟨p,hp⟩ := (product_lift ha hv).1
  obtain ⟨q,hq⟩ := (product_lift hv hv).1
  have e : ⇑(form.j q) =ᵐ[volume] (fun y => v y ^ 2) := by simpa only [sq] using hq
  have eq : (fun y => B y * form.j q y) =ᵐ[volume] (fun y => b y * v y ^ 2) := hb.mul e
  have ep : (fun y => D y * form.j p y) =ᵐ[volume] (fun y => d y * (a y * v y)) := hd.mul hp
  have iq := ((Lp.memLp B).integrable_mul (Lp.memLp (form.j q))).congr eq
  have ip := ((Lp.memLp D).integrable_mul (Lp.memLp (form.j p))).congr ep
  obtain ⟨i,j⟩ := cross_energy ha e
  obtain ⟨k,l⟩ := cross_energy hv hp
  have h := hA q
  have h' := hV p
  rw [integral_congr_ae eq,j] at h
  rw [integral_congr_ae ep,l] at h'
  rw [show cross (fun x => a x * v x) v = cross v (fun x => a x * v x) from
    funext fun _ => mul_comm _ _,integral_sub iq (ip.const_mul _),
    integral_sub (k.const_mul _) i,integral_const_mul,integral_const_mul]
  linarith

end LiYau.Interval
