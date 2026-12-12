import LiYau.IntervalPIKernel

/-! # Time averages in the Neumann generator domain -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

lemma Poisson.inner_eq {u : F} {b : H} (h : Poisson u b) (v : F) :
    form.energy u v = -inner ℝ (form.j v) b := by
  rw [L2.inner_def]
  exact eq_neg_of_add_eq_zero_right (h v)

lemma poisson_tendsto {ι : Type} {l : Filter ι} {a : ι → F} {b : ι → H} {u : F} {v : H}
    (p : Poisson u v) (q : ∀ n, Poisson (a n) (b n))
    (ha : Tendsto (fun n => form.j (a n)) l (𝓝 (form.j u)))
    (hb : Tendsto b l (𝓝 v)) : Tendsto a l (𝓝 u) := by
  have e (n) : ‖a n - u‖^2 = ‖form.j (a n) - form.j u‖^2 -
      inner ℝ (form.j (a n) - form.j u) (b n - v) := by
    rw [graph_norm,map_sub,map_sub form.energy]
    change _ + (form.energy (a n) (a n-u) - form.energy u (a n-u)) = _
    rw [(q n).inner_eq,p.inner_eq,map_sub,inner_sub_right]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := ha.sub_const (form.j u)
  simpa [← e] using (((h.norm.pow 2).sub (h.inner (hb.sub_const v))).sqrt)

variable {T : Type} [TopologicalSpace T] {a : T → F} {b : T → H}

/-- Control the form norm by the graph norm of the generator. -/
theorem poisson_continuous (hp : ∀ t, Poisson (a t) (b t))
    (ha : Continuous fun t => form.j (a t)) (hb : Continuous b) : Continuous a := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact poisson_tendsto (hp t) hp (ha.tendsto t) (hb.tendsto t)

variable [MeasureSpace T] [IsFiniteMeasure (volume : Measure T)] [OpensMeasurableSpace T]
  [CompactSpace T]

lemma integrate_rows {K : T → X → ℝ} (hc : Continuous (Function.uncurry K))
    {u : T → H} (he : ∀ t, ⇑(u t) =ᵐ[volume] K t) :
    Continuous u ∧ ⇑(∫ t, u t) =ᵐ[volume] (fun y => ∫ t, K t y) := by
  let R : C(T × X,ℝ) := ⟨_,hc⟩
  let r := R.curry
  have E : u = fun t => embed (r t) := by
    funext t
    apply Lp.ext
    exact (he t).trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (r t)).symm
  rw [E]
  refine ⟨embed.continuous.comp r.continuous,?_⟩
  have i := r.continuous.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [embed.integral_comp_comm i]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (∫ t, r t)] with y hy
  rw [hy,ContinuousMap.integral_apply i]
  rfl

theorem poisson_average {u v : T → X → ℝ}
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (h : ∀ t, ∃ (A : F) (B : H), ⇑(form.j A) =ᵐ[volume] u t ∧
      ⇑B =ᵐ[volume] v t ∧ Poisson A B) (c : ℝ) :
    ∃ (A : F) (B : H), ⇑(form.j A) =ᵐ[volume] (fun x => c * ∫ t, u t x) ∧
      ⇑B =ᵐ[volume] (fun x => c * ∫ t, v t x) ∧ Poisson A B := by
  choose a b ha hb hp using h
  obtain ⟨ca,ea⟩ := integrate_rows (u := fun t => form.j (a t)) hu ha
  obtain ⟨cb,eb⟩ := integrate_rows hv hb
  have ia := (poisson_continuous hp ca cb).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have ib := cb.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  refine ⟨c • ∫ t, a t,c • ∫ t, b t,?_,?_,?_⟩
  · rw [map_smul,← form.j.integral_comp_comm ia]
    exact (Lp.coeFn_smul _ _).trans (ea.mono fun _ h => congrArg (c * ·) h)
  · exact (Lp.coeFn_smul _ _).trans (eb.mono fun _ h => congrArg (c * ·) h)
  intro w
  let L : H →L[ℝ] ℝ := innerSL ℝ (form.j w)
  let M := form.energy.flip w
  change L (c • ∫ t, b t) + M (c • ∫ t, a t) = 0
  rw [map_smul,map_smul,← smul_add,← L.integral_comp_comm ib,← M.integral_comp_comm ia,
    ← integral_add (L.integrable_comp ib) (M.integrable_comp ia)]
  have e : (∫ t, L (b t) + M (a t)) = 0 := integral_eq_zero_of_ae
    (ae_of_all _ fun t => hp t w)
  rw [e,smul_zero]


variable {f : X → ℝ} {s K : ℝ}

lemma jet_window (hf : Integrable f volume) (hs : 0 < s) (k : ℕ) :
    Continuous (Function.uncurry (fun r : Icc s (2*s) => heatJet k f r)) :=
  (heatJet_cont k hf).comp_continuous (f := fun q : Icc s (2*s) × X => (q.1.val,q.2))
    (by fun_prop) (fun q => ⟨hs.trans_le q.1.property.1,trivial⟩)

lemma heat_window (hf : Integrable f volume) (hs : 0 < s) :
    Continuous (Function.uncurry (fun r : Icc s (2*s) => heat r f)) := by
  have e : heatJet 0 f = fun r => heat r f := by
    funext r x
    simp only [heatJet,timeSeries_zero,heat]
  simpa only [e] using jet_window hf hs 0

lemma jet_integral (hf : Integrable f volume) (hs : 0 < s) (x : X) :
    (∫ r in s..2*s, heatJet 1 f r x) = heat (2*s) f x - heat s f x := by
  have c (k) : ContinuousOn (fun r => heatJet k f r x) (Icc s (2*s)) :=
    (heatJet_cont k hf).comp (f := fun r => (r,x)) (by fun_prop)
      fun _ h => ⟨hs.trans_le h.1,trivial⟩
  have le : s ≤ 2*s := by linarith
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => heat r f x) le
  · simpa only [heatJet,timeSeries_zero,heat] using c 0
  · intro r hr
    simpa only [heatJet,timeSeries_zero,heat] using timeSeries_integral_deriv 0 (hs.trans hr.1) x hf
  exact (c 1).intervalIntegrable_of_Icc le

noncomputable def heatAverage (s : ℝ) (f : X → ℝ) (x : X) :=
  1/s * ∫ r in s..2*s, heat r f x

attribute [local instance] Measure.Subtype.measureSpace

theorem heat_average_poisson (hf : Integrable f volume) (hs : 0 < s) :
    ∃ (A : F) (B : H), ⇑(form.j A) =ᵐ[volume] heatAverage s f ∧
      ⇑B =ᵐ[volume] (fun x => (heat (2*s) f x - heat s f x)/s) ∧ Poisson A B := by
  let : IsFiniteMeasure (volume : Measure (Icc s (2*s))) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨A,B,e,d,hp⟩ := poisson_average (heat_window hf hs) (jet_window hf hs 1)
    (fun r => heat_poisson (hs.trans_le r.property.1) hf) (1/s)
  have le : s ≤ 2*s := by linarith
  refine ⟨A,B,?_,?_,hp⟩
  · filter_upwards [e] with x hx
    rw [hx,heatAverage,integral_subtype measurableSet_Icc (fun r => heat r f x),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le le]
  filter_upwards [d] with x hx
  rw [hx,integral_subtype measurableSet_Icc (fun r => heatJet 1 f r x),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le le,jet_integral hf hs]
  ring

theorem avg_dom (hf : Integrable f volume) (hs : 0 < s)
    (hK : ∀ x, |(heat (2*s) f x - heat s f x)/s| ≤ K) :
    generatorBound (heatAverage s f) K := by
  obtain ⟨A,B,e,d,hp⟩ := heat_average_poisson hf hs
  exact ⟨A,B,e,hp,d.mono fun x hx => by rw [hx]; exact hK x⟩

end LiYau.Interval
