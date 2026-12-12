import LiYau.IntervalPairTime

/-! # Integrating Neumann kernel rows in the form norm -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {t : ℝ} {f : X → ℝ}

lemma continuous_rows {K : X → X → ℝ} (hc : Continuous (Function.uncurry K))
    {u : X → H} (he : ∀ x, ⇑(u x) =ᵐ[volume] K x) :
    Continuous u ∧ ∀ f : X → ℝ, Integrable f volume →
      ⇑(∫ x, f x • u x) =ᵐ[volume] (fun y => ∫ x, K x y * f x) := by
  let R : C(X × X,ℝ) := ⟨_,hc⟩
  let r := R.curry
  have E : u = fun x => embed (r x) := by
    funext x
    apply Lp.ext
    exact (he x).trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (r x)).symm
  rw [E]
  refine ⟨embed.continuous.comp r.continuous,?_⟩
  intro f hf
  have hi : Integrable (fun x => f x • r x) volume :=
    hf.smul_of_top_left (r.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have e := embed.integral_comp_comm hi
  simp only [map_smul] at e
  rw [e]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume
    (∫ x, f x • r x)] with y hy
  rw [hy,ContinuousMap.integral_apply hi]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm (f x) (K x y))

lemma row_lifts (ht : 0 < t) :
    ∃ (a : X → F) (b : X → H), Continuous a ∧ Continuous b ∧
      (∀ x, ⇑(form.j (a x)) =ᵐ[volume] kernel t x) ∧
      (∀ x, ⇑(b x) =ᵐ[volume] timeSeries 1 t x) ∧ ∀ x, Poisson (a x) (b x) := by
  choose a b ha hb hp using kernel_poisson ht
  have e (x) : ⇑(b x) =ᵐ[volume] timeSeries 1 t x :=
    (hb x).mono fun y hy => hy.trans (kernel_hasDerivAt ht x y).deriv
  have h (k) : Continuous (Function.uncurry (timeSeries k t)) :=
    (timeSeries_continuous k).comp_continuous (f := fun p => (t,p)) (by fun_prop)
      fun p => ⟨ht,trivial⟩
  have hc : Continuous (Function.uncurry (kernel t)) := by simpa using h 0
  have cv := (continuous_rows (u := fun x => form.j (a x)) hc ha).1
  have cg : Continuous (fun x => grad (a x)) := by
    have hflux : Continuous (Function.uncurry (fun x y : X => rowFlux t x y)) := by
      change Continuous (fun p : X × X => rowFlux t p.1 p.2)
      exact (continuous_flux ht).comp (f := fun p : X × X => (p.2,p.1)) (by fun_prop)
    have he (x : X) : ⇑(grad (a x)) =ᵐ[volume] (fun y : X => rowFlux t x y) :=
      (slopeD_form (u := a x) (f := kernel t x) (ha x)).symm.trans (kernel_slope ht x)
    exact (continuous_rows (u := fun x => grad (a x)) hflux he).1
  refine ⟨a,b,?_,(continuous_rows (h 1) e).1,ha,e,hp⟩
  apply continuous_induced_rng.mpr
  exact (WithLp.prod_continuous_toLp 2 H H).comp (cv.prodMk cg)

lemma poisson_integral {a : X → F} {b : X → H} (ca : Continuous a) (cb : Continuous b)
    (hp : ∀ x, Poisson (a x) (b x)) (hf : Integrable f volume) :
    Poisson (∫ x, f x • a x) (∫ x, f x • b x) := by
  intro v
  let L : H →L[ℝ] ℝ := innerSL ℝ (form.j v)
  have e (w : H) : (∫ y, w y * form.j v y) = L w := by
    change _ = inner ℝ (form.j v) w
    rw [L2.inner_def]
    rfl
  have ia : Integrable (fun x => f x • a x) volume :=
    hf.smul_of_top_left (ca.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have ib : Integrable (fun x => f x • b x) volume :=
    hf.smul_of_top_left (cb.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let M := form.energy.flip v
  rw [e,← L.integral_comp_comm ib]
  change _ + M (∫ x, f x • a x) = 0
  rw [← M.integral_comp_comm ia,← integral_add (L.integrable_comp ib) (M.integrable_comp ia)]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro x
  have h := hp x v
  rw [e] at h
  change L (f x • b x) + M (f x • a x) = 0
  rw [map_smul,map_smul,← smul_add,show L (b x) + M (a x) = 0 from h,smul_zero]

/-- At every positive time the Neumann heat flow of integrable data
belongs to the generator domain, with generator given by the time derivative. -/
theorem heat_poisson (ht : 0 < t) (hf : Integrable f volume) :
    ∃ (A : F) (B : H), ⇑(form.j A) =ᵐ[volume] heat t f ∧
      ⇑B =ᵐ[volume] heatJet 1 f t ∧ Poisson A B := by
  obtain ⟨a,b,ca,cb,ha,hb,hp⟩ := row_lifts ht
  have h (k) : Continuous (Function.uncurry (timeSeries k t)) :=
    (timeSeries_continuous k).comp_continuous (f := fun p => (t,p)) (by fun_prop)
      fun p => ⟨ht,trivial⟩
  have hc : Continuous (Function.uncurry (kernel t)) := by simpa using h 0
  refine ⟨_,_,?_,?_,poisson_integral ca cb hp hf⟩
  · have ia : Integrable (fun x => f x • a x) volume :=
      hf.smul_of_top_left (ca.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [← form.j.integral_comp_comm ia]
    simp only [map_smul]
    filter_upwards [(continuous_rows (u := fun x => form.j (a x)) hc ha).2 f hf] with y e
    exact e.trans (integral_congr_ae (ae_of_all _ fun x =>
      congrArg (· * f x) (kernel_symm t x y)))
  filter_upwards [(continuous_rows (h 1) hb).2 f hf] with y e
  apply e.trans
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have d := kernel_hasDerivAt ht x y
  rw [show (fun r => kernel r x y) = (fun r => kernel r y x) from
    funext fun r => kernel_symm r x y] at d
  exact congrArg (· * f x) (d.unique (kernel_hasDerivAt ht y x))

end LiYau.Interval
