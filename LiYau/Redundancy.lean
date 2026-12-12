import LiYau.ThmCiv

/-!
# Redundant literature fields

Fields of the low-level structures that are consequences of other fields once the full
interface `LinkKernel` is available. They stay in the low-level structures (which are used on
their own in Sections 3–4), but for the results proved on `LinkKernel` and its extensions they
are not independent hypotheses.

* `LinkKernel.dg_avg` (in `ThmCiv.lean`): `GaussianKernel.davies_gaffney` from `dg_L2`;
* `LinkKernel.dg_short`: `ShortTimeKernel.davies_gaffney_avg` from `dg_L2` (with `F = 1_E`,
  `A = F`, symmetry of `p`, and Cauchy–Schwarz).

* `GradientKernel.mass_antitone_of`: `GradientKernel.mass_antitone` from `semigroup` and
  `mass_le_one` (Tonelli), when `X` is second countable (as in all main results; the field is
  kept because it is used in a section of `Gradients.lean` without second countability).

(`IICKernel.cons_of_compact` in `StepSix.lean` replaces a former field.)
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


set_option linter.unusedSectionVars false

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : LinkKernel X)

/-- `ShortTimeKernel.davies_gaffney_avg` from the `L²` Davies–Gaffney estimate `dg_L2`. -/
theorem dg_short (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEf : G.μ E < ⊤) (_hFf : G.μ F < ⊤) (s : ℝ) (hs : s > 0) (D : ℝ) (hD : D ≥ 0)
    (hEF : ∀ z ∈ E, ∀ w ∈ F, D ≤ dist z w) (c : ℝ)
    (hc : ∀ w ∈ F, c ≤ ∫ z in E, G.p s z w ∂G.μ) :
    c * (G.μ F).toReal ≤
      Real.sqrt ((G.μ E).toReal * (G.μ F).toReal) * Real.exp (-D ^ 2 / (4 * s)) := by
  have hmE : 0 ≤ (G.μ E).toReal := ENNReal.toReal_nonneg
  have hmF : 0 ≤ (G.μ F).toReal := ENNReal.toReal_nonneg
  have hR : 0 ≤ Real.sqrt ((G.μ E).toReal * (G.μ F).toReal) * Real.exp (-D ^ 2 / (4 * s)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  by_cases hc0 : c ≤ 0
  · have : c * (G.μ F).toReal ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hmF
    linarith
  push Not at hc0
  set ind : X → ℝ := E.indicator (fun _ => (1 : ℝ)) with hind
  have hind_m : Measurable ind := measurable_const.indicator hE
  have hsupp : ∀ᵐ z ∂G.μ, z ∉ E → ind z = 0 :=
    ae_of_all _ fun z hz => by rw [hind]; exact Set.indicator_of_notMem hz _
  have hEF' : ∀ x ∈ F, ∀ z ∈ E, D ≤ dist x z := fun x hx z hz => by
    rw [dist_comm]; exact hEF z hz x hx
  have hdg := G.dg_L2 ind hind_m F E hF hsupp D hD hEF' s hs
  have hpt : ∀ w ∈ F, c ≤ ∫ z, G.p s w z * |ind z| ∂G.μ := by
    intro w hw
    have e : (fun z => G.p s w z * |ind z|) = E.indicator (fun z => G.p s z w) := by
      funext z; by_cases hz : z ∈ E <;> simp [hind, hz, G.symm s w z]
    rw [e, integral_indicator hE]
    exact hc w hw
  have hlow : ENNReal.ofReal (c ^ 2) * G.μ F ≤
      ∫⁻ x in F, ENNReal.ofReal ((∫ z, G.p s x z * |ind z| ∂G.μ) ^ 2) ∂G.μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hF fun x hx => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hc0.le (hpt x hx) 2)
  have hL2 : ∫⁻ x, ENNReal.ofReal (ind x ^ 2) ∂G.μ = G.μ E := by
    have e : (fun x => ENNReal.ofReal (ind x ^ 2)) = E.indicator 1 := by
      funext x; by_cases hx : x ∈ E <;> simp [hind, hx]
    rw [e, lintegral_indicator_one hE]
  rw [hL2] at hdg
  have key := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf.ne)
    (hlow.trans hdg)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at key
  have hE2 : Real.exp (-D ^ 2 / (2 * s)) = Real.exp (-D ^ 2 / (4 * s)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp; ring
  rw [hE2] at key
  have hEx : 0 ≤ Real.exp (-D ^ 2 / (4 * s)) := (Real.exp_pos _).le
  generalize (G.μ E).toReal = mE at key hmE hR ⊢
  generalize (G.μ F).toReal = mF at key hmF hR ⊢
  generalize Real.exp (-D ^ 2 / (4 * s)) = Ex at key hR hEx ⊢
  -- key : c² mF ≤ Ex² mE
  have hsq : (c * mF) ^ 2 ≤ (mE * mF) * Ex ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right key hmF]
  calc c * mF = Real.sqrt ((c * mF) ^ 2) := (Real.sqrt_sq (mul_nonneg hc0.le hmF)).symm
    _ ≤ Real.sqrt ((mE * mF) * Ex ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (mE * mF) * Ex := by
        rw [Real.sqrt_mul (mul_nonneg hmE hmF), Real.sqrt_sq hEx]

end LinkKernel

namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] (G : GradientKernel X)

/-- `ofReal ∫ F ≤ ∫⁻ ofReal F` for nonnegative `F` (both cases of integrability). -/
lemma ofReal_integral_le {F : X → ℝ} (hF : ∀ z, 0 ≤ F z) :
    ENNReal.ofReal (∫ z, F z ∂G.μ) ≤ ∫⁻ z, ENNReal.ofReal (F z) ∂G.μ := by
  by_cases hi : Integrable F G.μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hF)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le

/-- **`mass_antitone` from the other fields**: `m_x(t) ≤ m_x(s)` for `0 < s ≤ t`, from
`p_t(x,y) = ∫ p_s(x,z) p_{t-s}(z,y) dμ(z)`, Tonelli and `m_z(t-s) ≤ 1`. -/
theorem mass_antitone_of (x : X) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    ∫ y, G.p t x y ∂G.μ ≤ ∫ y, G.p s x y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  set r := t - s with hr
  have hr0 : 0 < r := by linarith
  have ht : t = s + r := by ring
  have hm1 : Measurable (G.p s x) := (G.p_cont hs x).measurable
  have hm2 : Measurable fun q : X × X => G.p r q.1 q.2 :=
    (G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((r, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨hr0, mem_univ _⟩)).measurable
  have h1 : ∀ z, ∫⁻ y, ENNReal.ofReal (G.p r z y) ∂G.μ ≤ 1 := fun z => by
    rw [← ofReal_integral_eq_lintegral_ofReal (G.integrable r hr0 z)
      (ae_of_all _ fun y => (G.pos r hr0 z y).le), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (G.mass_le_one r hr0 z)
  have key : ∫⁻ y, ENNReal.ofReal (G.p t x y) ∂G.μ ≤ ∫⁻ z, ENNReal.ofReal (G.p s x z) ∂G.μ := by
    calc ∫⁻ y, ENNReal.ofReal (G.p t x y) ∂G.μ
        = ∫⁻ y, ENNReal.ofReal (∫ z, G.p s x z * G.p r z y ∂G.μ) ∂G.μ := by
          refine lintegral_congr fun y => ?_
          rw [ht, G.semigroup s hs r hr0 x y]
      _ ≤ ∫⁻ y, ∫⁻ z, ENNReal.ofReal (G.p s x z) * ENNReal.ofReal (G.p r z y) ∂G.μ ∂G.μ := by
          refine lintegral_mono fun y => (G.ofReal_integral_le fun z =>
            mul_nonneg (G.pos s hs x z).le (G.pos r hr0 z y).le).trans (le_of_eq ?_)
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_mul (G.pos s hs x z).le]
      _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (G.p s x z) * ENNReal.ofReal (G.p r z y) ∂G.μ ∂G.μ := by
          refine lintegral_lintegral_swap ?_
          exact ((ENNReal.measurable_ofReal.comp (hm1.comp measurable_snd)).mul
            (ENNReal.measurable_ofReal.comp (hm2.comp measurable_swap))).aemeasurable
      _ = ∫⁻ z, ENNReal.ofReal (G.p s x z) * ∫⁻ y, ENNReal.ofReal (G.p r z y) ∂G.μ ∂G.μ := by
          refine lintegral_congr fun z => ?_
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (hm2.comp (measurable_const.prodMk measurable_id)))
      _ ≤ ∫⁻ z, ENNReal.ofReal (G.p s x z) * 1 ∂G.μ :=
          lintegral_mono fun z => by gcongr; exact h1 z
      _ = ∫⁻ z, ENNReal.ofReal (G.p s x z) ∂G.μ := by simp only [mul_one]
  have hfin : ∫⁻ z, ENNReal.ofReal (G.p s x z) ∂G.μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (G.integrable s hs x)
      (ae_of_all _ fun y => (G.pos s hs x y).le)]
    exact ENNReal.ofReal_ne_top
  have ht0 : 0 < t := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (G.pos t ht0 x y).le)
      (G.integrable t ht0 x).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (G.pos s hs x y).le)
      (G.integrable s hs x).aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin key

end GradientKernel

end LiYau
