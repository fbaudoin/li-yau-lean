import LiYau.IIToI

/-!
# Corollary `bounded-time-change` (paper, Section 6.7, `sec:time-change`)

Let `h` be Borel with `0 < a ≤ h ≤ b`. The time-changed form is `(𝓔, 𝓕)` on `L²(X, h²μ)`; its
energy density is `Γ_h(f) = h⁻²Γ(f)`, its local domain and its weakly harmonic functions are
those of the original form, and its intrinsic distance satisfies `a d ≤ d_h ≤ b d`
(paper, (time-change-form) and (time-change-balls)).

Both forms are modelled as `IIKernel`s, on types `X` (distance `d`) and `Y` (distance `d_h`),
linked by a measurable equivalence `e : X ≃ᵐ Y` (the identity of the underlying set); see
`TimeChange`. The heat kernel of the time-changed form and its literature fields (the fields of
`IIKernel Y`) are hypotheses, as for the original form (paper: Lemma `kernel-from-VD-PI`).

* `TimeChange.doubling`, `poincare`, `cheng_yau`: condition (ii) of Theorem C transfers from
  scale `R₀` to scale `aR₀`;
* `TimeChange.ii_transfer`: the three together;
* `TimeChange.LY_transfer`: **Corollary `bounded-time-change`**: `LY` at scale `R₀` for the
  original kernel gives `LY` at scale `aR₀` for the time-changed kernel.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

set_option linter.unusedSectionVars false

/-- A bounded time change between two `IIKernel`s (paper, Section 6.7, `sec:time-change`). The fields are the
paper's (time-change-form) and (time-change-balls); `h` is taken with `a ≤ h ≤ b` everywhere
(it may be modified on a `μ`-null set). -/
structure TimeChange {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] {sx sy : PoissonScope} (G : IIKernel X sx) (H : IIKernel Y sy) where
  /-- The identity of the underlying set, from `(X, d)` to `(X, d_h)`. -/
  e : X ≃ᵐ Y
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  /-- (time-change-balls): `a d ≤ d_h ≤ b d`. -/
  dist_lower : ∀ x x' : X, a * dist x x' ≤ dist (e x) (e x')
  dist_upper : ∀ x x' : X, dist (e x) (e x') ≤ b * dist x x'
  h : X → ℝ
  h_meas : Measurable h
  h_lower : ∀ x, a ≤ h x
  h_upper : ∀ x, h x ≤ b
  /-- `μ_h = h² μ`. -/
  μ_eq : H.μ = (G.μ.withDensity fun x => ENNReal.ofReal (h x ^ 2)).map e
  /-- (time-change-form): `Γ_h(f) = h⁻² Γ(f)`. -/
  Γ_eq : ∀ f : Y → ℝ, ∀ᵐ x ∂G.μ, H.Γ f (e x) = G.Γ (f ∘ e) x / h x ^ 2
  /-- Same local form domain. -/
  Floc_iff : ∀ (U : Set Y) (f : Y → ℝ), H.Floc U f ↔ G.Floc (e ⁻¹' U) (f ∘ e)
  /-- Same weakly harmonic functions (the weak equation `𝓔(u, φ) = 0` does not involve `μ`). -/
  harm_iff : ∀ (U : Set Y) (u : Y → ℝ),
    H.S.Poisson U u (fun _ => 0) ↔ G.S.Poisson (e ⁻¹' U) (u ∘ e) (fun _ => 0)

namespace TimeChange

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y]
  {sx sy : PoissonScope} {G : IIKernel X sx} {H : IIKernel Y sy} (T : TimeChange G H)

theorem hb : 0 < T.b := lt_of_lt_of_le T.ha T.hab

theorem h_pos (x : X) : 0 < T.h x := lt_of_lt_of_le T.ha (T.h_lower x)

theorem continuous_e : Continuous T.e := by
  refine (LipschitzWith.of_dist_le_mul (K := T.b.toNNReal) fun x x' => ?_).continuous
  rw [Real.coe_toNNReal _ T.hb.le]; exact T.dist_upper x x'

theorem preimage_ball (x : X) (ρ : ℝ) : T.e ⁻¹' ball (T.e x) ρ ⊆ ball x (ρ / T.a) := by
  intro z hz
  rw [mem_preimage, mem_ball] at hz; rw [mem_ball, lt_div_iff₀ T.ha, mul_comm]
  exact (T.dist_lower z x).trans_lt hz

theorem ball_preimage (x : X) (ρ : ℝ) : ball x (ρ / T.b) ⊆ T.e ⁻¹' ball (T.e x) ρ := by
  intro z hz
  rw [mem_ball, lt_div_iff₀ T.hb, mul_comm] at hz; rw [mem_preimage, mem_ball]
  exact (T.dist_upper z x).trans_lt hz

theorem closedBall_preimage (x : X) (ρ : ℝ) :
    closedBall x ρ ⊆ T.e ⁻¹' closedBall (T.e x) (T.b * ρ) := by
  intro z hz
  rw [mem_closedBall] at hz; rw [mem_preimage, mem_closedBall]
  exact (T.dist_upper z x).trans (mul_le_mul_of_nonneg_left hz T.hb.le)

theorem ball_image (x : X) (ρ : ℝ) : ball x ρ ⊆ T.e ⁻¹' ball (T.e x) (T.b * ρ) := by
  intro z hz
  rw [mem_ball] at hz; rw [mem_preimage, mem_ball]
  exact (T.dist_upper z x).trans_lt (mul_lt_mul_of_pos_left hz T.hb)

theorem locFinite {scope : PoissonScope} (G : IIKernel X scope) : IsLocallyFiniteMeasure G.μ :=
  ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩

theorem dens_meas : Measurable fun x => ENNReal.ofReal (T.h x ^ 2) :=
  ENNReal.measurable_ofReal.comp (T.h_meas.pow_const 2)

/-- `μ_h(S) = ∫_{e⁻¹S} h² dμ`. -/
theorem μH_apply (S : Set Y) :
    H.μ S = ∫⁻ x in T.e ⁻¹' S, ENNReal.ofReal (T.h x ^ 2) ∂G.μ := by
  have := locFinite G
  rw [T.μ_eq, MeasurableEquiv.map_apply, withDensity_apply']

theorem μH_le (S : Set Y) : H.μ S ≤ ENNReal.ofReal (T.b ^ 2) * G.μ (T.e ⁻¹' S) := by
  rw [T.μH_apply, ← setLIntegral_const]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  exact pow_le_pow_left₀ (T.h_pos x).le (T.h_upper x) 2

theorem le_μH (S : Set Y) : ENNReal.ofReal (T.a ^ 2) * G.μ (T.e ⁻¹' S) ≤ H.μ S := by
  rw [T.μH_apply, ← setLIntegral_const]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  exact pow_le_pow_left₀ T.ha.le (T.h_lower x) 2

theorem μ_le_μH (S : Set Y) : G.μ (T.e ⁻¹' S) ≤ ENNReal.ofReal (1 / T.a ^ 2) * H.μ S := by
  have ha2 : 0 < T.a ^ 2 := by have := T.ha; positivity
  calc G.μ (T.e ⁻¹' S) = ENNReal.ofReal (1 / T.a ^ 2) *
        (ENNReal.ofReal (T.a ^ 2) * G.μ (T.e ⁻¹' S)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel ha2.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl (T.le_μH S)

/-- `G.μ`-a.e. statements along `e` give `H.μ`-a.e. statements. -/
theorem ae_H {P : Y → Prop} (hP : ∀ᵐ x ∂G.μ, P (T.e x)) : ∀ᵐ y ∂H.μ, P y := by
  rw [ae_iff] at hP ⊢
  refine le_antisymm ((T.μH_le _).trans ?_) bot_le
  have : T.e ⁻¹' {y | ¬P y} = {x | ¬P (T.e x)} := rfl
  rw [this, hP, mul_zero]

/-- `∫_S F dμ_h = ∫_{e⁻¹S} h² F∘e dμ`. -/
theorem lintegral_H {S : Set Y} (hS : MeasurableSet S) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in S, F y ∂H.μ =
      ∫⁻ x in T.e ⁻¹' S, ENNReal.ofReal (T.h x ^ 2) * F (T.e x) ∂G.μ := by
  rw [T.μ_eq, MeasurableEquiv.restrict_map, lintegral_map_equiv,
    restrict_withDensity (T.e.measurable hS)]
  exact lintegral_withDensity_eq_lintegral_mul _ T.dens_meas (hF.comp T.e.measurable)

/-- **Doubling** for `μ_h` at scale `aR₀`, with constant
`(b/a)² c² e^{4 log c · 2b/a}`. -/
noncomputable def cH (c : ℝ) : ℝ :=
  (T.b / T.a) ^ 2 * (c ^ 2 * Real.exp (4 * Real.log c * (2 * T.b / T.a)))

theorem one_le_cH {c : ℝ} (hc : 1 ≤ c) : 1 ≤ T.cH c := by
  have h1 : 1 ≤ (T.b / T.a) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ T.ha, one_mul]; exact T.hab)
  have h2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have h3 : 1 ≤ Real.exp (4 * Real.log c * (2 * T.b / T.a)) :=
    Real.one_le_exp (by have := Real.log_nonneg hc; have := T.ha; have := T.hb; positivity)
  unfold cH; nlinarith [mul_le_mul h2 h3 zero_le_one (by linarith)]

theorem doubling {R0 c : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) :
    ∀ (y : Y) (r : ℝ), 0 < r → r ≤ T.a * R0 →
      H.μ (ball y (2 * r)) ≤ ENNReal.ofReal (T.cH c) * H.μ (ball y r) := by
  intro y r hr hrR
  obtain ⟨x, rfl⟩ := T.e.surjective y
  have ha := T.ha; have hb := T.hb
  have hsR : r / T.b ≤ R0 := by
    rw [div_le_iff₀ hb]
    calc r ≤ T.a * R0 := hrR
      _ ≤ R0 * T.b := by
        have : 0 ≤ R0 := by
          by_contra hneg; push Not at hneg; nlinarith
        nlinarith [T.hab]
  have hv := rev_vol1 G.μ (fun y x t ht => geo_step y x t ht) hc hD x (s := r / T.b)
    (by positivity) hsR (R := 2 * r / T.a) (by positivity)
  rw [show 2 * r / T.a / (r / T.b) = 2 * T.b / T.a by field_simp] at hv
  set K := c ^ 2 * Real.exp (4 * Real.log c * (2 * T.b / T.a)) with hK
  calc H.μ (ball (T.e x) (2 * r)) ≤ ENNReal.ofReal (T.b ^ 2) * G.μ (T.e ⁻¹' ball (T.e x) (2 * r)) :=
        T.μH_le _
    _ ≤ ENNReal.ofReal (T.b ^ 2) * G.μ (ball x (2 * r / T.a)) :=
        mul_le_mul' le_rfl (measure_mono (T.preimage_ball x _))
    _ ≤ ENNReal.ofReal (T.b ^ 2) * (ENNReal.ofReal K * G.μ (ball x (r / T.b))) :=
        mul_le_mul' le_rfl hv
    _ ≤ ENNReal.ofReal (T.b ^ 2) * (ENNReal.ofReal K * G.μ (T.e ⁻¹' ball (T.e x) r)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono (T.ball_preimage x r)))
    _ ≤ ENNReal.ofReal (T.b ^ 2) * (ENNReal.ofReal K *
          (ENNReal.ofReal (1 / T.a ^ 2) * H.μ (ball (T.e x) r))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (T.μ_le_μH _))
    _ = ENNReal.ofReal (T.cH c) * H.μ (ball (T.e x) r) := by
        have hK0 : 0 ≤ K := by positivity
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [cH, ← hK, div_pow]; field_simp

/-- **Cheng–Yau** for the time-changed form at scale `aR₀`, constant `2(b/a)C`. -/
theorem cheng_yau {R0 C : ℝ} (hR0 : 0 < R0) (_hC : 0 ≤ C) (hCY : G.CY R0 C) :
    H.CY (T.a * R0) (2 * (T.b / T.a) * C) := by
  intro o r hr hrR u hP hcu hpos
  have ha := T.ha; have hb := T.hb
  set ρ := r / (2 * T.b) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R0 := by
    rw [hρ, div_le_iff₀ (by positivity)]; nlinarith [T.hab]
  have hPG := (T.harm_iff _ u).1 hP
  have hcont : Continuous T.e := T.continuous_e
  -- the local estimate along `e`
  have hloc : ∀ᵐ x ∂G.μ, T.e x ∈ ball o r →
      Real.sqrt (G.Γ ((fun y => Real.log (u y)) ∘ T.e) x) ≤ C / ρ := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxo : T.e x ∈ ball o r := by
      by_contra hn; exact hx fun h => absurd h hn
    refine ⟨_ ∩ ball x ρ, inter_mem_nhdsWithin _ (ball_mem_nhds x hρ0), ?_⟩
    have hsub : ball x (2 * ρ) ⊆ T.e ⁻¹' ball o (2 * r) := by
      intro z hz
      have h1 : 2 * ρ = r / T.b := by rw [hρ]; field_simp
      rw [h1] at hz
      have h2 := T.ball_preimage x r hz
      rw [mem_preimage, mem_ball] at h2 ⊢
      rw [mem_ball] at hxo
      linarith [dist_triangle (T.e z) (T.e x) o]
    have hPx := G.Poisson_mono _ _ _ _ hPG isOpen_ball hsub
    have hCYx := hCY x ρ hρ0 hρR (u ∘ T.e) hPx
      (hcu.comp hcont.continuousOn (fun z hz => hsub hz)) (fun z hz => hpos _ (hsub hz))
    rw [ae_iff] at hCYx
    refine measure_mono_null (fun z hz => ?_) hCYx
    simp only [mem_inter_iff, mem_ofPred_eq] at hz ⊢
    exact fun h => hz.1 fun _ => h hz.2
  refine T.ae_H ?_
  filter_upwards [hloc, T.Γ_eq (fun y => Real.log (u y))] with x hx hΓ hxo
  rw [hΓ, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (T.h_pos x).le]
  have hq : C / ρ = 2 * T.b * C / r := by rw [hρ]; field_simp
  have hs := hx hxo
  rw [hq] at hs
  calc Real.sqrt (G.Γ ((fun y => Real.log (u y)) ∘ ⇑T.e) x) / T.h x
      ≤ Real.sqrt (G.Γ ((fun y => Real.log (u y)) ∘ ⇑T.e) x) / T.a :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha (T.h_lower x)
    _ ≤ 2 * T.b * C / r / T.a := div_le_div_of_nonneg_right hs ha.le
    _ = 2 * (T.b / T.a) * C / r := by field_simp

/-- `f ∈ L¹(μ_h|_S)` gives `f ∘ e ∈ L¹(μ|_{e⁻¹S})` (`h ≥ a`). -/
theorem integrableOn_comp {S : Set Y} (hS : MeasurableSet S) {f : Y → ℝ}
    (hf : IntegrableOn f S H.μ) : IntegrableOn (f ∘ T.e) (T.e ⁻¹' S) G.μ := by
  have h1 : Integrable (f ∘ T.e)
      ((G.μ.withDensity fun x => ENNReal.ofReal (T.h x ^ 2)).restrict (T.e ⁻¹' S)) := by
    have h := hf
    unfold IntegrableOn at h
    rw [T.μ_eq, MeasurableEquiv.restrict_map] at h
    exact (integrable_map_equiv T.e f).1 h
  have hle : G.μ.restrict (T.e ⁻¹' S) ≤ ENNReal.ofReal (1 / T.a ^ 2) •
      (G.μ.withDensity fun x => ENNReal.ofReal (T.h x ^ 2)).restrict (T.e ⁻¹' S) := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply ht, Measure.restrict_apply ht,
      withDensity_apply _ (ht.inter (T.e.measurable hS))]
    have ha2 : 0 < T.a ^ 2 := by have := T.ha; positivity
    calc G.μ (t ∩ T.e ⁻¹' S) = ENNReal.ofReal (1 / T.a ^ 2) *
          (ENNReal.ofReal (T.a ^ 2) * G.μ (t ∩ T.e ⁻¹' S)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel ha2.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          rw [← setLIntegral_const]
          exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ T.ha.le (T.h_lower x) 2)
  exact (h1.smul_measure ENNReal.ofReal_ne_top).mono_measure hle

/-- `ε = 1/(8λ)`, `λ = b/a`. -/
noncomputable def epsT : ℝ := 1 / (8 * (T.b / T.a))

/-- The constant `M` of Lemma `remove-dilation` for `μ_h`. -/
noncomputable def MT (c : ℝ) : ℝ :=
  T.cH c ^ 2 * Real.exp (4 * Real.log (T.cH c) * 3) *
    (T.cH c * T.epsT ^ (-Real.logb 2 (T.cH c)))

/-- The constant `D` of Lemma `remove-dilation` for `μ_h`. -/
noncomputable def DT (c : ℝ) : ℝ := T.cH c ^ 2 * Real.exp (4 * Real.log (T.cH c) * 4)

/-- The `(2,2)`-Poincaré constant of the time-changed form. -/
noncomputable def CPH (c CP : ℝ) : ℝ :=
  64 * (2 * (T.b / T.a) * Real.sqrt (max CP 0)) ^ 2 * (T.MT c * T.DT c)

set_option maxHeartbeats 2000000 in
/-- **The `(2,2)`-Poincaré inequality** for the time-changed form at scale `aR₀`: the original
inequality on `B(x, s/a) ⊇ B_h(x, s)` gives the dilated inequality with `λ = b/a`, and
Lemma `remove-dilation` (with doubling for `μ_h`) removes the dilation. -/
theorem poincare {R0 c CP : ℝ} (hR0 : 0 < R0) (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hP : PoincR0 G.μ G.Γ G.Floc R0 CP) :
    PoincR0 H.μ H.Γ H.Floc (T.a * R0) (T.CPH c CP) := by
  intro o r hr hrR W hW hBW f hfF hfm hfi
  have : IsLocallyFiniteMeasure H.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, H.measure_ball_lt_top z 1⟩⟩
  have := H.isOpenPosMeasure
  have ha := T.ha; have hb := T.hb
  have hR1 : 0 < T.a * R0 := mul_pos ha hR0
  have hDH := T.doubling hc hD
  have hcc := T.one_le_cH hc
  have := unifLocDoubling_of_doubling hR1 (by linarith) hDH
  set lam := T.b / T.a with hlamdef
  have hlam : 1 ≤ lam := by rw [hlamdef, le_div_iff₀ ha, one_mul]; exact T.hab
  set ε := T.epsT with hεdef
  have hε : 0 < ε := by rw [hεdef, epsT]; positivity
  have hεl : ε * (8 * lam) = 1 := by rw [hεdef, epsT, ← hlamdef]; field_simp
  have hel : 4 * lam * ε ≤ 1 := by nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hg : Measurable fun z => ENNReal.ofReal (Real.sqrt (H.Γ f z)) :=
    ENNReal.measurable_ofReal.comp (H.Γ_measurable f).sqrt
  set Cq := 2 * lam * Real.sqrt (max CP 0) with hCq
  have hCq0 : 0 ≤ Cq := by positivity
  have hgeo : ∀ y x : Y, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  set cc := T.cH c with hccdef
  -- volume hypotheses of Lemma `remove-dilation`
  have hV : ∀ z ρ, 0 < ρ → ρ ≤ r →
      H.μ (ball z (3 * ρ)) ≤ ENNReal.ofReal (T.MT c) * H.μ (ball z (ε * ρ)) := by
    intro z ρ hρ hρr
    have h1 := rev_vol1 H.μ hgeo hcc hDH z hρ (hρr.trans hrR) (R := 3 * ρ) (by positivity)
    rw [show 3 * ρ / ρ = 3 by field_simp] at h1
    have h3 := rev_vol3 H.μ hcc hDH z hρ (hρr.trans hrR) hε hε1
    calc H.μ (ball z (3 * ρ)) ≤ ENNReal.ofReal (cc ^ 2 * Real.exp (4 * Real.log cc * 3)) *
          H.μ (ball z ρ) := h1
      _ ≤ ENNReal.ofReal (cc ^ 2 * Real.exp (4 * Real.log cc * 3)) *
          (ENNReal.ofReal (cc * ε ^ (-Real.logb 2 cc)) * H.μ (ball z (ε * ρ))) :=
          mul_le_mul' le_rfl h3
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), MT]
  have hD' : ∀ x z ρ, 0 < ρ → ρ ≤ 2 * r → dist x z < ρ →
      H.μ (ball z ρ) ≤ ENNReal.ofReal (T.DT c) * H.μ (ball x ρ) := by
    intro x z ρ hρ hρ2 hxz
    have hsub : ball z ρ ⊆ ball x (2 * ρ) := by
      intro y hy; rw [mem_ball] at hy ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ < 2 * ρ := by rw [dist_comm z x]; linarith
    have hρh : ρ / 2 ≤ T.a * R0 := by linarith
    have h1 := rev_vol1 H.μ hgeo hcc hDH x (half_pos hρ) hρh (R := 2 * ρ) (by positivity)
    rw [show 2 * ρ / (ρ / 2) = 4 by field_simp; ring] at h1
    calc H.μ (ball z ρ) ≤ H.μ (ball x (2 * ρ)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (cc ^ 2 * Real.exp (4 * Real.log cc * 4)) * H.μ (ball x (ρ / 2)) := h1
      _ ≤ ENNReal.ofReal (T.DT c) * H.μ (ball x ρ) :=
          mul_le_mul' le_rfl (measure_mono (ball_subset_ball (by linarith)))
  -- the dilated Poincaré inequality, from the original one
  have hPI : ∀ c0 s, 0 < s → s ≤ 2 * ε * r → closedBall c0 (lam * s) ⊆ ball o r →
      ∫⁻ x in ball c0 s, ENNReal.ofReal |f x - ⨍ y in ball c0 s, f y ∂H.μ| ^ (2 : ℝ) ∂H.μ ≤
        ENNReal.ofReal (Cq * s) ^ (2 : ℝ) *
          ∫⁻ z in ball c0 (lam * s), ENNReal.ofReal (Real.sqrt (H.Γ f z)) ^ (2 : ℝ) ∂H.μ := by
    intro c0 s hs0 hs hsub
    obtain ⟨x, rfl⟩ := T.e.surjective c0
    have hsr : s ≤ r := by nlinarith
    have hsa : s / T.a ≤ R0 := by rw [div_le_iff₀ ha]; linarith
    have hbs : T.b * (s / T.a) = lam * s := by rw [hlamdef]; ring
    have hlamB : ball (T.e x) (lam * s) ⊆ ball o r := ball_subset_closedBall.trans hsub
    have hB'sub : ball x (s / T.a) ⊆ T.e ⁻¹' ball (T.e x) (lam * s) := by
      have := T.ball_image x (s / T.a); rwa [hbs] at this
    have hcl : closure (ball x (s / T.a)) ⊆ T.e ⁻¹' W := by
      refine closure_ball_subset_closedBall.trans ((T.closedBall_preimage x _).trans ?_)
      rw [hbs]
      exact preimage_mono (hsub.trans (subset_closure.trans hBW))
    have hBo : ball (T.e x) s ⊆ ball o r :=
      (ball_subset_ball (le_mul_of_one_le_left hs0.le hlam)).trans hlamB
    have hint : IntegrableOn (f ∘ T.e) (ball x (s / T.a)) G.μ :=
      (T.integrableOn_comp measurableSet_ball (hfi.mono_set hlamB)).mono_set hB'sub
    have hPG := hP x (s / T.a) (by positivity) hsa (T.e ⁻¹' W) (hW.preimage T.continuous_e) hcl
      (f ∘ T.e) ((T.Floc_iff W f).1 hfF) (hfm.comp T.e.measurable) hint
    set m := ⨍ y in ball x (s / T.a), (f ∘ T.e) y ∂G.μ with hm
    have h1 := lintegral_sub_avg_le (μ := H.μ) (measure_ball_pos H.μ (T.e x) hs0).ne'
      (H.measure_ball_lt_top _ s).ne (hfi.mono_set hBo) m (p := 2) (by norm_num)
    have hFm : Measurable fun y => ENNReal.ofReal |f y - m| ^ (2 : ℝ) :=
      (ENNReal.measurable_ofReal.comp ((hfm.sub_const m).abs)).pow_const 2
    have h2 : ∫⁻ y in ball (T.e x) s, ENNReal.ofReal |f y - m| ^ (2 : ℝ) ∂H.μ ≤
        ENNReal.ofReal (T.b ^ 2) *
          ∫⁻ z in ball x (s / T.a), ENNReal.ofReal |(f ∘ T.e) z - m| ^ (2 : ℝ) ∂G.μ := by
      rw [T.lintegral_H measurableSet_ball hFm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ∫⁻ z in T.e ⁻¹' ball (T.e x) s,
            ENNReal.ofReal (T.b ^ 2) * ENNReal.ofReal |f (T.e z) - m| ^ (2 : ℝ) ∂G.μ :=
            lintegral_mono fun z => mul_le_mul' (ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (T.h_pos z).le (T.h_upper z) 2)) le_rfl
        _ ≤ _ := lintegral_mono_set (T.preimage_ball x s)
    have h3 : ∫⁻ z in ball x (s / T.a), ENNReal.ofReal (Real.sqrt (G.Γ (f ∘ T.e) z)) ^ (2 : ℝ)
        ∂G.μ ≤ ∫⁻ y in ball (T.e x) (lam * s),
          ENNReal.ofReal (Real.sqrt (H.Γ f y)) ^ (2 : ℝ) ∂H.μ := by
      rw [T.lintegral_H measurableSet_ball (hg.pow_const 2)]
      calc _ = ∫⁻ z in ball x (s / T.a), ENNReal.ofReal (T.h z ^ 2) *
            ENNReal.ofReal (Real.sqrt (H.Γ f (T.e z))) ^ (2 : ℝ) ∂G.μ := by
            refine setLIntegral_congr_fun_ae measurableSet_ball ?_
            filter_upwards [T.Γ_eq f] with z hz _
            have hh := T.h_pos z
            rw [hz, ENNReal.rpow_two, ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
              Real.sq_sqrt (G.Γ_nonneg _ _),
              Real.sq_sqrt (div_nonneg (G.Γ_nonneg _ _) (sq_nonneg _)),
              ← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1; field_simp
        _ ≤ _ := lintegral_mono_set hB'sub
    have hCP : ENNReal.ofReal (CP * (s / T.a) ^ 2) ≤ ENNReal.ofReal (max CP 0 * (s / T.a) ^ 2) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    calc _ ≤ 2 ^ (2 : ℝ) * ∫⁻ y in ball (T.e x) s, ENNReal.ofReal |f y - m| ^ (2 : ℝ) ∂H.μ := h1
      _ ≤ 2 ^ (2 : ℝ) * (ENNReal.ofReal (T.b ^ 2) *
          ∫⁻ z in ball x (s / T.a), ENNReal.ofReal |(f ∘ T.e) z - m| ^ (2 : ℝ) ∂G.μ) :=
          mul_le_mul' le_rfl h2
      _ ≤ 2 ^ (2 : ℝ) * (ENNReal.ofReal (T.b ^ 2) * (ENNReal.ofReal (CP * (s / T.a) ^ 2) *
          ∫⁻ z in ball x (s / T.a), ENNReal.ofReal (Real.sqrt (G.Γ (f ∘ T.e) z)) ^ (2 : ℝ)
            ∂G.μ)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hPG)
      _ ≤ 2 ^ (2 : ℝ) * (ENNReal.ofReal (T.b ^ 2) * (ENNReal.ofReal (max CP 0 * (s / T.a) ^ 2) *
          ∫⁻ y in ball (T.e x) (lam * s),
            ENNReal.ofReal (Real.sqrt (H.Γ f y)) ^ (2 : ℝ) ∂H.μ)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hCP h3))
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          have e4 : (2 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 4 := by
            rw [ENNReal.rpow_two]; norm_num
          rw [e4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg hCq0 hs0.le)]
          congr 1
          rw [hCq, hlamdef, mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _)]
          field_simp
          ring
  have hmain := remove_dilation (μ := H.μ) (M := ENNReal.ofReal (T.MT c))
    (D := ENNReal.ofReal (T.DT c)) (C := Cq) (p := 2) hgeo hr hε hlam hel hCq0
    (fun z ρ hρ => (measure_ball_pos H.μ z hρ).ne') (fun z ρ => (H.measure_ball_lt_top z ρ).ne)
    hV hD' hfi hg (by norm_num) hPI (lebesgue_chain' hfi ε)
  refine hmain.trans (le_of_eq ?_)
  congr 1
  have hM0 : 0 ≤ T.MT c := by
    have : 0 < T.cH c := by linarith
    have : 0 < T.epsT ^ (-Real.logb 2 (T.cH c)) := Real.rpow_pos_of_pos hε _
    unfold MT; positivity
  have hD0 : 0 ≤ T.DT c := by unfold DT; positivity
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hM0,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [CPH, ← hlamdef, ← hCq]; ring

/-- Condition (ii) of Theorem C transfers from the scale `R₀` to the scale `aR₀`. -/
theorem ii_transfer {R0 c CP C : ℝ} (hR0 : 0 < R0) (hc : 1 ≤ c) (hC : 0 ≤ C)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hP : PoincR0 G.μ G.Γ G.Floc R0 CP) (hCY : G.CY R0 C) :
    1 ≤ T.cH c ∧ 0 ≤ 2 * (T.b / T.a) * C ∧
      (∀ (y : Y) (r : ℝ), 0 < r → r ≤ T.a * R0 →
        H.μ (ball y (2 * r)) ≤ ENNReal.ofReal (T.cH c) * H.μ (ball y r)) ∧
      PoincR0 H.μ H.Γ H.Floc (T.a * R0) (T.CPH c CP) ∧ H.CY (T.a * R0) (2 * (T.b / T.a) * C) :=
  ⟨T.one_le_cH hc, by have := T.ha; have := T.hb; positivity, T.doubling hc hD,
    T.poincare hR0 hc hD hP, T.cheng_yau hR0 hC hCY⟩

/-- **Corollary `bounded-time-change`**: if the heat kernel of the original form satisfies
`LY(A, A/R₀², δ)`, then the heat kernel of the time-changed form satisfies
`LY(A', A'/(aR₀)², δ')` (via Theorem C, (i) ⇔ (ii), for both forms). -/
theorem LY_transfer [Nontrivial X] [Nontrivial Y] {R0 : ℝ} (hR0 : 0 < R0)
    (hLY : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ H.LY A (A / (T.a * R0) ^ 2) δ := by
  obtain ⟨c, CP, C, hc, hC, hD, hP, hCY⟩ := (G.theoremC_i_iff_ii hR0).1 hLY
  obtain ⟨hc', hC', hD', hP', hCY'⟩ := T.ii_transfer hR0 hc hC hD hP hCY
  exact (H.theoremC_i_iff_ii (mul_pos T.ha hR0)).2 ⟨_, _, _, hc', hC', hD', hP', hCY'⟩

end TimeChange

end LiYau
