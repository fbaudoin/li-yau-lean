import LiYau.SpeedChange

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

def speed : SpeedChange G.toHeatKernelSpace H.toHeatKernelSpace where
  e := T.e
  a := T.a
  b := T.b
  ha := T.ha
  hab := T.hab
  dist_lower := T.dist_lower
  dist_upper := T.dist_upper
  h := T.h
  h_meas := T.h_meas
  h_lower := T.h_lower
  h_upper := T.h_upper
  μ_eq := T.μ_eq
  Γ_eq := T.Γ_eq
  Floc_iff := T.Floc_iff
  measurable := H.Γ_measurable

theorem hb : 0 < T.b :=
  T.speed.hb

theorem h_pos (x : X) : 0 < T.h x :=
  T.speed.h_pos x

theorem continuous_e : Continuous T.e :=
  T.speed.continuous_e

theorem preimage_ball (x : X) (ρ : ℝ) : T.e ⁻¹' ball (T.e x) ρ ⊆ ball x (ρ / T.a) :=
  T.speed.preimage_ball x ρ

theorem ball_preimage (x : X) (ρ : ℝ) : ball x (ρ / T.b) ⊆ T.e ⁻¹' ball (T.e x) ρ :=
  T.speed.ball_preimage x ρ

theorem closedBall_preimage (x : X) (ρ : ℝ) :
    closedBall x ρ ⊆ T.e ⁻¹' closedBall (T.e x) (T.b * ρ) :=
  T.speed.closedBall_preimage x ρ

theorem ball_image (x : X) (ρ : ℝ) : ball x ρ ⊆ T.e ⁻¹' ball (T.e x) (T.b * ρ) :=
  T.speed.ball_image x ρ

theorem locFinite {scope : PoissonScope} (G : IIKernel X scope) : IsLocallyFiniteMeasure G.μ :=
  ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩

theorem dens_meas : Measurable fun x => ENNReal.ofReal (T.h x ^ 2) :=
  T.speed.dens_meas

/-- `μ_h(S) = ∫_{e⁻¹S} h² dμ`. -/
theorem μH_apply (S : Set Y) :
    H.μ S = ∫⁻ x in T.e ⁻¹' S, ENNReal.ofReal (T.h x ^ 2) ∂G.μ :=
  T.speed.μH_apply S

theorem μH_le (S : Set Y) : H.μ S ≤ ENNReal.ofReal (T.b ^ 2) * G.μ (T.e ⁻¹' S) :=
  T.speed.μH_le S

theorem le_μH (S : Set Y) : ENNReal.ofReal (T.a ^ 2) * G.μ (T.e ⁻¹' S) ≤ H.μ S :=
  T.speed.le_μH S

theorem μ_le_μH (S : Set Y) : G.μ (T.e ⁻¹' S) ≤ ENNReal.ofReal (1 / T.a ^ 2) * H.μ S :=
  T.speed.μ_le_μH S

/-- `G.μ`-a.e. statements along `e` give `H.μ`-a.e. statements. -/
theorem ae_H {P : Y → Prop} (hP : ∀ᵐ x ∂G.μ, P (T.e x)) : ∀ᵐ y ∂H.μ, P y :=
  T.speed.ae_H hP

/-- `∫_S F dμ_h = ∫_{e⁻¹S} h² F∘e dμ`. -/
theorem lintegral_H {S : Set Y} (hS : MeasurableSet S) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in S, F y ∂H.μ =
      ∫⁻ x in T.e ⁻¹' S, ENNReal.ofReal (T.h x ^ 2) * F (T.e x) ∂G.μ :=
  T.speed.lintegral_H hS hF

/-- **Doubling** for `μ_h` at scale `aR₀`, with constant
`(b/a)² c² e^{4 log c · 2b/a}`. -/
noncomputable def cH (c : ℝ) : ℝ :=
  (T.b / T.a) ^ 2 * (c ^ 2 * Real.exp (4 * Real.log c * (2 * T.b / T.a)))

theorem one_le_cH {c : ℝ} (hc : 1 ≤ c) : 1 ≤ T.cH c :=
  T.speed.one_le_cH hc

theorem doubling {R0 c : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) :
    ∀ (y : Y) (r : ℝ), 0 < r → r ≤ T.a * R0 →
      H.μ (ball y (2 * r)) ≤ ENNReal.ofReal (T.cH c) * H.μ (ball y r) :=
  T.speed.doubling hc hD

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
    (hf : IntegrableOn f S H.μ) : IntegrableOn (f ∘ T.e) (T.e ⁻¹' S) G.μ :=
  T.speed.integrableOn_comp hS hf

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
    PoincR0 H.μ H.Γ H.Floc (T.a * R0) (T.CPH c CP) :=
  T.speed.poincare hR0 hc hD hP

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
