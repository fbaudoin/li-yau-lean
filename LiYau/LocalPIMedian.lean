import LiYau.LocalPI
import LiYau.Gaussian

/-!
# The pointwise median form of the local Poincaré inequality (paper, Lemma `ana-local-PI`,
(ana-pointwise-PI))

For `B = B(o,r)` with `Λ r² ≤ 1`, `T = r²`, `f ∈ 𝓕_loc(U)` with `U ⊇ \bar B(o, λr)` and a median
`m` of `f` on `B` (`μ(B ∩ {f ≤ m}) ≥ μ(B)/2` and `μ(B ∩ {f ≥ m}) ≥ μ(B)/2`):
`(c₀/4) |f(x) - m| ≤ ∫_{λB} K_T(x,z) √Γ(f)(z) dμ(z)` for almost every `x ∈ B`.

* `kernel_lower_ball`: `p_T(x,z) ≥ c₀/μ(B)` for `x, z ∈ B` (Theorem A(c), lower Gaussian bound,
  and Theorem A(b), volume growth), with `c₀ = θ^{A/δ} e^{-1/δ-2δ}/(4 D₀)`,
  `D₀ = 4 (1 + δ/θ)^{A/δ} e^{5/2}`;
* `median_pointwise`: (ana-pointwise-PI) with `λ = 1 + 4(1+2√A)/c₀` and the constant `4/c₀`.

The proof is the paper's: the test functions are `h = χ min(t, (f - m)₊)` and
`h = χ min(t, (f - m + t)₊)` (the latter replaces the paper's application to `-f`), the first
variation (Lemma `first-variation`(c)) is applied for all rational `t > 0`, and conservativity
`P_T 1 = 1` gives `P_T(t - h)(x) ≥ t ∫_{B ∩ {f ≤ m}} p_T(x,·) ≥ c₀ t/2`. Here `θ` is the auxiliary
parameter of Theorem A (any `0 < θ ≤ 1/4` with `θ + 2√(Aθ) ≤ 1/2`, e.g. `thetaA A`).
The `L^p` inequality (ana-weak-PI) is `PoincareKernel.local_PI` (proved from the pairwise
oscillation bound).
-/

open MeasureTheory Filter Topology Set Metric

namespace LiYau


set_option linter.unusedSectionVars false

/-- `D₀ = 4 (1 + δ/θ)^{A/δ} e^{5/2}` (volume growth from `r` to `2r` when `√Λ r ≤ 1`). -/
noncomputable def D0 (A δ θ : ℝ) : ℝ := 4 * (1 + δ / θ) ^ (A / δ) * Real.exp (5 / 2)

/-- `c₀ = θ^{A/δ} e^{-1/δ-2δ}/(4 D₀)`. -/
noncomputable def c0 (A δ θ : ℝ) : ℝ := θ ^ (A / δ) * Real.exp (-(1 / δ) - 2 * δ) / (4 * D0 A δ θ)

/-- `λ = 1 + 4(1+2√A)/c₀`. -/
noncomputable def lamM (A δ θ : ℝ) : ℝ := 1 + 4 * (1 + 2 * Real.sqrt A) / c0 A δ θ

lemma D0_pos {A δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) : 0 < D0 A δ θ := by
  unfold D0
  have : 0 < 1 + δ / θ := by positivity
  positivity

lemma c0_pos {A δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) : 0 < c0 A δ θ := by
  unfold c0
  have := D0_pos (A := A) hδ hθ
  positivity

namespace PoincareKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : PoincareKernel X)

/-- Paper, proof of Lemma `ana-local-PI`: `p_{r²}(x,z) ≥ c₀/μ(B)` for `x, z ∈ B = B(o,r)`,
`Λ r² ≤ 1`. -/
theorem kernel_lower_ball {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1) {x z : X} (hx : x ∈ ball o r)
    (hz : z ∈ ball o r) :
    c0 A δ θ / G.V o r ≤ G.p (r ^ 2) x z := by
  have hT : 0 < r ^ 2 := by positivity
  have hg := G.gaussian_lower hA hΛ hδ hθ hθ4 hθA hLY hT x z
  rw [Real.sqrt_sq hr.le] at hg
  have hsΛ : Real.sqrt Λ * r ≤ 1 := by
    have : Real.sqrt (Λ * r ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; exact hΛr
    rwa [Real.sqrt_mul hΛ, Real.sqrt_sq hr.le] at this
  have hsq : Real.sqrt (Λ * r ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; exact hΛr
  -- the numerator
  have h1 : θ ^ (A / δ) ≤ (2 * θ / (1 + Real.sqrt (Λ * r ^ 2))) ^ (A / δ) := by
    refine Real.rpow_le_rpow hθ.le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (Λ * r ^ 2), mul_le_mul_of_nonneg_left hsq hθ.le]
  -- the exponential factor
  have hd : dist x z < 2 * r := by
    rw [mem_ball] at hx hz
    calc dist x z ≤ dist x o + dist o z := dist_triangle x o z
      _ = dist x o + dist z o := by rw [dist_comm o z]
      _ < r + r := add_lt_add hx hz
      _ = 2 * r := by ring
  have h2 : Real.exp (-(1 / δ) - 2 * δ) ≤ Real.exp (-(Λ * r ^ 2 / δ) - δ * dist x z ^ 2 / (2 * r ^ 2)) := by
    apply Real.exp_le_exp.2
    have k1 : Λ * r ^ 2 / δ ≤ 1 / δ := div_le_div_of_nonneg_right hΛr hδ.le
    have k2 : δ * dist x z ^ 2 / (2 * r ^ 2) ≤ 2 * δ := by
      rw [div_le_iff₀ (by positivity)]
      have h0 := dist_nonneg (x := x) (y := z)
      have : dist x z ^ 2 ≤ 4 * r ^ 2 := by nlinarith
      nlinarith
    linarith
  -- the volumes
  have hVsub : ∀ w ∈ ball o r, G.V w r ≤ G.V o (2 * r) := by
    intro w hw
    refine ENNReal.toReal_mono (G.measure_ball_lt_top o _).ne (measure_mono fun y hy => ?_)
    rw [mem_ball] at hy hw ⊢
    linarith [dist_triangle y w o]
  have hVo : G.V o (2 * r) ≤ D0 A δ θ * G.V o r := by
    have hv := G.volume_growth' hA hΛ hδ hθ hθA hLY o hr (by linarith : r ≤ 2 * r)
    have e1 : δ / (4 * θ) * (2 * r / r) ^ 2 = δ / θ := by
      field_simp
      ring
    rw [e1] at hv
    have hVor0 := (G.V_pos o hr).le
    refine hv.trans ?_
    unfold D0
    gcongr
    nlinarith
  have hVx := G.V_pos x hr
  have hVz := G.V_pos z hr
  have hVor := G.V_pos o hr
  have hD := D0_pos (A := A) hδ hθ
  have hV2 := G.V_pos o (by linarith : (0 : ℝ) < 2 * r)
  have h3 : Real.sqrt (G.V x r * G.V z r) ≤ D0 A δ θ * G.V o r := by
    have a1 := mul_le_mul (hVsub x hx) (hVsub z hz) hVz.le hV2.le
    have a2 := mul_self_le_mul_self hV2.le hVo
    calc Real.sqrt (G.V x r * G.V z r) ≤ Real.sqrt ((D0 A δ θ * G.V o r) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact a1.trans a2)
      _ = D0 A δ θ * G.V o r := Real.sqrt_sq (by positivity)
  have hs : 0 < Real.sqrt (G.V x r * G.V z r) := Real.sqrt_pos.2 (by positivity)
  calc c0 A δ θ / G.V o r
      = θ ^ (A / δ) * Real.exp (-(1 / δ) - 2 * δ) / (4 * D0 A δ θ * G.V o r) := by
        rw [c0, div_div]
    _ ≤ (2 * θ / (1 + Real.sqrt (Λ * r ^ 2))) ^ (A / δ) *
          Real.exp (-(Λ * r ^ 2 / δ) - δ * dist x z ^ 2 / (2 * r ^ 2)) /
          (4 * Real.sqrt (G.V x r * G.V z r)) :=
        div_le_div₀ (by positivity) (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity) (by linarith)
    _ = (2 * θ / (1 + Real.sqrt (Λ * r ^ 2))) ^ (A / δ) /
          (4 * Real.sqrt (G.V x r * G.V z r)) *
          Real.exp (-(Λ * r ^ 2 / δ) - δ * dist x z ^ 2 / (2 * r ^ 2)) := by ring
    _ ≤ G.p (r ^ 2) x z := hg

/-- The one-sided step: if `c₀ q/2 ≤ |P_T h(x) - h(x)|` for a test function `h` of
(gradient-test) type at the level `q`, then `(c₀/4) q ≤ ∫ K_T(x,·) 1_{λB}√Γ(f)`. -/
theorem median_side {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hLY : G.LY A Λ δ) {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1)
    {f h : X → ℝ} {q : ℝ} (hq : 0 ≤ q) {x : X} (Δ : ℝ) (hΔ : Δ = q)
    (hgrad : ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ h z) ≤
      (Function.support (cutoff o r ((lamM A δ θ - 1) * r))).indicator
        (fun z => Real.sqrt (G.Γ f z)) z + Δ * (Real.toNNReal (1 / ((lamM A δ θ - 1) * r)) : ℝ))
    (hFV : ENNReal.ofReal |∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x| ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ)
    (hlow : c0 A δ θ / 2 * q ≤ |∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x|) :
    ENNReal.ofReal (c0 A δ θ / 4 * q) ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
        ENNReal.ofReal ((ball o (lamM A δ θ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)
        ∂G.μ := by
  subst hΔ
  have hc0 := c0_pos (A := A) hδ hθ
  have hlam : lamM A δ θ - 1 = 4 * (1 + 2 * Real.sqrt A) / c0 A δ θ := by unfold lamM; ring
  set ℓ := (lamM A δ θ - 1) * r with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, hlam]; positivity
  have hrℓ : r + ℓ = lamM A δ θ * r := by rw [hℓdef]; ring
  have hT : 0 < r ^ 2 := by positivity
  set g : X → ℝ := (ball o (lamM A δ θ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) with hg
  have hgrad' : ∀ᵐ z ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ h z)) ≤
      ENNReal.ofReal (g z) + ENNReal.ofReal (Δ * (1 / ℓ)) := by
    filter_upwards [hgrad] with z hz
    rw [← ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _)
      (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hind : (Function.support (cutoff o r ℓ)).indicator (fun z => Real.sqrt (G.Γ f z)) z ≤
        g z := by
      rw [hg]
      exact Set.indicator_le_indicator_of_subset ((support_cutoff hr hℓ).trans
        (subset_of_eq (by rw [hrℓ]))) (fun _ => Real.sqrt_nonneg _) z
    rw [Real.coe_toNNReal _ (by positivity)] at hz
    linarith
  have hKbound : ∫⁻ z, G.KT A Λ δ (r ^ 2) x z ∂G.μ ≤
      ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) := by
    refine (G.KT_lintegral hA hΛ hδ hLY hT x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsΛ : Real.sqrt Λ * r ≤ 1 := by
      have : Real.sqrt (Λ * r ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; exact hΛr
      rwa [Real.sqrt_mul hΛ, Real.sqrt_sq hr.le] at this
    rw [Real.sqrt_mul hA.le, Real.sqrt_sq hr.le]
    nlinarith
  have hconst : (1 + 2 * Real.sqrt A) * r * (Δ * (1 / ℓ)) = c0 A δ θ / 4 * Δ := by
    rw [hℓdef, hlam]
    have h3 : (1 + 2 * Real.sqrt A) ≠ 0 := by positivity
    have h4 := hc0.ne'
    have h5 := hr.ne'
    field_simp
  have hup : ENNReal.ofReal |∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x| ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (g z) ∂G.μ +
        ENNReal.ofReal (c0 A δ θ / 4 * Δ) := by
    refine hFV.trans ?_
    calc ∫⁻ z, G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ
        ≤ ∫⁻ z, (G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (g z) +
            G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (Δ * (1 / ℓ))) ∂G.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgrad'] with z hz
          rw [← mul_add]
          exact mul_le_mul' le_rfl hz
      _ = ∫⁻ z, G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (g z) ∂G.μ +
            (∫⁻ z, G.KT A Λ δ (r ^ 2) x z ∂G.μ) * ENNReal.ofReal (Δ * (1 / ℓ)) := by
          rw [lintegral_add_right' _ ((G.KT_aemeas A Λ δ _ x).mul_const _),
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ z, G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (g z) ∂G.μ +
            ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) * ENNReal.ofReal (Δ * (1 / ℓ)) :=
          add_le_add le_rfl (mul_le_mul' hKbound le_rfl)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), hconst]
  have hsplit : ENNReal.ofReal (c0 A δ θ / 2 * Δ) =
      ENNReal.ofReal (c0 A δ θ / 4 * Δ) + ENNReal.ofReal (c0 A δ θ / 4 * Δ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hsum := (ENNReal.ofReal_le_ofReal hlow).trans hup
  rw [hsplit] at hsum
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum

/-- **Lemma `ana-local-PI`, (ana-pointwise-PI)**: for `B = B(o,r)` with `Λr² ≤ 1`,
`f ∈ 𝓕_loc(U)`, `U ⊇ \bar B(o, λr)`, `λ = 1 + 4(1+2√A)/c₀`, and a median `m` of `f` on `B`,
`(c₀/4)|f(x) - m| ≤ ∫_{λB} K_{r²}(x,z) √Γ(f)(z) dμ(z)` for almost every `x ∈ B`. -/
theorem median_pointwise {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1)
    {f : X → ℝ} (hfm : Measurable f) {U : Set X} (hU : IsOpen U) (hf : G.Floc U f)
    (hUB : closedBall o (lamM A δ θ * r) ⊆ U) {m : ℝ}
    (hm1 : G.μ (ball o r) ≤ 2 * G.μ (ball o r ∩ {z | f z ≤ m}))
    (hm2 : G.μ (ball o r) ≤ 2 * G.μ (ball o r ∩ {z | m ≤ f z})) :
    ∀ᵐ x ∂G.μ, x ∈ ball o r → ENNReal.ofReal (c0 A δ θ / 4 * |f x - m|) ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
        ENNReal.ofReal ((ball o (lamM A δ θ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)
        ∂G.μ := by
  have hc0 := c0_pos (A := A) hδ hθ
  have hlam : lamM A δ θ - 1 = 4 * (1 + 2 * Real.sqrt A) / c0 A δ θ := by unfold lamM; ring
  set ℓ := (lamM A δ θ - 1) * r with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, hlam]; positivity
  have hrℓ : r + ℓ = lamM A δ θ * r := by rw [hℓdef]; ring
  have hT : 0 < r ^ 2 := by positivity
  have hcont : Continuous (cutoff o r ℓ) := cutoff_continuous hℓ
  have hsupp : tsupport (cutoff o r ℓ) ⊆ U :=
    (tsupport_cutoff hr hℓ).trans (by rw [hrℓ]; exact hUB)
  have hTF := fun (a Δ : ℝ) (hΔ : 0 ≤ Δ) => G.test_fn f U hU hf (cutoff o r ℓ) _ (cutoff_lip hℓ)
    (cutoff_mem hℓ) (hasCompactSupport_cutoff hr hℓ) hsupp a Δ hΔ
  -- the first variation for all rational levels
  have hQ : ∀ᵐ x ∂G.μ, ∀ q : ℚ, 0 < (q : ℝ) →
      (ENNReal.ofReal |∫ z, G.p (r ^ 2) x z * hab o r ℓ f m (m + q) z ∂G.μ -
          hab o r ℓ f m (m + q) x| ≤
        ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
          ENNReal.ofReal (Real.sqrt (G.Γ (hab o r ℓ f m (m + q)) z)) ∂G.μ) ∧
      (ENNReal.ofReal |∫ z, G.p (r ^ 2) x z * hab o r ℓ f (m - q) m z ∂G.μ -
          hab o r ℓ f (m - q) m x| ≤
        ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
          ENNReal.ofReal (Real.sqrt (G.Γ (hab o r ℓ f (m - q) m) z)) ∂G.μ) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (0 : ℝ) < q
    · have h1 := (hTF m ((m + q) - m) (by linarith)).1
      have h2 := (hTF (m - q) (m - (m - q)) (by linarith)).1
      filter_upwards [G.first_variation_F hA hΛ hδ hLY h1 hT,
        G.first_variation_F hA hΛ hδ hLY h2 hT] with x hx1 hx2 _
      exact ⟨hx1, hx2⟩
    · exact Eventually.of_forall fun x h => absurd h hq
  -- integrability and the lower bound through the median
  have hint : ∀ x : X, ∀ g : X → ℝ, Measurable g → ∀ M : ℝ, (∀ z, |g z| ≤ M) →
      Integrable (fun z => G.p (r ^ 2) x z * g z) G.μ := fun x g hg M hM =>
    (G.integrable _ hT x).mul_bdd hg.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
  have hVo := G.V_pos o hr
  have hlowS : ∀ x ∈ ball o r, ∀ S : Set X, MeasurableSet S → S ⊆ ball o r →
      G.μ (ball o r) ≤ 2 * G.μ S → ∀ q : ℝ, 0 ≤ q → ∀ g : X → ℝ, Measurable g →
      (∀ z, 0 ≤ g z) → (∀ z, |g z| ≤ q) → (∀ z ∈ S, g z = q) →
      c0 A δ θ / 2 * q ≤ ∫ z, G.p (r ^ 2) x z * g z ∂G.μ := by
    intro x hx S hS hSB hμS q hq g hgm hg0 hgq hgS
    have hI := hint x g hgm q hgq
    have hSfin : G.μ S ≠ ⊤ :=
      ne_top_of_le_ne_top (G.measure_ball_lt_top o r).ne (measure_mono hSB)
    have hVS : G.V o r ≤ 2 * (G.μ S).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hSfin) hμS
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
      exact this
    calc c0 A δ θ / 2 * q = (G.V o r / 2) * (c0 A δ θ / G.V o r * q) := by
          field_simp
      _ ≤ (G.μ S).toReal * (c0 A δ θ / G.V o r * q) := by
          gcongr
          linarith
      _ = ∫ z in S, c0 A δ θ / G.V o r * q ∂G.μ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ ∫ z in S, G.p (r ^ 2) x z * g z ∂G.μ := by
          refine setIntegral_mono_on (integrableOn_const hSfin) hI.integrableOn hS fun z hz => ?_
          rw [hgS z hz]
          exact mul_le_mul_of_nonneg_right
            (G.kernel_lower_ball hA hΛ hδ hθ hθ4 hθA hLY hr hΛr hx (hSB hz)) hq
      _ ≤ ∫ z, G.p (r ^ 2) x z * g z ∂G.μ :=
          setIntegral_le_integral hI
            (Eventually.of_forall fun z => mul_nonneg (G.pos _ hT x z).le (hg0 z))
  have hcons := fun x => (G.moment hA hΛ hδ hLY hT x).1
  filter_upwards [hQ] with x hx hxB
  have key : ∀ q : ℚ, 0 < (q : ℝ) → (m + q ≤ f x ∨ f x ≤ m - q) →
      ENNReal.ofReal (c0 A δ θ / 4 * q) ≤ ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
        ENNReal.ofReal ((ball o (lamM A δ θ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)
        ∂G.μ := by
    intro q hq hcase
    obtain ⟨hx1, hx2⟩ := hx q hq
    rcases hcase with hup | hdn
    · -- `h = χ min(q, (f - m)₊)`: `h(x) = q`, `h = 0` on `{f ≤ m}`
      set h := hab o r ℓ f m (m + q) with hh
      have hhm : Measurable h := hcont.measurable.mul
        (measurable_const.min ((hfm.sub measurable_const).max measurable_const))
      have hb : ∀ z, 0 ≤ h z ∧ h z ≤ q := fun z => by
        obtain ⟨c1, c2⟩ := cutoff_mem (o := o) (r := r) hℓ z
        show 0 ≤ cutoff o r ℓ z * min ((m + q) - m) (max (f z - m) 0) ∧
          cutoff o r ℓ z * min ((m + q) - m) (max (f z - m) 0) ≤ q
        have m1 : 0 ≤ min ((m + q) - m) (max (f z - m) 0) := le_min (by linarith) (le_max_right _ _)
        have m2 : min ((m + q) - m) (max (f z - m) 0) ≤ q := (min_le_left _ _).trans (by linarith)
        have m3 := mul_le_mul_of_nonneg_right c2 m1
        exact ⟨mul_nonneg c1 m1, by linarith⟩
      have hhx : h x = q := by
        show cutoff o r ℓ x * min ((m + q) - m) (max (f x - m) 0) = q
        rw [cutoff_one hxB, one_mul, max_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      have hS : MeasurableSet (ball o r ∩ {z | f z ≤ m}) :=
        measurableSet_ball.inter (measurableSet_le hfm measurable_const)
      have hlow1 : c0 A δ θ / 2 * q ≤ ∫ z, G.p (r ^ 2) x z * (q - h z) ∂G.μ :=
        hlowS x hxB _ hS inter_subset_left hm1 q hq.le (fun z => q - h z)
          (measurable_const.sub hhm) (fun z => by linarith [(hb z).2])
          (fun z => by rw [abs_le]; constructor <;> linarith [(hb z).1, (hb z).2])
          (fun z hz => by
            have hz2 : f z ≤ m := hz.2
            show q - cutoff o r ℓ z * min ((m + q) - m) (max (f z - m) 0) = q
            rw [max_eq_right (by linarith), min_eq_right (by linarith), mul_zero, sub_zero])
      have hIh := hint x h hhm q (fun z => by
        rw [abs_le]; constructor <;> linarith [(hb z).1, (hb z).2])
      have e : ∫ z, G.p (r ^ 2) x z * (q - h z) ∂G.μ = q - ∫ z, G.p (r ^ 2) x z * h z ∂G.μ := by
        rw [show (fun z => G.p (r ^ 2) x z * (q - h z)) =
            fun z => G.p (r ^ 2) x z * q - G.p (r ^ 2) x z * h z from funext fun z => by ring,
          integral_sub ((G.integrable _ hT x).mul_const q) hIh, integral_mul_const, hcons x,
          one_mul]
      rw [e] at hlow1
      have hlow : c0 A δ θ / 2 * q ≤ |∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x| := by
        rw [hhx, abs_sub_comm]
        exact hlow1.trans (le_abs_self _)
      exact G.median_side hA hΛ hδ hθ hLY hr hΛr hq.le ((m + q) - m) (by ring)
        (hTF m ((m + q) - m) (by linarith)).2 hx1 hlow
    · -- `h = χ min(q, (f - m + q)₊)`: `h(x) = 0`, `h = q` on `B ∩ {f ≥ m}`
      set h := hab o r ℓ f (m - q) m with hh
      have hhm : Measurable h := hcont.measurable.mul
        (measurable_const.min ((hfm.sub measurable_const).max measurable_const))
      have hb : ∀ z, 0 ≤ h z ∧ h z ≤ q := fun z => by
        obtain ⟨c1, c2⟩ := cutoff_mem (o := o) (r := r) hℓ z
        show 0 ≤ cutoff o r ℓ z * min (m - (m - q)) (max (f z - (m - q)) 0) ∧
          cutoff o r ℓ z * min (m - (m - q)) (max (f z - (m - q)) 0) ≤ q
        have m1 : 0 ≤ min (m - (m - q)) (max (f z - (m - q)) 0) :=
          le_min (by linarith) (le_max_right _ _)
        have m2 : min (m - (m - q)) (max (f z - (m - q)) 0) ≤ q :=
          (min_le_left _ _).trans (by linarith)
        have m3 := mul_le_mul_of_nonneg_right c2 m1
        exact ⟨mul_nonneg c1 m1, by linarith⟩
      have hhx : h x = 0 := by
        show cutoff o r ℓ x * min (m - (m - q)) (max (f x - (m - q)) 0) = 0
        rw [max_eq_right (by linarith), min_eq_right (by linarith), mul_zero]
      have hS : MeasurableSet (ball o r ∩ {z | m ≤ f z}) :=
        measurableSet_ball.inter (measurableSet_le measurable_const hfm)
      have hlow1 : c0 A δ θ / 2 * q ≤ ∫ z, G.p (r ^ 2) x z * h z ∂G.μ :=
        hlowS x hxB _ hS inter_subset_left hm2 q hq.le h hhm (fun z => (hb z).1)
          (fun z => by rw [abs_le]; constructor <;> linarith [(hb z).1, (hb z).2])
          (fun z hz => by
            have hz2 : m ≤ f z := hz.2
            show cutoff o r ℓ z * min (m - (m - q)) (max (f z - (m - q)) 0) = q
            rw [cutoff_one hz.1, one_mul, max_eq_left (by linarith), min_eq_left (by linarith)]
            ring)
      have hlow : c0 A δ θ / 2 * q ≤ |∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x| := by
        rw [hhx, sub_zero]
        exact hlow1.trans (le_abs_self _)
      exact G.median_side hA hΛ hδ hθ hLY hr hΛr hq.le (m - (m - q)) (by ring)
        (hTF (m - q) (m - (m - q)) (by linarith)).2 hx2 hlow
  set K := ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
    ENNReal.ofReal ((ball o (lamM A δ θ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z) ∂G.μ
    with hKdef
  by_cases hK : K = ⊤
  · rw [hK]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hK]
  by_contra hcon
  push Not at hcon
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have hpos : 4 * K.toReal / c0 A δ θ < |f x - m| := by
    rw [div_lt_iff₀ hc0]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hpos
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq1
  have hcase : m + q ≤ f x ∨ f x ≤ m - q := by
    rcases le_or_gt 0 (f x - m) with h0 | h0
    · left; rw [abs_of_nonneg h0] at hq2; linarith
    · right; rw [abs_of_neg h0] at hq2; linarith
  have hk := key q hq0 hcase
  rw [ENNReal.ofReal_le_iff_le_toReal hK] at hk
  rw [div_lt_iff₀ hc0] at hq1
  linarith

end PoincareKernel

end LiYau
