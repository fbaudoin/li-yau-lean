import LiYau.ThmCvi
import LiYau.TheoremBF

/-!
# Theorem C, (v) and (vi) for every `f ∈ 𝓕`

`LinkDKernel` adds to `LinkKernel` the form-domain facts of `DKernel` (bounded elements are dense
in `𝓕`, `P_t(𝓕) ⊆ 𝓕`). On it, (qBE) and (quadratic-R0) are stated for every `f ∈ 𝓕`, as in the
paper (`QBEF`, `QBE2F`), and are equivalent to (i):

* `i_to_vF_unif`: (i) ⇒ (v) for all `f ∈ 𝓕`, from Theorem B(b) for `f ∈ 𝓕`
  (`DKernel.theoremB_F`), with `C = C_B e^{C_B A}`;
* `theoremC_i_iff_vF`, `theoremC_i_iff_viF` and the scale-invariant forms
  `theoremC_vF_scale_invariant`, `theoremC_viF_scale_invariant`. The converse directions use
  only bounded `f ∈ 𝓕` (`QBE_of_QBEF`, `QBE2_of_QBE2F`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LiYau

set_option linter.unusedSectionVars false

/-- `LinkKernel` with the form-domain facts of `DKernel`: the setting of Theorem C(v), (vi) for
every `f ∈ 𝓕`. -/
structure LinkDKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends LinkKernel X, DKernel X

namespace LinkDKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  (G : LinkDKernel X)

/-- Theorem C(v), (subcommutation-R0), for every `f ∈ 𝓕` and `0 < s ≤ T`. -/
def QBEF (T C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ T → ∀ f : X → ℝ, G.Fd f → ∀ᵐ x ∂G.μ,
    ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p s z y * f y ∂G.μ) x)) ≤
    ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ

/-- Theorem C(vi), (quadratic-R0), for every `f ∈ 𝓕` and `0 < s ≤ T`. -/
def QBE2F (T C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ T → ∀ f : X → ℝ, G.Fd f → ∀ᵐ x ∂G.μ,
    ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p s z y * f y ∂G.μ) x) ≤
    ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (G.Γ f y) ∂G.μ

theorem QBE_of_QBEF {T C : ℝ} (h : G.QBEF T C) : G.toLinkKernel.QBE T C :=
  fun s hs hsT g _ _ hgF => h s hs hsT g hgF

theorem QBE2_of_QBE2F {T C : ℝ} (h : G.QBE2F T C) : G.toLinkKernel.QBE2 T C :=
  fun s hs hsT g _ _ hgF => h s hs hsT g hgF

/-- (v) ⇒ (vi) for every `f ∈ 𝓕`, with the constant `C²`. -/
theorem QBE2F_of_QBEF {T C : ℝ} (hC : 0 ≤ C) (h : G.QBEF T C) : G.QBE2F T (C ^ 2) :=
  fun s hs hsT f hf => (h s hs hsT f hf).mono fun x hx =>
    G.toLinkKernel.toVKernel.qBE2_of_qBE hs hC f x hx

/-- **Theorem C, (i) ⇒ (v) for every `f ∈ 𝓕`**, constants depending only on `A`, `δ`:
`C = C_B e^{C_B A}` with `C_B = CB A δ θ_A` (Theorem B(b), `DKernel.theoremB_F`). -/
theorem i_to_vF_unif {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧ ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.QBEF (R0 ^ 2) C := by
  obtain ⟨hθ0, hθ4, hθA⟩ := thetaA_spec hA
  obtain ⟨c, C0, hc, -, h⟩ := G.toLinkKernel.i_to_v_unif hA hδ
  have hB1 : 1 ≤ TKernel.CB A δ (thetaA A) := by
    unfold TKernel.CB
    exact le_trans (one_le_pow₀ (le_max_left 1 _)) (le_max_left _ _)
  have hB0 : 0 ≤ TKernel.CB A δ (thetaA A) := zero_le_one.trans hB1
  refine ⟨c, TKernel.CB A δ (thetaA A) * Real.exp (TKernel.CB A δ (thetaA A) * A), hc,
    by positivity, fun R0 hR0 hLY => ⟨(h R0 hR0 hLY).1, ?_⟩⟩
  intro s hs hsR f hf
  have hΛ : 0 ≤ A / R0 ^ 2 := by positivity
  filter_upwards [G.toDKernel.theoremB_F hA hΛ hδ hθ0 hθ4 hθA hLY hs hf] with x hx
  refine hx.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have hΛs : A / R0 ^ 2 * s ≤ A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hsR hA.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΛs hB0)) hB0

/-- **Theorem C, (i) ⇔ (v)** at the scale `R₀`, with (subcommutation-R0) for every `f ∈ 𝓕`. -/
theorem theoremC_i_iff_vF {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.QBEF (R0 ^ 2) C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_vF_unif hA hδ
    exact ⟨c, C, hc, hC, h R0 hR0 hLY⟩
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.toLinkKernel.v_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, h R0 hR0 hD (G.QBE_of_QBEF hq)⟩

/-- **Theorem C, (i) ⇔ (vi)** at the scale `R₀`, with (quadratic-R0) for every `f ∈ 𝓕`. -/
theorem theoremC_i_iff_viF {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.QBE2F (R0 ^ 2) C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_vF_unif hA hδ
    exact ⟨c, C ^ 2, hc, by positivity, (h R0 hR0 hLY).1,
      G.QBE2F_of_QBEF hC.le (h R0 hR0 hLY).2⟩
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.toLinkKernel.vi_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, h R0 hR0 hD (G.QBE2_of_QBE2F hq)⟩

/-- **Theorem C, (i) ⇔ (v), scale-invariant form**, (qBE) for every `f ∈ 𝓕` at all times. -/
theorem theoremC_vF_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      ∀ T : ℝ, 0 < T → G.QBEF T C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_vF_unif hA hδ
    have hLYR : ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ := fun R0 hR0 =>
      G.toLinkKernel.LY_mono hLY le_rfl (by positivity)
    refine ⟨c, C, hc, hC, fun x r hr => (h r hr (hLYR r hr)).1 x r hr le_rfl, fun T hT => ?_⟩
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    have := (h _ hs (hLYR _ hs)).2
    rwa [Real.sq_sqrt hT.le] at this
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    exact G.toLinkKernel.theoremC_v_scale_invariant.2
      ⟨c, C, hc, hC, hD, fun T hT => G.QBE_of_QBEF (hq T hT)⟩

/-- **Theorem C, (i) ⇔ (vi), scale-invariant form**, (quadratic-R0) for every `f ∈ 𝓕`. -/
theorem theoremC_viF_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      ∀ T : ℝ, 0 < T → G.QBE2F T C) := by
  constructor
  · intro h
    obtain ⟨c, C, hc, hC, hD, hq⟩ := G.theoremC_vF_scale_invariant.1 h
    exact ⟨c, C ^ 2, hc, by positivity, hD, fun T hT => G.QBE2F_of_QBEF hC.le (hq T hT)⟩
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    exact G.toLinkKernel.theoremC_vi_scale_invariant.2
      ⟨c, C, hc, hC, hD, fun T hT => G.QBE2_of_QBE2F (hq T hT)⟩

end LinkDKernel

end LiYau
