import LiYau.ThmCv

/-!
# Theorem C, (i) ⇔ (vi) (quadratic subcommutation estimate), with scale-free constants

(vi): volume doubling up to `R₀` (iii-doubling) and (quadratic-R0):
`Γ(P_sg) ≤ C P_sΓ(g)` a.e. for `0 < s ≤ R₀²` and bounded Borel `g ∈ 𝓕_loc(X)`.

* `QBE2_of_QBE`: (v) ⇒ (vi) with the constant `C²` (Cauchy–Schwarz for `p_s(x,·)μ` and the
  sub-Markov bound (mass); doubling is not used);
* `i_to_vi_unif`: (i) ⇒ (vi), through (v);
* `vi_to_i_unif`: (vi) ⇒ (iii) with `C_w = √C/√2` (`vi_to_wBE`: Lemma
  `variance-subcommutation` with `κ ≡ √C`), then (iii) ⇒ (i);
* `theoremC_i_iff_vi`: (i) ⇔ (vi) at a fixed scale `R₀`;
* `theoremC_vi_scale_invariant`: `LY(A, 0, δ)` ⇔ global doubling and (quadratic-R0) at all
  times.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

set_option linter.unusedSectionVars false

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : LinkKernel X)

/-- The quadratic estimate (quadratic-R0) with constant `C` for `0 < s ≤ T`:
`Γ(P_sg) ≤ C P_sΓ(g)` a.e., for bounded Borel `g ∈ 𝓕` (same class as `QBE`). -/
def QBE2 (T C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ T → ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) →
    G.Fd g → ∀ᵐ x ∂G.μ,
      ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (G.Γ g y) ∂G.μ

/-- **Theorem C, (v) ⇒ (vi)** (gradient part): the quasi Bakry–Émery estimate with constant
`C` gives (quadratic-R0) with constant `C²`. -/
theorem QBE2_of_QBE {T C : ℝ} (hC : 0 ≤ C) (h : G.QBE T C) : G.QBE2 T (C ^ 2) :=
  fun s hs hsT g hgm hgb hgF => (h s hs hsT g hgm hgb hgF).mono fun x hx =>
    G.toVKernel.qBE2_of_qBE hs hC g x hx

/-- **Theorem C, (i) ⇒ (vi)**, constants depending only on `A`, `δ`. -/
theorem i_to_vi_unif {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧ ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.QBE2 (R0 ^ 2) C := by
  obtain ⟨c, C, hc, hC, h⟩ := G.i_to_v_unif hA hδ
  exact ⟨c, C ^ 2, hc, by positivity, fun R0 hR0 hLY =>
    ⟨(h R0 hR0 hLY).1, G.QBE2_of_QBE hC.le (h R0 hR0 hLY).2⟩⟩

/-- **Theorem C, (vi) ⇒ (i)**, constants depending only on `c`, `C`. -/
theorem vi_to_i_unif {c C : ℝ} (hc : 1 ≤ c) (hC : 0 < C) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
      G.QBE2 (R0 ^ 2) C → G.LY A (A / R0 ^ 2) δ := by
  obtain ⟨A, δ, hA, hδ, h⟩ := G.iii_to_i_unif hc (by positivity : 0 ≤ Real.sqrt C / Real.sqrt 2)
  exact ⟨A, δ, hA, hδ, fun R0 hR0 hD hq => h R0 hR0 hD fun t ht htR g hgm M hM hgc =>
    G.toVKernel.vi_to_wBE hC hq ht htR hgm hM hgc⟩

/-- **Theorem C, (i) ⇔ (vi)** at the scale `R₀`. -/
theorem theoremC_i_iff_vi {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.QBE2 (R0 ^ 2) C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_vi_unif hA hδ
    exact ⟨c, C, hc, hC, h R0 hR0 hLY⟩
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.vi_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, h R0 hR0 hD hq⟩

/-- **Theorem C, (i) ⇔ (vi), scale-invariant form**: `LY(A, 0, δ)` iff global volume doubling
and the quadratic estimate (quadratic-R0) at all times. -/
theorem theoremC_vi_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      ∀ T : ℝ, 0 < T → G.QBE2 T C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_vi_unif hA hδ
    have hLYR : ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ := fun R0 hR0 =>
      G.LY_mono hLY le_rfl (by positivity)
    refine ⟨c, C, hc, hC, fun x r hr => (h r hr (hLYR r hr)).1 x r hr le_rfl, fun T hT => ?_⟩
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    have := (h _ hs (hLYR _ hs)).2
    rwa [Real.sq_sqrt hT.le] at this
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.vi_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, G.LY_of_forall_scales' hA.le fun R0 hR0 =>
      h R0 hR0 (fun x r hr _ => hD x r hr) (hq _ (by positivity))⟩

end LinkKernel

end LiYau
