import LiYau.SymbolConservative
import LiYau.SymbolSquareComparison

/-! # Controlling the positive part of the logarithmic quantity by fourth moments -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "Y" => VectorForm.horizontal
variable [I.Boundaryless]
open Curvature Curvature.Calculus
variable {u F : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}
  {Z : DiffusionSymbol I X}
local notation "𝒟" => A.calculus s Z
local notation "g₀" => fun r => log ∘ u r
local notation "Q" => quantity 𝒟 (g₀) a b R c
variable (h : Smooth I (Ioi 0) u) (p : ∀ t > 0, ∀ x, 0 < u t x)
  (e : ∀ t > 0, timeD u t = A.operator s (u t))
include h p e

omit e in
theorem fourth_square {r D ε : ℝ} (n : 0 < N) (i : 0 < a) (l : a ≤ r)
    (m : 0 ≤ D) (b₁ : ((r-a)^2)^2 ≤ D) (b₂ : (c*(r-a)^3)^2 ≤ D)
    (b₃ : (-timeWeight b R (r-a))^2 ≤ D) (x : X)
    (pos : 0 < ε) (low : ε ≤ u r x) :
    (max (u r x * ((Q) r x - loss b N R (r-a))) 0)^2 ≤
      3*D * ((A.pair (u r) (u r) x / ε)^2 + (Z.pair (u r) (u r) x / ε)^2 + (timeD u r x)^2) := by
  have j := i.trans_le l
  let G := fun B : DiffusionSymbol I X => u r x * B.pair (log ∘ u r) (log ∘ u r) x
  have E : u r x * timeD (g₀) r x = timeD u r x := by
    have d := ((timeD_has (h r j x)).log (p r j x).ne').deriv
    exact (congrArg (u r x * ·) d).trans (mul_div_cancel₀ _ (p r j x).ne')
  have L : u r x * ((Q) r x - loss b N R (r-a)) ≤
      (r-a)^2 * G A + c*(r-a)^3 * G Z + -timeWeight b R (r-a) * timeD u r x := by
    apply (mul_le_mul_of_nonneg_left (sub_le_self _ (loss_nonneg b R n (sub_nonneg.mpr l)))
      (p r j x).le).trans
    simp only [quantity,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change u r x * ((r-a)^2 * A.pair _ _ _ + c*(r-a)^3 * Z.pair _ _ _ +
      -timeWeight b R (r-a) * timeD (g₀) r x) ≤ _
    rw [← E]
    unfold G
    exact le_of_eq (by ring)
  apply (square_bound m L b₁ b₂ b₃).trans
  have H (B : DiffusionSymbol I X) : (G B)^2 ≤ (B.pair (u r) (u r) x / ε)^2 := by
    unfold G
    rw [B.log_energy (h.slice j) (p r j),show u r x * (B.pair (u r) (u r) x / u r x ^ 2) =
      B.pair (u r) (u r) x / u r x by have := p r j x; field_simp]
    exact pow_le_pow_left₀ (div_nonneg (B.pair_nonneg _ _) (p r j x).le)
      (div_le_div_of_nonneg_left (B.pair_nonneg _ _) pos low) _
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (H A) (H Z)) le_rfl) (by positivity)

end DiffusionSymbol
end
end LiYau
