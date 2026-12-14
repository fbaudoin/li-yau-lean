import LiYau.SymbolSplitVertical

/-! # Passing gradient estimates to bounded limits of smooth functions -/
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

open Curvature
variable [I.Boundaryless]

variable [IsLocallyFiniteMeasure μ] {φ : X → ℝ} {M B : ℝ} {v : ℕ → X → ℝ}

def weightedDiv (A : DiffusionSymbol I X) (s : SmoothDensity I μ ν)
    (f φ : X → ℝ) (x : X) := A.operator s f x * φ x + A.pair f φ x

include s
omit [I.Boundaryless] [IsLocallyFiniteMeasure μ] in
theorem weightedDiv_regular (c : CMDiff ∞ f) (j : CMDiff ∞ φ) (k : HasCompactSupport φ) :
    Continuous (A.weightedDiv s f φ) ∧ HasCompactSupport (A.weightedDiv s f φ) := by
  refine ⟨(((A.op_smooth s c).continuous.mul j.continuous).add (A.pair_continuous c j)),
    k.mul_left.add ?_⟩
  rw [show A.pair f φ = A.pair φ f from funext (A.pair_comm _ _)]
  exact A.pair_support _ k

omit [I.Boundaryless] in
theorem weightedDiv_parts (c : CMDiff ∞ f) (d : CMDiff ∞ g) (j : CMDiff ∞ φ)
    (k : HasCompactSupport φ) :
    (∫ x, A.pair f g x * φ x ∂μ) = -(∫ x, A.weightedDiv s f φ x * g x ∂μ) := by
  have P := A.op_parts s c (j.mul d) k.mul_right
  have Q : A.pair f (φ*g) = fun x => A.pair f g x * φ x + A.pair f φ x * g x := by
    ext x
    rw [A.pair_leibniz c j d]
    ring
  have F := ((A.pair_continuous c d).mul j.continuous).integrable_of_hasCompactSupport
    (μ:=μ) k.mul_left
  have G := ((A.pair_continuous c j).mul d.continuous).integrable_of_hasCompactSupport
    (μ:=μ) (show HasCompactSupport (A.pair f φ) by
      rw [show A.pair f φ = A.pair φ f from funext (A.pair_comm _ _)]
      exact A.pair_support _ k).mul_right
  have H := ((A.op_smooth s c).continuous.mul (j.mul d).continuous).integrable_of_hasCompactSupport
    (μ:=μ) k.mul_right.mul_left
  erw [Q,integral_add F G] at P
  simp only [weightedDiv,add_mul,mul_assoc]
  erw [integral_add H G]
  simp only [Pi.mul_apply] at P ⊢
  linarith only [P]

omit [I.Boundaryless] in
/-- Lower semicontinuity against one nonnegative smooth test follows by
polarization against the limiting gradient and one integration by parts. -/
theorem weighted_energy_limit (c : CMDiff ∞ f) (d : ∀ n, CMDiff ∞ (v n))
    (p : ∀ n x, |v n x| ≤ M) (l : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x)))
    (j : CMDiff ∞ φ) (k : HasCompactSupport φ) (u : ∀ x, 0 ≤ φ x)
    (b : ∀ n, (∫ x, A.pair (v n) (v n) x * φ x ∂μ) ≤ B) :
    (∫ x, A.pair f f x * φ x ∂μ) ≤ B := by
  obtain ⟨C,K⟩ := weightedDiv_regular (A:=A) s c j k
  have I := C.integrable_of_hasCompactSupport (μ:=μ) K
  have Q : Tendsto (fun n => ∫ x, A.weightedDiv s f φ x * v n x ∂μ)
      atTop (𝓝 (∫ x, A.weightedDiv s f φ x * f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |A.weightedDiv s f φ x| *M)
      (fun n => (C.mul (d n).continuous).aestronglyMeasurable) (I.abs.mul_const M)
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
      exact mul_le_mul_of_nonneg_left (p n x) (abs_nonneg _)
    exact ae_of_all _ fun x => (l x).const_mul _
  have L := Q.neg
  simp only [← weightedDiv_parts s c c j k] at L
  have F {a b : X → ℝ} (a₀ : CMDiff ∞ a) (b₀ : CMDiff ∞ b) :
      Integrable (fun x => A.pair a b x * φ x) μ :=
    ((A.pair_continuous a₀ b₀).mul j.continuous).integrable_of_hasCompactSupport k.mul_left
  have P := le_of_tendsto' (L.const_mul 2)
    (b:=(∫ x, A.pair f f x * φ x ∂μ) + B) (fun n => by
      rw [← weightedDiv_parts s c (d n) j k]
      apply le_trans _ (add_le_add le_rfl (b n))
      rw [← integral_const_mul,← integral_add (F c c) (F (d n) (d n))]
      apply integral_mono ((F c (d n)).const_mul _) ((F c c).add (F (d n) (d n)))
      intro x
      simp only [Pi.add_apply]
      have h := A.young f (v n) x
      linarith only [mul_le_mul_of_nonneg_right
        (le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)) h) (u x)])
  linarith only [P]
end DiffusionSymbol
end
end LiYau
