import LiYau.SymbolRowBound
import LiYau.FormPositiveLY

/-! # Local integrable bounds on both families of directional derivatives -/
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
variable {Z : DiffusionSymbol I X} {t α β weight : ℝ} {u : ℝ → X → ℝ}
variable {p : ℝ → X → X → ℝ}
variable [MeasurableSpace X] {τ : Measure X}

def DominatedAt (p : ℝ → X → X → ℝ) (τ : Measure X) (t : ℝ) (f : X → ℝ) (x : X) :=
  ∃ b : X → ℝ, Integrable b τ ∧ ∀ᶠ z in 𝓝 x, ∀ y, |A.pair f (p t y) z| ≤ b y

def JetBound (p : ℝ → X → X → ℝ) (τ : Measure X) (t : ℝ) (x : X) :=
  ∃ b : X → ℝ, Integrable b τ ∧ ∀ᶠ z in 𝓝 x, ∀ y,
    |p t z y| ≤ b y ∧ |deriv (fun s => p s z y) t| ≤ b y

variable {A}
theorem RowBound.dominated (h : A.RowBound Z p t weight α β) (w : 0 < weight)
    (j : JetBound p τ t x) (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    A.DominatedAt p τ t f x ∧ Z.DominatedAt p τ t g x := by
  obtain ⟨b,i,e⟩ := j
  let L := fun z => β + A.pair f f z + weight * Z.pair g g z
  have a : Continuous L := (continuous_const.add (A.pair_continuous c c)).add
    (continuous_const.mul (Z.pair_continuous d d))
  let C := |α| + (|L x|+1)
  have r : ∀ᶠ z in 𝓝 x, ∀ y,
      2 * |A.pair f (p t y) z| + weight * (2 * |Z.pair g (p t y) z|) ≤ C * b y := by
    filter_upwards [e,a.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |L x|))]
      with z hz k
    intro y
    refine (h z y f g c d).trans ?_
    unfold C
    rw [add_mul |α|]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz y).2 (abs_nonneg _)
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul k.le (hz y).1 (abs_nonneg _) (by positivity)
  constructor
  · refine ⟨_,i.const_mul C,?_⟩
    filter_upwards [r] with z hz
    intro y
    linarith only [hz y,abs_nonneg (A.pair f (p t y) z),
      mul_nonneg w.le (abs_nonneg (Z.pair g (p t y) z))]
  refine ⟨_,(i.const_mul C).div_const weight,?_⟩
  filter_upwards [r] with z hz
  intro y
  apply (le_div_iff₀ w).mpr
  linarith only [hz y,abs_nonneg (A.pair f (p t y) z),
    mul_nonneg w.le (abs_nonneg (Z.pair g (p t y) z))]
end DiffusionSymbol
end
end LiYau
