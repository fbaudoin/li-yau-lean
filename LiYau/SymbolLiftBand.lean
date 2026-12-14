import LiYau.SymbolLiftScale
import LiYau.SymbolThreshold

/-! # First-order cutoff tests from level bands -/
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

variable {A} {Z : DiffusionSymbol I X} {r B C : ℝ}


open LiYau.Interval

private theorem constant_cost {q : ℝ} (e : g =ᶠ[𝓝 x] fun _ => q) (b : 0 ≤ B) :
    A.LiftCost Z g x 1 B := by
  have z : A.pair g g x = 0 := by
    rw [A.pair_congr e]
    simp [pair,mvfderiv_const]
  exact (liftCost_flat (Z:=Z) (v:=1) (K:=1) z).rescale
    (r:=1) (by rw [one_smul]) (by simpa [z])

private theorem affine_cost {a W η : ℝ} (p : 0 < W) (l : 0 < η) (h : CMDiff ∞ f)
    (t : A.LiftCost Z f x 1 (η*W^2)) (b : ∀ t, |deriv transition t| ≤ B) :
    A.LiftCost Z (fun y => transition ((-1/W)*(f y-a)+1)) x 1 (η*B^2) := by
  let φ := fun z : ℝ => (-1/W)*(z-a)+1
  have d : HasDerivAt φ (-1/W) (f x) := by
    simpa only [mul_one] using! ((((hasDerivAt_id' (f x)).sub_const a).const_mul (-1/W)).add_const 1)
  have e := ((threshold_smooth.differentiable (by simp) (φ (f x))).hasDerivAt.comp (f x) d)
  have E := scalar_differential h e.differentiableAt
  rw [e.deriv] at E
  apply t.rescale E
  calc
    _ = η * (deriv transition (φ (f x)))^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((b _).trans (le_abs_self _))) l.le

/-- Only the differential of f on the open band needs a lift. -/
theorem lift_band {a W η : ℝ} (p : 0 < W) (l : 0 < η) (h : CMDiff ∞ f)
    (k : IsCompact {x | f x ≤ a+W}) (b : ∀ t, |deriv transition t| ≤ B)
    (t : {x | a < f x ∧ f x < a+W} ⊆ closure {x | A.LiftCost Z f x 1 (η*W^2)}) :
    ∃ g : X → ℝ, CMDiff ∞ g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, a+W ≤ f x → g x = 0) ∧
      (∀ x, f x ≤ a → g x = 1) ∧ Dense {x | A.LiftCost Z g x 1 (η*B^2)} := by
  let u := fun x => (-1/W)*(f x-a)+1
  have U : CMDiff ∞ u := (contMDiff_const.mul (h.sub contMDiff_const)).add contMDiff_const
  have one (x) (i : f x < a+W/4) : transition (u x) = 1 := by
    apply transition_one
    unfold u
    field_simp
    linarith
  have zero (x) (i : a+3*W/4 < f x) : transition (u x) = 0 := by
    apply transition_zero
    unfold u
    field_simp
    linarith
  refine ⟨transition ∘ u,threshold_smooth.contMDiff.comp U,?_,?_,
    fun x i => zero x (by linarith),fun x i => one x (by linarith),?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact k
    intro x hx
    change f x ≤ a+W
    exact le_of_not_gt fun i => hx (zero x (by linarith))
  · intro x
    exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  intro x
  by_cases i : a < f x ∧ f x < a+W
  · exact closure_mono (fun _ m => affine_cost p l h m b) (t i)
  apply subset_closure
  rcases not_and_or.mp i with j|j
  · exact constant_cost ((h.continuous.continuousAt.eventually
      (gt_mem_nhds (show f x < a+W/4 by linarith))).mono one) (by positivity)
  exact constant_cost ((h.continuous.continuousAt.eventually
    (lt_mem_nhds (show a+3*W/4 < f x by linarith))).mono zero) (by positivity)
end DiffusionSymbol
end
end LiYau
