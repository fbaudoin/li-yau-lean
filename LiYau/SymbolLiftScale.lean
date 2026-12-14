import LiYau.SymbolLiftTests

/-! # Rescaling pointwise lifts -/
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

theorem pair_rescale (A : DiffusionSymbol I X)
    (e : mvfderiv I g x = r • mvfderiv I f x) (b : X → ℝ) :
    A.pair g b x = r * A.pair f b x := by
  simp only [pair,e,map_smul,smul_eq_mul]

theorem energy_rescale (A : DiffusionSymbol I X)
    (e : mvfderiv I g x = r • mvfderiv I f x) :
    A.pair g g x = r^2 * A.pair f f x := by
  simp only [pair,e,map_smul,smul_eq_mul,smul_apply,sq,mul_assoc]

omit [IsManifold I ∞ X] in
theorem scalar_differential (h : CMDiff ∞ f) {φ : ℝ → ℝ}
    (d : DifferentiableAt ℝ φ (f x)) :
    mvfderiv I (φ ∘ f) x = deriv φ (f x) • mvfderiv I f x := by
  ext u
  rw [mvfderiv_comp_apply x d.mdifferentiableAt ((h x).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv,d.hasDerivAt.hasFDerivAt.fderiv,smul_apply,smul_eq_mul,mul_comm]
  rfl

omit [IsManifold I ∞ X] in
theorem scaled_differential (h : CMDiff ∞ f) (r : ℝ) (x : X) :
    mvfderiv I (r • f) x = r • mvfderiv I f x := by
  have H := (hasDerivAt_id' (f x)).const_mul r
  simpa only [H.deriv,mul_one] using! scalar_differential (I:=I) h H.differentiableAt

theorem LiftCost.rescale (t : A.LiftCost Z f x 1 B)
    (e : mvfderiv I g x = r • mvfderiv I f x) (m : r^2*B ≤ C) :
    A.LiftCost Z g x 1 C := by
  obtain ⟨p,w,y,h,j,u,v,a,b,c,d⟩ := t
  simp only [one_pow,one_mul] at b c d
  have W := scaled_differential h r x
  have Y := scaled_differential j r x
  refine ⟨?_,r • w,r • y,contMDiff_const.mul h,contMDiff_const.mul j,
    fun z => ?_,fun z => ?_,?_,?_,?_,?_⟩
  · rw [A.energy_rescale e]
    exact (mul_le_mul_of_nonneg_left p (sq_nonneg _)).trans m
  · rw [A.pair_rescale W,A.pair_rescale e,u]
  · rw [A.pair_rescale Y,Z.pair_rescale W,v]
  · rw [A.energy_rescale W]
    exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans m
  · rw [one_mul,Z.energy_rescale W]
    exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans m
  · rw [one_pow,one_mul,A.energy_rescale Y]
    exact (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans m
  rw [one_pow,one_mul,Z.energy_rescale Y]
  exact (mul_le_mul_of_nonneg_left d (sq_nonneg _)).trans m
end DiffusionSymbol
end
end LiYau
