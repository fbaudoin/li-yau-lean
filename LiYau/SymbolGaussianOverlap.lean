import LiYau.SymbolCommonRange
import LiYau.SymbolBands

/-! # Gaussian growth on arbitrarily distant annuli -/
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
variable (Z : DiffusionSymbol I X)

/-- There are arbitrarily distant annuli of width exp(-BR²) on which
squared lengths in the common range compare with constant exp(BR²).
The comparison is only required on a dense subset of each annulus. -/
def GaussianOverlap (o : X) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ R₀ : ℝ, 0 < R₀ →
    ∃ R ≥ R₀, outerBand o R (exp (-B*R^2)) ⊆ closure {x : X |
      ∀ ξ η : TangentSpace I x →L[ℝ] ℝ, Z.map x ξ = A.map x η →
        η (A.map x η) ≤ exp (B*R^2) * ξ (Z.map x ξ)}

variable {A Z} {o : X}

private theorem gaussian_window {B R ε : ℝ} (b : 0 ≤ B) (p : 0 < ε)
    (r : |log ε|+1 ≤ R) :
    exp (B*R^2)^11 * exp (-R^2/(4*(1/(4*(11*B+1))))) ≤ ε := by
  have P : 0 < 11*B+1 := by positivity
  have E : -R^2/(4*(1/(4*(11*B+1)))) = -R^2*(11*B+1) := by field_simp
  rw [← Real.exp_natCast_mul,← Real.exp_add,E,← Real.le_log_iff_exp_le p]
  push_cast
  have H : 1 ≤ R := by linarith [abs_nonneg (log ε)]
  nlinarith [neg_le_abs (log ε)]

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless]

theorem GaussianOverlap.band (h : A.GaussianOverlap Z o) : ∃ T > 0, A.BandAt Z o T := by
  obtain ⟨B,b,H⟩ := h
  have b₁ : 0 ≤ B+1 := by positivity
  refine ⟨1/(4*(11*(B+1)+1)),by positivity,?_⟩
  intro W ε R₀ w p r
  obtain ⟨R,l,q⟩ := H (max R₀ (max W (|log ε|+1))) (lt_max_of_lt_left r)
  have L := (le_max_right _ _).trans l
  have E := (le_max_right _ _).trans L
  have I : 1 ≤ R := by linarith [abs_nonneg (log ε)]
  have U : W / exp ((B+1)*R^2) ≤ exp (-B*R^2) := by
    rw [div_le_iff₀ (exp_pos _),← exp_add,show -B*R^2+(B+1)*R^2 = R^2 by ring]
    exact ((le_max_left _ _).trans L).trans
      (le_trans (by nlinarith : R ≤ R^2+1) (Real.add_one_le_exp _))
  refine ⟨R,exp ((B+1)*R^2),(le_max_left _ _).trans l,one_le_exp_iff.mpr (by positivity),
    gaussian_window b₁ p E,?_⟩
  have S : outerBand o R (W / exp ((B+1)*R^2)) ⊆ outerBand o R (exp (-B*R^2)) :=
    fun _ hx => ⟨ball_subset_ball (add_le_add_right U _) hx.1,hx.2⟩
  apply (S.trans q).trans
  apply closure_mono
  intro x hx
  apply overlapAt_of_common (exp_pos _).le
  intro ξ η e
  apply (hx ξ η e).trans
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (Z.nonneg _ _)

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless] in
theorem gaussian_of_common {B : ℝ} (b : 0 ≤ B)
    (h : Dense {x : X | ∀ ξ η : TangentSpace I x →L[ℝ] ℝ, Z.map x ξ = A.map x η →
      η (A.map x η) ≤ exp (B*(1+dist x o ^ 2))*ξ (Z.map x ξ)}) :
    A.GaussianOverlap Z o := by
  refine ⟨10*B,by positivity,?_⟩
  intro R₀ r
  let R := R₀ + 2
  let W := exp (-(10*B)*R^2)
  have w : W ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have P : 1 ≤ R := by unfold R; linarith
  refine ⟨R,by unfold R; linarith,?_⟩
  intro x hx
  have U : IsOpen (outerBand o R W) := isOpen_ball.sdiff isClosed_closedBall
  apply _root_.mem_closure_iff.mpr
  intro D d m
  obtain ⟨y,⟨hy,j⟩,k⟩ := _root_.mem_closure_iff.mp (h x) (D ∩ outerBand o R W)
    (d.inter U) ⟨m,hx⟩
  refine ⟨y,hy,?_⟩
  intro ξ η e
  apply le_trans (k ξ η e)
  apply mul_le_mul_of_nonneg_right _ (Z.nonneg _ _)
  rw [exp_le_exp]
  have L : dist y o ≤ 3*R := by
    have := mem_ball.mp j.1
    change dist y o < 2*R+1+W at this
    unfold R at *
    linarith
  have I : 1+dist y o ^ 2 ≤ 10*R^2 := by
    nlinarith [pow_le_pow_left₀ dist_nonneg L 2]
  linarith only [mul_le_mul_of_nonneg_left I b]
end DiffusionSymbol
end
end LiYau
