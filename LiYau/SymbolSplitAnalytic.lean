import LiYau.SymbolSplitBern
import LiYau.SymbolSplitVertical
import LiYau.SymbolFirstWindow
import LiYau.SymbolSquareGraph

/-! # Deriving both heat assumptions under bounded overlap with arbitrary coupling -/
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
include s
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
variable {Λ : ℝ} (tr : A.BoundedOverlap Z Λ) (lΛ : 0 ≤ Λ)
include cd n y k tr lΛ j
theorem split_gradients : A.GradientBounds Z μ p := by
  have := s.locallyFinite
  intro f h l a T i r
  let u := evolve μ p f
  let c := min (ρ/(2+1000*T)) (1/(1+T*Λ))
  have P := i.trans r
  have m : 0 < c := by unfold c; positivity
  have e : c*(2+1000*T) ≤ 2*ρ := by
    apply le_trans _ (show ρ ≤ 2*ρ by linarith)
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have MΛ : c*T*Λ ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 1+T*Λ)).mp (show c ≤ 1/(1+T*Λ) from min_le_right _ _)
    linarith only [H,m]
  let M := 1+2*|ρ₁| *T+4*κ/c
  have N : 0 < M := by unfold M; positivity
  obtain ⟨B,b⟩ := data_bound s K h l
  let W := A.doubleBern Z u (a/2) c M B
  have S := evolve_smooth (μ:=μ) q h.continuous l
  have I := half_pos i
  have L := (half_lt_self i).trans r
  obtain ⟨F,H⟩ := finite_horizontal s K q h l (a/2) T I L
  obtain ⟨G,J⟩ := split_vertical s d tr lΛ j q K cd n k y f h l (a/2) T I L
  have U (t : ℝ) (p : 0 < t) (x : X) : M*(u t x * u t x) ≤ M*B^2 := by
    rw [← sq]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((b t p x).1.trans (le_abs_self _))) N.le
  have zero (x : X) : W (a/2) x ≤ 0 := by
    simp only [W,doubleBern,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,sub_self]
    linarith only [U _ I x]
  obtain ⟨B₀,b₀⟩ := evolve_size s K h l
  let cost := fun t => splitCost A Z T c M (u t)
  have bound (t : ℝ) (ht : t ∈ Icc (a/2) T) :
      Integrable (cost t) μ ∧ (∫ x, cost t x ∂μ) ≤ 1000*T*F+1000*c*T^2*G+4*M*B₀ := by
    have V := b₀ t (I.trans_le ht.1)
    have X₁ := (H t ht).1.const_mul (1000*T)
    have X₂ := (J t ht).1.const_mul (1000*c*T^2)
    have X₃ := V.2.1.const_mul (4*M)
    refine ⟨(X₁.add X₂).add X₃,?_⟩
    unfold cost splitCost splitWeight
    erw [integral_add (X₁.add X₂) X₃,integral_add X₁ X₂,integral_const_mul,
      integral_const_mul,integral_const_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (H t ht).2 (by positivity))
      (mul_le_mul_of_nonneg_left (J t ht).2 (by positivity)))
      (mul_le_mul_of_nonneg_left V.2.2 (by positivity))
  refine ⟨max (M*B^2/(a/2)) (M*B^2/(c*(a/2)^2)),fun t ht x => ?_⟩
  have C : ContinuousOn cost.uncurry (Icc (a/2) t ×ˢ univ) := by
    intro x hx
    have L := I.trans_le hx.1.1
    exact (((continuousAt_const.mul (A.pair_smooth isOpen_Ioi S _ L _).continuousAt).add
      (continuousAt_const.mul (Z.pair_smooth isOpen_Ioi S _ L _).continuousAt)).add
        (continuousAt_const.mul ((S _ L _).continuousAt.pow 2))).continuousWithinAt
  have P₀ (r : ℝ) (x : X) : 0 ≤ cost r x := by
    have := A.pair_nonneg (u r) x
    have := Z.pair_nonneg (u r) x
    unfold cost splitCost splitWeight
    positivity
  have Y : W t x ≤ 0 := Comparison.first_comparison s d (double_smooth S) I
    ((half_lt_self i).le.trans ht.1) zero C (fun r _ => P₀ r)
    (fun r hr g dg wg => split_sub s tr lΛ j cd n k m e MΛ S (fun _ => evolve_equation s K q h l)
      I hr.1 (hr.2.le.trans ht.2) rfl B dg wg)
    (fun r hr => bound r ⟨hr.1,hr.2.trans ht.2⟩) x
  simp only [W,doubleBern,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at Y
  have E : a/2 ≤ t-a/2 := by linarith [ht.1]
  have g := A.pair_nonneg (u t) x
  have z := Z.pair_nonneg (u t) x
  have G' := mul_le_mul_of_nonneg_right E g
  have H' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ I.le E 2) (mul_nonneg m.le z)
  have L' := mul_nonneg N.le (mul_self_nonneg (u t x))
  change A.pair (u t) (u t) x ≤ _ ∧ Z.pair (u t) (u t) x ≤ _
  constructor
  · apply le_max_of_le_left
    rw [le_div_iff₀ I]
    linarith only [Y,G',L',mul_nonneg (mul_nonneg m.le (sq_nonneg (t-a/2))) z]
  apply le_max_of_le_right
  rw [le_div_iff₀ (by positivity)]
  linarith only [Y,H',L',mul_nonneg (I.le.trans E) g]

/-- Bounded overlap on a dense set implies both standing heat assumptions,
with no prescribed uniform bounds for the Laplacians of cutoffs. -/
theorem split_analytic :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  have := s.locallyFinite
  have w := split_gradients s d q K j cd n y k tr lΛ
  exact ⟨w,conservative_of_energy s d q K j cd n y k w (split_vertical s d tr lΛ j q K cd n k y)⟩

theorem split_fourth : A.FourthData μ p ∧ Z.FourthData μ p :=
  (analytic_iff_fourth s d q K j cd n y k).mp (split_analytic s d q K j cd n y k tr lΛ)
end DiffusionSymbol
end
end LiYau
