import LiYau.SymbolDoubleBern

/-! # Deriving both heat assumptions from spatial cutoffs -/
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
variable (D : A.LaplaceCutoffs s)
include cd n y k D
omit d [CompleteSpace X] in
theorem cutoff_gradients : A.GradientBounds Z μ p := by
  have := s.locallyFinite
  intro f h l a T i r
  let u := evolve μ p f
  let c := ρ/(2+T)
  have P := i.trans r
  have m : 0 < c := by unfold c; positivity
  have e : c*(2+T) ≤ 2*ρ := by
    rw [show c*(2+T) = ρ from div_mul_cancel₀ _ (by positivity)]
    linarith
  let M := 1+T+2*|ρ₁| *T+2*κ/c
  have N : 0 < M := by unfold M; positivity
  obtain ⟨B,b⟩ := data_bound s K h l
  let W := A.doubleBern Z u (a/2) c M B
  have S := evolve_smooth (μ:=μ) q h.continuous l
  have I := half_pos i
  have L := (half_lt_self i).trans r
  obtain ⟨F,H⟩ := finite_horizontal s K q h l (a/2) T I L
  obtain ⟨G,J⟩ := vertical_cutoffs s q K cd n k y D f h l (a/2) T I L
  have U (t : ℝ) (p : 0 < t) (x : X) : M*(u t x * u t x) ≤ M*B^2 := by
    rw [← sq]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((b t p x).1.trans (le_abs_self _))) N.le
  have zero (x : X) : W (a/2) x ≤ 0 := by
    simp only [W,doubleBern,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,sub_self]
    linarith only [U _ I x]
  have bound (t : ℝ) (ht : t ∈ Icc (a/2) T) :
      Integrable (fun x => max (W t x) 0) μ ∧ (∫ x, max (W t x) 0 ∂μ) ≤ T*F+c*T^2*G := by
    have v := I.trans_le ht.1
    have E : t-a/2 ≤ T := (sub_le_self t I.le).trans ht.2
    have Z' := ((H t ht).1.const_mul T).add ((J t ht).1.const_mul (c*T^2))
    have Y (x) : max (W t x) 0 ≤ T*A.pair (u t) (u t) x + c*T^2*Z.pair (u t) (u t) x := by
      have g := A.pair_nonneg (u t) x
      have z := Z.pair_nonneg (u t) x
      apply max_le _ (by positivity)
      simp only [W,doubleBern,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      linarith only [U t v x,mul_le_mul_of_nonneg_right E g,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr ht.1) E 2) (mul_nonneg m.le z)]
    have C : Continuous (W t) := ((double_smooth S).slice v).continuous
    have A' : Integrable (fun x => max (W t x) 0) μ :=
      Z'.mono' (C.max continuous_const).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)];exact Y x)
    refine ⟨A',(integral_mono A' Z' Y).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add ((H t ht).1.const_mul _) ((J t ht).1.const_mul _),
      integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (H t ht).2 P.le)
      (mul_le_mul_of_nonneg_left (J t ht).2 (by positivity))
  refine ⟨max (M*B^2/(a/2)) (M*B^2/(c*(a/2)^2)),fun t ht x => ?_⟩
  have Y : W t x ≤ 0 := Comparison.linear_comparison s D (double_smooth S) I
    ((half_lt_self i).le.trans ht.1) zero
    (fun r hr => double_sub s cd n k m e S (fun _ => evolve_equation s K q h l)
      I hr.1 (hr.2.trans ht.2) rfl B)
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

include j
theorem cutoff_analytic :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  have := s.locallyFinite
  have w := cutoff_gradients s q K cd n y k D
  exact ⟨w,conservative_of_energy s d q K j cd n y k w (vertical_cutoffs s q K cd n k y D)⟩

theorem cutoff_fourth : A.FourthData μ p ∧ Z.FourthData μ p :=
  (analytic_iff_fourth s d q K j cd n y k).mp (cutoff_analytic s d q K j cd n y k D)
end DiffusionSymbol
end
end LiYau
