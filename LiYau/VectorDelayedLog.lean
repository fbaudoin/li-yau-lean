import LiYau.VectorDelayedTime

/-! # Exponential relative bounds for the horizontal gradient and time derivative -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
include B K

theorem delayed_relative [Nontrivial X] (q : WeakRegular μ V) (w : SubunitDistance V)
    (l : IsLeast (form μ V).positiveSpectrum r) (j : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 2*s, ∀ v : H₂, (∀ᵐ y ∂μ, 0 ≤ v y) → ∀ x,
      ∃ d : ℝ, HasDerivAt (fun z => ∫ y, p z x y * v y ∂μ) d t ∧
        horizontalNorm V (fun z => ∫ y, p t z y * v y ∂μ) x + |d| ≤
          C * exp (-(r*t)) * ∫ y, p t x y * v y ∂μ := by
  obtain ⟨C,c,i⟩ := delayed_lip B K q w l j
  obtain ⟨D,d,b⟩ := delayed_time B K w l j
  obtain ⟨m,n,a⟩ := heat_positive B K w j
  refine ⟨(C+D)/m,by positivity,fun t h v e x => ?_⟩
  have ht : 0 < t := by linarith
  obtain ⟨y,z,g⟩ := b t h v x
  have r₁ := i t h _ (Lp.memLp v) 0
  simp only [sub_zero] at r₁
  have p₁ : 0 ≤ ∫ y, |v y| ∂μ := integral_nonneg (fun _ => abs_nonneg _)
  have f := slope_bound w (q.pair B K ht (Lp.memLp v))
    (by positivity : 0 ≤ C * exp (-(r*t)) * ∫ y, |v y| ∂μ) r₁ x
  have p₂ : m * (∫ y, |v y| ∂μ) ≤ ∫ y, p t x y * v y ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (((Lp.memLp v).integrable (by norm_num)).abs.const_mul _)
      ((K.mem ht x).integrable_mul (Lp.memLp v)) ?_
    filter_upwards [e] with z h'
    change m * |v z| ≤ p t x z * v z
    rw [abs_of_nonneg h']
    exact mul_le_mul_of_nonneg_right (a t (by linarith) x z) h'
  refine ⟨y,z,(add_le_add f g).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p₂ (by positivity))
  exact le_of_eq (by field_simp)


omit B K in
theorem log_cost {d a M y t r : ℝ} (p : 0 < y) (i : 0 ≤ a)
    (b : a + |d| ≤ M * exp (-(r*t)) * y) (h : 0 < t) (l : 0 < r) (c : 0 ≤ M) :
    (a / y)^2 - d / y ≤ ((M^2 + M) / r)/t := by
  have v : exp (-(r*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have f : a/y ≤ M * exp (-(r*t)) := (div_le_iff₀ p).mpr (by linarith [abs_nonneg d])
  have g : -(d / y) ≤ M * exp (-(r*t)) := by
    rw [← neg_div,div_le_iff₀ p]
    linarith [neg_le_abs d]
  have z : exp (-(r*t)) ≤ 1/(r*t) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (r*t)])
  have o := pow_le_pow_left₀ (div_nonneg i p.le) f 2
  rw [mul_pow] at o
  have e : exp (-(r*t))^2 ≤ exp (-(r*t)) :=
    pow_le_of_le_one (exp_pos _).le v (by decide)
  calc
    _ ≤ (M^2 + M) * exp (-(r*t)) := by nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg M)]
    _ ≤ (M^2 + M) * (1/(r*t)) := by gcongr
    _ = _ := by field_simp

end
end LiYau.VectorForm
