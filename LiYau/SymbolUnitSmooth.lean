import LiYau.SymbolThreshold
import LiYau.FormLargeCut
import LiYau.FormIntrinsicC
import LiYau.FormLaplacianAlgebra
import LiYau.FormTight

/-! # Smoothing a spatial cutoff at unit time -/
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
variable {M Λ δ : ℝ} (m : 0 < M) (l : 0 ≤ Λ) (v : 0 < δ)
  (L : A.PointwiseLY p M Λ δ)
include m l v L

theorem flat_unit (x : X) {a : ℝ} (w : Continuous f) (k : HasCompactSupport f)
    (j : ∀ y, |f y-a| ≤ 1) (e : ∀ y ∈ ball x (4*(√Λ + 2*√M)), f y = a) :
    |evolve μ p f 1 x - a| ≤ 1/4 := by
  have := s.locallyFinite
  have := s.full
  have H := A.isClosure s
  have Y := (pointwise_iff K H q.rows).mp L
  have I := H.intrinsic s d
  have P := K.conservative _ _ I m l v Y one_pos x
  obtain ⟨J,T⟩ := K.first_moment _ _ I m l v Y one_pos x
  simp only [mul_one] at T
  have Z := K.integrable one_pos x
  have F : Integrable (fun y => p 1 x y * f y) μ :=
    (((K.spatial 1 one_pos).comp (continuous_const.prodMk continuous_id) : Continuous (p 1 x)).mul w).integrable_of_hasCompactSupport k.mul_left
  let C := √Λ + 2*√M
  have U : 0 < C := by unfold C; positivity
  unfold evolve
  rw [show a = ∫ y, p 1 x y * a ∂μ by rw [integral_mul_const,P,one_mul],
    ← integral_sub F (Z.mul_const a)]
  apply abs_integral_le_integral_abs.trans
  apply le_of_mul_le_mul_left _ (show 0 < 4*C by positivity)
  rw [← integral_const_mul]
  apply le_trans _ (show (∫ y, dist x y*p 1 x y ∂μ) ≤ 4*C*(1/4) by linarith)
  apply integral_mono ((F.sub (Z.mul_const a)).abs.const_mul _) J
  intro y
  simp only [Pi.sub_apply]
  rw [← mul_sub,abs_mul,abs_of_pos (K.pos _ one_pos x y)]
  by_cases h : y ∈ ball x (4*C)
  · rw [e y h,sub_self,abs_zero,mul_zero,mul_zero]
    exact mul_nonneg dist_nonneg (K.pos _ one_pos x y).le
  rw [mem_ball,dist_comm] at h
  exact mul_le_mul (not_lt.mp h) (mul_le_of_le_one_right (K.pos _ one_pos x y).le (j y))
    (mul_nonneg (K.pos _ one_pos x y).le (abs_nonneg _)) dist_nonneg

theorem unit_bounds {B r : ℝ} {z : X} (b : 0 < B)
    (F : letI := s.locallyFinite
         (A.dirichlet s).SpatialCut (A.isClosure s).dominant z r B f g) (x : X) :
    let u := evolve μ p f 1
    |A.operator s u x| ≤ B ∧ A.pair u u x ≤ (√(2*(M+Λ)))^2 := by
  have := s.locallyFinite
  have := s.full
  let u := evolve μ p f 1
  have H := A.isClosure s
  have I := H.intrinsic s d
  have C : CMDiff ∞ u := (evolve_smooth (μ:=μ) q F.cont F.compact).slice (show (1:ℝ) ∈ Ioi 0 by simp)
  have Y : A.PointwiseLY p (M+Λ) ((M+Λ)/1^2) δ := by
    intro t ht o y
    have := L t ht o y
    rw [add_div M Λ t]
    linarith [div_nonneg l ht.le]
  have W := (K.LY_to_doubling_wbe _ _ I (by positivity : 0 < M+Λ) v one_pos
    ((pointwise_iff K H q.rows).mp Y)).2
  have R (y) : |f y| ≤ 1 := by rw [abs_of_nonneg (F.range y).1];exact (F.range y).2
  obtain ⟨a,w,h,j,_⟩ := F.lap
  have L' := pointwise_operator s C (K.pair_continuous one_pos j) (K.laplacian_heat F.lap one_pos)
  have U : ∀ᵐ y ∂μ, |A.operator s u y| ≤ B := by
    have Z : ∀ᵐ y ∂μ, |w y| ≤ B := by
      filter_upwards [j,F.bound] with y hy hz
      rwa [hy]
    filter_upwards [K.heat_version one_pos w,(A.dirichlet s).heat_abs_bound zero_le_one b.le Z]
      with y hy hz
    rw [← L']
    change |∫ z, p 1 y z * g z ∂μ| ≤ B
    rwa [K.pair_eq one_pos y j,← hy]
  have V : ∀ᵐ y ∂μ, A.pair u u y ≤ (√(2*(M+Λ)))^2 := by
    filter_upwards [W 1 one_pos (by norm_num) f F.cont.measurable 1 R F.compact,
      H.gamma_smooth C] with y hy he
    erw [he,sqrt_one,div_one,mul_one] at hy
    exact (Real.sq_sqrt (A.pair_nonneg _ _)).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hy 2)
  exact ⟨closure_minimal Subset.rfl (isClosed_le (A.op_smooth s C).continuous.abs continuous_const)
    (Measure.dense_of_ae U x),closure_minimal Subset.rfl
      (isClosed_le (A.pair_continuous C C) continuous_const) (Measure.dense_of_ae V x)⟩
end DiffusionSymbol
end
end LiYau
