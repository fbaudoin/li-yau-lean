import LiYau.LieHeat
import LiYau.FormCoreRate

/-! # Testing exponential gradient rates on the smooth horizontal core -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B
variable [I.Boundaryless] [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (K : h.Kernel p) {t R c : ℝ}
include K

open Kernel


theorem smooth_rate_iff (r : ℝ) : r ∈ h.formRates d p ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
    ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
      C * exp (-(r*t)) * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  constructor
  · rintro ⟨C,c,q⟩
    refine ⟨C,c,fun t ht f l k x => ?_⟩
    obtain ⟨a,e⟩ := B.mem f l k
    have j := B.heat_smooth K ht l k
    have u : horizontalNorm V f =ᵐ[μ] fun y => √(h.localGamma d f y) := by
      filter_upwards [B.gamma_core d l k] with y hy
      rw [hy]; rfl
    have b := (K.real_rate_iff h d ht e (mul_nonneg c (exp_pos (-(r*t))).le)).mpr
      (q t ht f ⟨a,e⟩)
    have z : ∀ᵐ x ∂μ, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        C * exp (-(r*t)) * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
      filter_upwards [B.gamma_smooth d j,b] with y i v
      rw [i] at v
      refine v.trans_eq (congrArg (C * exp (-(r*t)) * ·) ?_)
      apply integral_congr_ae
      filter_upwards [u] with z hz
      rw [hz]
    have w := K.pair_continuous ht ((h.formSlope_rep d e).trans u.symm)
    exact closure_minimal Subset.rfl (isClosed_le (horizontalNorm_continuous V j)
      (continuous_const.mul w)) (Measure.dense_of_ae z x)
  rintro ⟨C,c,q⟩
  refine ⟨C,c,?_⟩
  rintro t ht f ⟨a,e⟩
  apply (K.real_rate_iff h d ht e (mul_nonneg c (exp_pos _).le)).mp
  refine K.gradient_dense h d ht B.dense ?_ e
  rintro v ⟨g,i,k,j⟩
  apply (K.real_gradient_iff h d ht j).mpr
  filter_upwards [B.gamma_smooth d (B.heat_smooth K ht i k)] with x w
  rw [w]
  refine (q t ht g i k x).trans_eq (congrArg (C * exp (-(r*t)) * ·) ?_)
  apply integral_congr_ae
  filter_upwards [B.gamma_core d i k] with y hy
  rw [hy];rfl

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
