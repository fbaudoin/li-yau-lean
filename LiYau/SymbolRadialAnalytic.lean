import LiYau.SymbolRadial

/-! # Generalized CD with coordinate growth conditions at infinity -/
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
variable [I.Boundaryless]

theorem exterior_exhaustion {D : Set X} (k : IsCompact D) (c : CMDiff ∞ f)
    (h : ∀ r : ℝ, IsCompact {x | f x ≤ r}) (l : ∀ x, 0 < f x)
    {B : ℝ} (w : ∀ x ∉ D, -(B*f x) ≤ A.operator s f x ∧ A.pair f f x ≤ B*(f x)^2) :
    ∃ B, A.Bumps s B := by
  have P := (A.op_smooth s c).continuous.div c.continuous (fun x => (l x).ne')
  have Q := (A.pair_continuous c c).div (c.continuous.pow 2) (fun x => by
    exact (sq_pos_of_pos (l x)).ne')
  obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn P.continuousOn
  obtain ⟨N,n⟩ := k.exists_bound_of_continuousOn Q.continuousOn
  let C := |B|+|M|+|N|
  apply bumps_of_exhaustion s (show 0 ≤ C by unfold C; positivity) c h
  intro x
  refine ⟨(l x).le,?_⟩
  have R : -C ≤ A.operator s f x / f x ∧ A.pair f f x / (f x)^2 ≤ C := by
    by_cases i : x ∈ D
    · have a : |A.operator s f x / f x| ≤ M := m x i
      have b : |A.pair f f x / (f x)^2| ≤ N := n x i
      unfold C
      constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp b).2,le_abs_self M,
        le_abs_self N,abs_nonneg B,abs_nonneg M,abs_nonneg N]
    have U : B ≤ C := by unfold C; linarith [le_abs_self B,abs_nonneg M,abs_nonneg N]
    exact ⟨(neg_le_neg U).trans ((le_div_iff₀ (l x)).mpr (by rw [neg_mul];exact (w x i).1)),
      ((div_le_iff₀ (sq_pos_of_pos (l x))).mpr (w x i).2).trans U⟩
  rw [le_div_iff₀ (l x),neg_mul,div_le_iff₀ (sq_pos_of_pos (l x))] at R
  exact R

variable {ι : Type*} {u : ι → X → ℝ} {F : Finset ι}
  (c : ∀ i, CMDiff ∞ (u i)) (h : ∀ r : ℝ, IsCompact {x | radiusSq u F x ≤ r})
  {D : Set X} (compact : IsCompact D) {C : ℝ} (pos : 0 ≤ C)
  (drift : ∀ x ∉ D, -(C*radiusSq u F x) ≤ ∑ i ∈ F, u i x * A.operator s (u i) x)
  (energy : ∀ x ∉ D, (∑ i ∈ F, A.pair (u i) (u i) x) ≤ C*radiusSq u F x)
include c h compact pos drift energy

theorem radial_bumps : ∃ B, A.Bumps s B := by
  apply exterior_exhaustion s compact (radius_smooth c F) h (radius_pos F) (B:=4*C)
  intro x i
  have P := radius_pos (u:=u) F x
  have Q : 0 ≤ ∑ j ∈ F, A.pair (u j) (u j) x :=
    Finset.sum_nonneg fun _ _ => A.pair_nonneg _ _
  constructor
  · rw [radius_operator c s F]
    linarith only [drift x i,Q,mul_nonneg pos P.le]
  apply (A.radius_energy c F x).trans
  have W : (∑ j ∈ F, (u j x)^2) ≤ radiusSq u F x := le_add_of_nonneg_right one_pos.le
  linarith only [mul_le_mul_of_nonneg_right W Q,mul_le_mul_of_nonneg_left (energy x i) P.le]

variable [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include j cd n y k

theorem radial_analytic :
    A.GradientBounds Z μ p ∧ (∀ r > 0, ∀ x, (∫ y, p r x y ∂μ) = 1) :=
  (analytic_iff_bumps s d q K j cd n y k).mpr (radial_bumps s c h compact pos drift energy)

theorem radial_li_yau :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  obtain ⟨w,mass⟩ := radial_analytic s c h compact pos drift energy d q K j cd n y k
  exact cd_li_yau s d q K mass j cd n y k w
end DiffusionSymbol
end
end LiYau
