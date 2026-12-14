import LiYau.SymbolFourthMass

/-! # Uniform bounds on both gradients from the translated estimate -/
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

variable (F : A.FourthData μ p) (G : Z.FourthData μ p)
include j cd n y F G
open Curvature

theorem fourth_gradients : A.GradientBounds Z μ p := by
  have := s.locallyFinite
  intro f c l a T i _
  let u := evolve μ p f
  obtain ⟨B,h⟩ := data_bound s K c l
  let δ := B+1
  let b := dimensionFactor κ ρ
  let v := 2*ρ/3
  have P : 0 < v := by unfold v; positivity
  have L : b = 1+κ/v := by unfold b dimensionFactor v; field_simp
  have S := evolve_smooth (μ:=μ) q c.continuous l
  have E (t) (ht : 0 < t) := evolve_equation s K q c l ht
  have low (t) (ht : 0 < t) (x) : 1 ≤ u t x + δ := by
    have H : -B ≤ u t x := (abs_le.mp (h t ht x).1).1
    unfold δ
    linarith
  let W := fun z : ℝ × ℝ × ℝ =>
    BG.coeff b (-ρ₁) z.1 * (z.2.1 * (z.2.2 + δ)) +
      BG.errorTerm b N (-ρ₁) z.1 * (z.2.2 + δ)^2
  have C : ContinuousOn W (Icc a T ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)) := by
    intro z hz
    have : 0 < z.1 := i.trans_le hz.1.1
    unfold W BG.coeff BG.errorTerm
    fun_prop (disch := positivity)
  obtain ⟨M,m⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn C
  refine ⟨max M (M/(v*a)),fun t ht x => ?_⟩
  have ht' := i.trans_le ht.1
  have J := fourth_shift A s S E j cd n P L (by unfold v;ring) d
    (F f c l) (G f c l) (finite_time s K c l) one_pos low ht' x
  have bound : A.pair (u t) (u t) x + v*t * Z.pair (u t) (u t) x ≤ M := by
    have D := m (t,timeD u t x,u t x) ⟨ht,abs_le.mp (h t ht' x).2,abs_le.mp (h t ht' x).1⟩
    refine le_trans ?_ ((le_abs_self _).trans D)
    have pos : 0 < u t x + δ := one_pos.trans_le (low t ht' x)
    change A.pair (u t) (u t) x / (u t x + δ)^2 + v*t * (Z.pair (u t) (u t) x / (u t x + δ)^2) ≤
      BG.coeff b (-ρ₁) t * (timeD u t x / (u t x + δ)) + BG.errorTerm b N (-ρ₁) t at J
    dsimp only [W]
    field_simp at J
    linarith only [J]
  constructor
  · exact ((le_add_of_nonneg_right (mul_nonneg (mul_pos P ht').le
      (Z.pair_nonneg _ _))).trans bound).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀' (mul_pos P i)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 P.le)
    (Z.pair_nonneg _ _)).trans ((le_add_of_nonneg_left (A.pair_nonneg _ _)).trans bound)

end DiffusionSymbol
end
end LiYau
