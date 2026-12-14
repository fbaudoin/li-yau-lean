import LiYau.SymbolUncoupled

/-! # Integrated vertical energy for positive evolutions -/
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

variable (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) (w : A.GradientBounds Z μ p)
include j cd n y k mass w
open Curvature

theorem vertical_positive (c : CMDiff ∞ f) (l : HasCompactSupport f)
    (b : ∀ x, 0 ≤ f x) {o : X} (v : 0 < f o) :
    FiniteSize μ (fun r => Z.pair (evolve μ p f r) (evolve μ p f r)) := by
  have := s.locallyFinite
  have := s.full
  have : Nonempty X := ⟨o⟩
  let u := evolve μ p f
  have S : Smooth I (Ioi 0) u := evolve_smooth q c.continuous l
  have E (t) (ht : 0 < t) := evolve_equation s K q c l ht
  have V (t) (ht : 0 < t) (x) : 0 < u t x := by
    have Q : Continuous (p t x) :=
      (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
    exact integral_pos_of_integrable_nonneg_ne_zero (x:=o) (Q.mul c.continuous)
      ((Q.mul c.continuous).integrable_of_hasCompactSupport l.mul_left)
      (fun z => mul_nonneg (K.pos _ ht x z).le (b z)) (mul_pos (K.pos _ ht x o) v).ne'
  intro a T i r
  let d₁ := dimensionFactor κ ρ
  let α := BG.coeff d₁ (-ρ₁)
  let β := BG.errorTerm d₁ N (-ρ₁)
  have C : ContinuousOn (fun t => |α t| + |β t|) (Icc a T) := by
    intro t ht
    have ht' := i.trans_le ht.1
    unfold α β BG.coeff BG.errorTerm
    fun_prop (disch := positivity)
  obtain ⟨M,m⟩ := isCompact_Icc.exists_bound_of_continuousOn C
  obtain ⟨B,h⟩ := evolve_size s K c l
  obtain ⟨D,H⟩ := finite_time s K c l a T i r
  let z := 2*ρ/3
  have P : 0 < z := by unfold z; positivity
  let R := |M|/(z*a)
  have R₀ : 0 ≤ R := by unfold R; positivity
  refine ⟨R*(B+D),fun t ht => ?_⟩
  have ht' := i.trans_le ht.1
  have L (x) : Z.pair (u t) (u t) x ≤ R*((u t x)^2+(timeD u t x)^2) := by
    have I : t ∈ Ioo (0:ℝ) (t+1) := ⟨ht',by linarith⟩
    have G := cd_smooth s d q K mass j cd n y k w (u:=u)
      (fun r hr => S r hr.1) (fun r hr => E r hr.1) (fun r hr => V r hr.1) I x
    have W : z*t * Z.pair (log ∘ u t) (log ∘ u t) x ≤
        α t * deriv (fun s => log (u s x)) t + β t :=
      (le_add_of_nonneg_left (A.pair_nonneg _ _)).trans G
    rw [Z.log_energy (S.slice ht') (V t ht'), ((timeD_has (S t ht' x)).log (V t ht' x).ne').deriv] at W
    have T₀ := V t ht' x
    field_simp at W
    have U : |α t| + |β t| ≤ |M| :=
      (le_abs_self _).trans ((m t ht).trans (le_abs_self M))
    unfold R
    rw [div_mul_eq_mul_div,le_div_iff₀',mul_comm (z*a)] <;> try positivity
    have J : α t * (timeD u t x * u t x) ≤ |α t| * ((u t x)^2 + (timeD u t x)^2) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (u t x - timeD u t x),sq_nonneg (u t x + timeD u t x)])) (abs_nonneg _)
    linarith only [J,W,mul_le_mul_of_nonneg_right U
      (show 0 ≤ (u t x)^2+(timeD u t x)^2 by positivity),
      mul_le_mul_of_nonneg_right (le_abs_self (β t)) (sq_nonneg (u t x)),
      mul_nonneg (abs_nonneg (β t)) (sq_nonneg (timeD u t x)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 P.le) (Z.pair_nonneg (u t) x)]
  have U := ((h t ht').2.1.add (H t ht).1).const_mul R
  have J : Integrable (Z.pair (u t) (u t)) μ :=
    U.mono' (Z.pair_reg (S.slice ht') (S.slice ht')).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (Z.pair_nonneg _ _)]; exact L x)
  refine ⟨J,(integral_mono J U L).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (h t ht').2.1 (H t ht).1]
  exact mul_le_mul_of_nonneg_left (add_le_add (h t ht').2.2 (H t ht).2) R₀

end DiffusionSymbol
end
end LiYau
