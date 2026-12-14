import LiYau.SymbolInitialHeat
import LiYau.SymbolRestartBounds
import LiYau.SymbolBandCost
import LiYau.SymbolTestComparison
import LiYau.SymbolShellGrowth

/-! # A short-time criterion using integrated cutoff errors -/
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

/-- Integrated cutoff errors for compact smooth data, on just one short
time interval. The tests can depend on the solution. -/
def WindowTests (A Z : DiffusionSymbol I X) (μ : Measure X) (p : ℝ → X → X → ℝ)
    (ρ T : ℝ) : Prop :=
  ∀ ⦃f : X → ℝ⦄, CMDiff ∞ f → HasCompactSupport f →
    ∀ ⦃c : ℝ⦄, 0 < c → c*(2+1000*T) ≤ 2*ρ → c*T ≤ 1 →
    ∀ ⦃a : ℝ⦄, 0 < a → a < T → ∀ ⦃M : ℝ⦄, 0 ≤ M →
    ∀ ⦃D : Set X⦄, IsCompact D → ∀ ⦃ε : ℝ⦄, 0 < ε →
    A.EnergyTest Z μ (c*T) D univ (fun r => splitCost A Z T c M (evolve μ p f r)) a T 0 ε

variable {T : ℝ} (tr : A.WindowTests Z μ p ρ T) (P : 0 < T)
include cd n y k tr j P

omit d [CompleteSpace X] in
theorem window_short :
    letI := s.locallyFinite
    A.ShortBounds Z μ p := by
  have := s.locallyFinite
  have := s.full
  intro a₀ i₀ B _
  let a := min (a₀/2) (T/2)
  have i : 0 < a := by unfold a; positivity
  have r : a < T := lt_of_le_of_lt (min_le_right _ _) (half_lt_self P)
  have L : a < a₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self i₀)
  let c := min (ρ/(2+1000*T)) (1/(1+T))
  have m : 0 < c := by unfold c; positivity
  have e : c*(2+1000*T) ≤ 2*ρ := by
    apply le_trans _ (show ρ ≤ 2*ρ by linarith)
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have MΛ : c*T ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 1+T)).mp (show c ≤ 1/(1+T) from min_le_right _ _)
    linarith only [H,m]
  let M := 1+2*|ρ₁| *T+4*κ/c
  have N : 0 < M := by unfold M; positivity
  refine ⟨a,max (M*B^2/(a/2)) (M*B^2/(c*(a/2)^2)),
    (verticalFactor T ρ₁ κ c * (B/(a/2)) + 1)/(c*(a/2)),i,L,?_⟩
  intro f h l data
  let u := evolve μ p f
  have b (t : ℝ) (p : 0 < t) (x : X) : |u t x| ≤ B :=
    K.pair_bound (h.continuous.memLp_of_hasCompactSupport l) data.1 p x
  let W := A.doubleBern Z u (a/2) c M B
  have S := evolve_smooth (μ:=μ) q h.continuous l
  have I := half_pos i
  have test := tr h l m e MΛ I ((half_lt_self i).trans r)
  have U (t : ℝ) (p : 0 < t) (x : X) : M*(u t x * u t x) ≤ M*B^2 := by
    rw [← sq]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((b t p x).trans (le_abs_self _))) N.le
  have zero (x : X) : W (a/2) x ≤ 0 := by
    simp only [W,doubleBern,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,sub_self]
    linarith only [U _ I x]
  have G (t : ℝ) (ht : t ∈ Icc a T) (x : X) : A.pair (u t) (u t) x ≤
      max (M*B^2/(a/2)) (M*B^2/(c*(a/2)^2)) ∧ Z.pair (u t) (u t) x ≤
      max (M*B^2/(a/2)) (M*B^2/(c*(a/2)^2)) := by
    have tests {D} (kD : IsCompact D) {ε} (pε : 0 < ε) :=
      test N.le kD pε
    have Y : W t x ≤ 0 := Comparison.tested_comparison s (double_smooth S) I
      ((half_lt_self i).le.trans ht.1) ht.2 zero
      (W₀:=fun r => splitCost A Z T c M (u r))
      (fun _ _ x => splitCost_nonneg N.le P m x)
      (fun r hr {_ _} tg dg wg => cost_sub s tg j cd n k m e S
        (fun _ => evolve_equation s K q h l) I hr.1 (hr.2.le.trans ht.2) rfl B dg wg)
      tests x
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

  have ht := left_mem_Icc.mpr r.le
  refine ⟨G a ht,?_⟩
  have H := S.slice i
  apply compact_energy (Z.pair_reg H H).continuous (Z.pair_nonneg _)
  intro D kD
  have J := test (le_refl 0) kD one_pos
  have E : (fun r => splitCost A Z T c 0 (u r)) = (fun r => splitWeight A Z T c (u r)) := by
    ext r x
    simp [splitCost]
  change A.EnergyTest Z μ (c*T) D univ (fun r => splitCost A Z T c 0 (u r)) (a/2) T 0 1 at J
  rw [E] at J
  exact tested_vertical s j cd n k m e S (fun _ => evolve_equation s K q h l)
    i ht kD zero_le_one J (by
      intro r hr
      simpa using horizontal_smoothing s K q h l I hr.1 data)

omit d [CompleteSpace X] in
theorem window_estimates :
    A.GradientBounds Z μ p ∧ Z.VerticalEnergy μ p := by
  have := s.locallyFinite
  exact ShortBounds.global s K q (window_short s q K j cd n y k tr P)

theorem window_analytic :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  obtain ⟨w,v⟩ := window_estimates s q K j cd n y k tr P
  exact ⟨w,conservative_of_energy s d q K j cd n y k w v⟩

end DiffusionSymbol
end
end LiYau
