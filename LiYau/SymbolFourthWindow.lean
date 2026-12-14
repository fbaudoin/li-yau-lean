import LiYau.SymbolFourthSquare

/-! # Comparison from integral bounds for both gradients -/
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
variable (A)
include s
local notation "Y" => VectorForm.horizontal
variable [I.Boundaryless]
open Curvature Curvature.Calculus
variable {u F : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}
  {Z : DiffusionSymbol I X}
local notation "𝒟" => A.calculus s Z
local notation "g₀" => fun r => log ∘ u r
local notation "Q" => quantity 𝒟 (g₀) a b R c
variable (h : Smooth I (Ioi 0) u) (p : ∀ t > 0, ∀ x, 0 < u t x)
  (e : ∀ t > 0, timeD u t = A.operator s (u t))
include h p e
variable (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD R ρ κ N)
  (n : 0 < N) (v : 0 < c) (l : b = 1+κ/c) (k : 3*c = 2*ρ)
include j cd n v l k
variable [CompleteSpace X] {P : ℝ → X → X → ℝ} (m : A.SubunitDistance)

include m

def Fourth (A : DiffusionSymbol I X) (μ : Measure X) (u : ℝ → X → ℝ) :=
  FiniteSize μ (fun r x => (A.pair (u r) (u r) x)^2)

omit s h p e j cd n v l k m [I.Boundaryless] [CompleteSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem Fourth.scaled (F : A.Fourth μ u) (ε : ℝ) :
    FiniteSize μ (fun r x => (A.pair (u r) (u r) x / ε)^2) := by
  intro a t i r
  obtain ⟨C,y⟩ := F a t i r
  refine ⟨C/ε^2,fun z hz => ?_⟩
  simp only [div_pow]
  refine ⟨(y z hz).1.div_const _,?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right (y z hz).2 (sq_nonneg _)

theorem fourth_window (F : A.Fourth μ u) (G : Z.Fourth μ u)
    (H : FiniteSize μ (fun r x => (timeD u r x)^2))
    {ε : ℝ} (pos : 0 < ε) (low : ∀ t > 0, ∀ x, ε ≤ u t x)
    (i : 0 < a) (r : a < t) (x : X) :
    (Q) t x ≤ loss b N R (t-a) := by
  have := s.locallyFinite
  have f := weighted_smooth A s a b R N c Z h p e
  obtain ⟨D,mD,B'⟩ := window_coefficients a t b R c
  obtain ⟨C,y⟩ := (((F.scaled A ε).add (G.scaled Z ε)).add H) a t i r
  let W := fun r y => u r y * ((Q) r y - loss b N R (r-a))
  have J : Icc a t ⊆ Ioi 0 := fun _ h => i.trans_le h.1
  have bound : W t x ≤ 0 := by
    apply square_comparison s m isOpen_Ioi f J r.le
      (by intro y; simp [quantity,timeWeight,loss])
      (fun _ hr y => subcaloric A s h p e j cd n v l k i hr.1 y) (B:=3*D*C)
    intro r hr
    have g : Continuous (fun x => max (W r x) 0) :=
      (f.slice (J hr)).continuous.max continuous_const
    have b (x) := fourth_square (Z:=Z) A s h p n i hr.1 mD (B' r hr).1 (B' r hr).2.1
      (B' r hr).2.2 x pos (low r (J hr) x)
    have E := (y r hr).1.const_mul (3*D)
    have a : Integrable (fun x => (max (W r x) 0)^2) μ := E.mono'
      (g.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact b x)
    refine ⟨a,(integral_mono a E b).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (y r hr).2 (by positivity)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right bound (p _ (i.trans r) x))

end DiffusionSymbol
end
end LiYau
