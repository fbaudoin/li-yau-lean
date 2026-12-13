import LiYau.VectorSobolevGain
import LiYau.SobolevAbsorb

/-! # A sufficient a priori estimate on nested frequency balls

The radii are measured in space-time Fourier variables. Only order s is
assumed on the neighborhood. Each right-hand side at order s + δ is
finite by frequency truncation, even before the regularity improvement.
-/
open Set Filter Topology MeasureTheory Metric LiYau.Regularity
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {ν : Measure X} [ν.IsAddHaarMeasure] [Fintype ι]
local notation "τ" => (volume : Measure ℝ)
local notation "Λ" => (Measure.prod τ ν)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "J" => 𝓘(ℝ,X)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field J X} {U : Set X} {T : ℝ} {w : ℝ → X → ℝ}

open FourierTransform
open scoped SchwartzMap
local notation "F" => SpaceTime X
local notation "H" => Lp ℂ 2 (volume : Measure F)

/-- The unknown estimate. The constant may depend on the solution,
the order and the cutoff, but must be independent of n. -/
def FrequencyStep (V : Set (ℝ × X)) (w : ℝ → X → ℝ) (δ : ℝ) :=
  ∀ s ≥ 0, LocalOrder (spaceTimeEquiv X) s V w.uncurry →
    ∀ φ : ℝ × X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    ∀ f : H, (fun y => (((φ * w.uncurry) (spaceTimeEquiv X y)) : ℂ)) =ᵐ[volume] f →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖weighted (s+δ) (𝓕 f) n‖ ≤ C + ‖weighted (s+δ) (𝓕 f) (2*n)‖ / 4

omit [MeasurableSpace X] [BorelSpace X] in
theorem FrequencyStep.gain {δ : ℝ} {V : Set (ℝ × X)} (h : FrequencyStep V w δ)
    (p : 0 < δ) (d : δ ≤ 1) : GainsOn V w := by
  refine ⟨δ,p,?_⟩
  intro s q a φ c k j
  obtain ⟨f,b,t⟩ := a φ c k j
  obtain ⟨C,m,r⟩ := h s q a φ c k j f b
  exact ⟨f,b,gain_of_step t d m r⟩

theorem hormander_of_frequency
    (estimate : ∀ Y : ι → Field J X, ∀ U : Set X, IsOpen U → (∀ x ∈ U, BracketRank Y x) →
      ∀ T > 0, ∀ w, ChartEquation ν Y T U w →
      ∀ z ∈ Ioo 0 T ×ˢ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ioo 0 T ×ˢ U ∧
        ∃ δ ∈ Ioc (0 : ℝ) 1, FrequencyStep V w δ) :
    HormanderInput ν ι := by
  apply hormander_of_gain
  intro Y U o b T t w a z i
  obtain ⟨V,l,j,c,δ,d,h⟩ := estimate Y U o b T t w a z i
  exact ⟨V,l,j,c,h.gain d.1 d.2⟩

end
end LiYau.VectorForm
