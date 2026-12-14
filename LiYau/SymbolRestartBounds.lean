import LiYau.SymbolRestart

/-! # From one short interval of uniform estimates to all times -/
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

open Curvature
variable [I.Boundaryless]

variable [IsLocallyFiniteMeasure μ] {p : ℝ → X → X → ℝ}
  (K : (A.dirichlet s).Kernel p) {a t M T : ℝ} {Z : DiffusionSymbol I X}
open FormData FormData.IsDirichlet FormData.IsDirichlet.Kernel

/-- Only one smoothing time less than each prescribed positive time is
needed. The estimates are uniform over a bounded subset of L² ∩ L∞. -/
def ShortBounds (A Z : DiffusionSymbol I X) (μ : Measure X) (p : ℝ → X → X → ℝ) :=
  ∀ a > (0:ℝ), ∀ M : ℝ, 0 ≤ M → ∃ r B D : ℝ, 0 < r ∧ r < a ∧
    ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → GraphSize μ M f →
      let u := evolve μ p f r
      (∀ x, A.pair u u x ≤ B ∧ Z.pair u u x ≤ B) ∧
      Integrable (Z.pair u u) μ ∧ (∫ x, Z.pair u u x ∂μ) ≤ D

include s K
theorem restart_bounds (q : SmoothKernel I p) (h : A.ShortBounds Z μ p)
    (i : 0 < a) (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    ∃ B D : ℝ, ∀ t ≥ a, let u := evolve μ p f t
      (∀ x, A.pair u u x ≤ B ∧ Z.pair u u x ≤ B) ∧
      Integrable (Z.pair u u) μ ∧ (∫ x, Z.pair u u x ∂μ) ≤ D := by
  have := s.full
  obtain ⟨M,F⟩ := evolve_size s K c k
  have pM : 0 ≤ M := (integral_nonneg (fun _ => sq_nonneg _)).trans (F a i).2.2
  obtain ⟨r,B,D,j,L,b⟩ := h a i M pM
  refine ⟨B,D,fun t ht => ?_⟩
  have l := L.trans_le ht
  obtain ⟨v,d,w,E,l₁⟩ := restart_sequence s K j l c k q (F _ (sub_pos.mpr l))
  let u := fun n => evolve μ p (v n) r
  have C := (evolve_smooth (μ:=μ) q c.continuous k).slice (i.trans_le ht)
  have G (n) : CMDiff ∞ (u n) := (evolve_smooth (μ:=μ) q (d n).continuous (w n)).slice j
  have P (n x) : |u n x| ≤ M :=
    K.pair_bound ((d n).continuous.memLp_of_hasCompactSupport (w n)) (E n).1 j x
  have Q (n) := b (v n) (d n) (w n) (E n)
  exact ⟨fun x => ⟨point_energy_limit s C G P l₁ (fun n y => ((Q n).1 y).1) x,
    point_energy_limit s C G P l₁ (fun n y => ((Q n).1 y).2) x⟩,
    total_energy_limit s C G P l₁ (fun n => (Q n).2)⟩

theorem ShortBounds.global (q : SmoothKernel I p) (h : A.ShortBounds Z μ p) :
    A.GradientBounds Z μ p ∧ Z.VerticalEnergy μ p := by
  constructor
  · intro f c l a T i _
    obtain ⟨B,_,b⟩ := restart_bounds s K q h i c l
    exact ⟨B,fun t ht => (b t ht.1).1⟩
  intro f c l a T i _
  obtain ⟨_,D,b⟩ := restart_bounds s K q h i c l
  exact ⟨D,fun t ht => (b t ht.1).2⟩
end DiffusionSymbol
end
end LiYau
