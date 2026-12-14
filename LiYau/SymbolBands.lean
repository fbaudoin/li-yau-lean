import LiYau.SymbolBandTests

/-! # Annuli on which an overlap bound is available -/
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

variable {Z : DiffusionSymbol I X}

/-- A band of prescribed width far from the pole. -/
def outerBand (o : X) (R W : ℝ) :=
  ball o (2*R+1+W) \ closedBall o (2*R+1)

/-- The width may decrease inversely with the comparison constant. No
overlap comparison is required in the intervening regions. -/
def BandAt (A Z : DiffusionSymbol I X) (o : X) (T : ℝ) : Prop :=
  ∀ W ε R₀ : ℝ, 0 < W → 0 < ε → 0 < R₀ →
    ∃ R C : ℝ, R₀ ≤ R ∧ 1 ≤ C ∧ C ^ 11 * exp (-R^2/(4*T)) ≤ ε ∧
      A.OverlapOn Z C (outerBand o R (W/C))

variable [CompleteSpace X] [μ.Regular] [IsLocallyFiniteMeasure μ]
include s
set_option maxHeartbeats 600000 in
theorem two_collars (d : A.SubunitDistance) {o : X} {T : ℝ} (h : A.BandAt Z o T)
    {ε R₀ : ℝ} (p : 0 < ε) (r : 0 < R₀)
    {D : Set X} (k : IsCompact D) :
    ∃ (R C : ℝ) (F U K S : Set X), R₀ ≤ R ∧ 1 ≤ C ∧
      C ^ 11 * exp (-R^2/(4*T)) ≤ ε ∧ D ⊆ F ∧ U ⊆ K ∧ K ⊆ S ∧
      S ⊆ (ball o (2*R+1))ᶜ ∧ IsCompact K ∧ MeasurableSet S ∧
      A.OverlapOn Z C S ∧ A.CollarTests μ F U C ∧ A.CollarTests μ K (S \ K) C := by
  have := s.full
  have e := A.isClosure s
  let := (A.dirichlet s).intrinsic_proper e.dominant (e.intrinsic s d)
  obtain ⟨L₀,l₀,B⟩ := wide_collars s d
  obtain ⟨y,Y⟩ := k.isBounded.subset_ball o
  obtain ⟨R,C,H,c,m,q⟩ := h (4*L₀) ε (max R₀ y) (by positivity) p (lt_max_of_lt_left r)
  have c₀ := zero_lt_one.trans_le c
  let L := L₀/C
  have l : 0 < L := by unfold L; positivity
  rw [mul_div_assoc] at q
  have a := (le_max_left _ _).trans H
  have b := (le_max_right _ _).trans H
  have P := r.trans_le a
  let F := closedBall o (2*R+1+L)
  let V := ball o (2*R+1+3*L)
  let K := closedBall o (2*R+1+3*L) \ ball o (2*R+1+L)
  let S := outerBand o R (4*L)
  have M : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have N : IsOpen S := isOpen_ball.sdiff isClosed_closedBall
  have J : K ⊆ S := by
    rintro x ⟨hx,hy⟩
    rw [mem_closedBall] at hx
    rw [mem_ball,not_lt] at hy
    exact ⟨mem_ball.mpr (by linarith),fun j => by linarith [mem_closedBall.mp j]⟩
  refine ⟨R,C,F,V \ F,K,S,a,c,m,Y.trans ((ball_subset_ball (by linarith)).trans
    ball_subset_closedBall),?_,J,?_,M,N.measurableSet,q,?_,?_⟩
  · exact fun x hx => ⟨ball_subset_closedBall hx.1,fun i => hx.2 (ball_subset_closedBall i)⟩
  · exact fun x hx i => hx.2 (ball_subset_closedBall i)
  · apply B c₀ (isCompact_closedBall _ _) isOpen_ball
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    intro x hx z hz
    rw [mem_ball,not_lt] at hx
    rw [mem_closedBall] at hz
    linarith [dist_triangle x z o]
  apply B c₀ M N
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      ((closure_mono sdiff_subset).trans closure_ball_subset_closedBall))
  rintro x hx z ⟨hz,hw⟩
  rw [mem_closedBall] at hz
  rw [mem_ball,not_lt] at hw
  by_contra! i
  exact hx ⟨mem_ball.mpr (by linarith [dist_triangle x z o]),fun j => by
    linarith [mem_closedBall.mp j,dist_triangle z x o,dist_comm x z]⟩
end DiffusionSymbol
end
end LiYau
