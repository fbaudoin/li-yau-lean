import LiYau.SymbolUnitSmooth

/-! # Smooth Laplacian cutoffs from a kernel inequality -/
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
open LiYau.Interval
include m l v L in
theorem ly_bumps : ∃ B, A.Bumps s B := by
  have := s.locallyFinite
  have := s.full
  have H := A.isClosure s
  have I := H.intrinsic s d
  let := (A.dirichlet s).intrinsic_proper H.dominant I
  rcases isEmpty_or_nonempty X with h | hz
  · exact ⟨0,fun _ _ => ⟨fun _ => 0,contMDiff_const,(by simp [HasCompactSupport,tsupport]),
      fun x => isEmptyElim x,fun x => isEmptyElim x⟩⟩
  obtain ⟨z⟩ := hz
  obtain ⟨B,hB,U⟩ := K.spatial_cuts _ _ I m l v ((pointwise_iff K H q.rows).mp L) z
  obtain ⟨a,b,j,k⟩ := transition_bounds
  refine ⟨max (B*a+(√(2*(M+Λ)))^2*b) ((√(2*(M+Λ)))^2*a^2),?_⟩
  intro D h
  obtain ⟨r,R⟩ := h.isBounded.subset_ball z
  let C := 4*(√Λ + 2*√M)
  obtain ⟨t,⟨f,g,F⟩,J⟩ := (U.and (eventually_ge_atTop (r+C))).exists
  let u := evolve μ p f 1
  have W : CMDiff ∞ u := (evolve_smooth (μ:=μ) q F.cont F.compact).slice (by simp)
  have w (x) := (F.range x).1
  have e (x) := (F.range x).2
  refine ⟨transition ∘ u,threshold_smooth.contMDiff.comp W,?_,?_,?_⟩
  · obtain ⟨y,Y⟩ := F.compact.isCompact.isBounded.subset_ball z
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (y+C))
    intro x hx
    by_contra h'
    have P : |u x - 0| ≤ 1/4 := flat_unit s d q K m l v L x F.cont F.compact
      (fun a => by rw [sub_zero,abs_of_nonneg (w a)];exact e a) (by
        intro a ha
        apply image_eq_zero_of_notMem_tsupport
        intro ha'
        have T : dist a x < C := mem_ball.mp ha
        have S : dist a z < y := mem_ball.mp (Y ha')
        exact h' (mem_closedBall.mpr (by linarith [dist_triangle x a z,dist_comm a x])))
    rw [sub_zero] at P
    exact hx (transition_zero ((le_abs_self _).trans P))
  · intro x hx
    have P : |u x - 1| ≤ 1/4 := flat_unit s d q K m l v L x F.cont F.compact
      (fun a => abs_le.mpr ⟨by linarith [w a],by linarith [e a]⟩) (by
        intro a ha
        have T : dist a x < C := mem_ball.mp ha
        have S : dist x z < r := mem_ball.mp (R hx)
        exact F.one a (mem_ball.mpr (by linarith [dist_triangle a x z])))
    exact transition_one (by linarith [(abs_le.mp P).1])
  intro x
  obtain ⟨P,Q⟩ := unit_bounds s d q K m l v L hB F x
  exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _,threshold_bounds s W hB.le ((le_abs_self _).trans P) Q j k⟩

include m l v L in
theorem ly_cutoffs : A.LaplaceCutoffs s := by
  obtain ⟨_,b⟩ := ly_bumps s d q K m l v L
  exact b.cutoffs s
end DiffusionSymbol
end
end LiYau
