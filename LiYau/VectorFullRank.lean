import LiYau.VectorCDKernel

/-! # The compact full-rank theorem without external PDE estimates

The heat kernel, weak and classical Li–Yau inequalities and sharp decay
follow from full rank and a smooth positive density on a compact connected
boundaryless manifold. We use curvature only for the short-time estimate.
-/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
set_option backward.isDefEq.respectTransparency false

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

variable [I.Boundaryless] [CompactSpace X] [Nontrivial X] [PreconnectedSpace X]
open FormData.IsDirichlet

omit [PreconnectedSpace X] in
theorem SmoothDensity.full_estimates [Nontrivial E] [μ.Regular] [μ.IsOpenPosMeasure]
    (b : ∀ x, FullRank V x) (e : SubunitDistance V)
    (a : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i)) :
    let B := fun i => (a i).2
    ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
      ∃ r : ℝ, IsLeast (form μ V).positiveSpectrum r ∧
        IsGreatest ((dirichlet μ V (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
        IsGreatest (smoothRates V μ p) r := by
  intro B
  have q := (s.elliptic a b).weak_regular B
  obtain ⟨p,K,w⟩ := q.kernel B e
  obtain ⟨C,R,δ,c,l,i,t⟩ := s.full_kernel B b (fun j => (a j).1) e K w
  have d := e.intrinsic (adjointsOf B)
  have z := zero_lt_one.trans_le i
  obtain ⟨⟨M,j,g⟩,r,k,u⟩ := Kernel.compact_abstract _ _ d K c.le l z one_pos
    (fun t' h _ => t t' h)
  refine ⟨p,δ,M,i,j,q.estimates B K g (fun _ _ _ a => intrinsic_compact_LY _ _ d K z g a),
    r,k,u,?_⟩
  have h := smooth_rates_of_pair B K (fun t ht f c =>
    q.pair B K ht (c.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  rwa [h]

theorem SmoothDensity.compact_full_rank (b : ∀ x, FullRank V x) :
    let A := s.correction V
    letI := s.locallyFinite
    letI := ((s.localFlows V).accessible (fun x => (b x).bracket)).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, IsLeast (form μ W).positiveSpectrum r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r := by
  let _ := s.nontrivial_model
  let _ := s.locallyFinite
  let _ := s.full
  have a := s.correction_spec V
  have f := s.localFlows V
  have h := fun x => (b x).bracket
  have e := f.subunit h
  let _ := (f.accessible h).metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  have y : ∀ x, FullRank W x := b
  have g : SmoothDensity I μ ν := by
    intro x
    obtain ⟨e,ρ,⟨r,t,u,v,l⟩,j⟩ := s x
    exact ⟨e,ρ,⟨r,t,u,v,l⟩,j⟩
  exact ⟨w,fun i => (a i).2,g.full_estimates y w a⟩

end
end LiYau.VectorForm
