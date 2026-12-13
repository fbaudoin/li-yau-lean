import LiYau.SymbolPotentialTwo

/-! # The two-gradient estimate for arbitrary finite-valued heat potentials -/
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
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

variable [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} {τ : Measure X} {t M Λ δ T : ℝ}
  (K : h.Kernel p) {d : h.EnergyDominant} (m : h.Intrinsic d)
  (a : 0 < M) (l : 0 ≤ Λ) (z : 0 < δ) (L : h.HasLY d p M Λ δ)
  (i : ∀ s ∈ Ioo 0 T, ∀ x, Integrable (p s x) τ)
open FormData.IsDirichlet.Kernel
include K m a l z L i

theorem jet_bound (j : t ∈ Ioo 0 T) (x : X) : JetBound p τ t x := by
  obtain ⟨c,b,e⟩ := exists_between j.2
  have v := i c ⟨j.1.trans b,e⟩ x
  obtain ⟨B,hB,H⟩ := K.jet_window h d m a l z L 0 (half_pos j.1) (half_lt_self j.1) b x 1
  obtain ⟨C,hC,J⟩ := K.jet_window h d m a l z L 1 (half_pos j.1) (half_lt_self j.1) b x 1
  refine ⟨_,v.const_mul (max B C),?_⟩
  filter_upwards [closedBall_mem_nhds x one_pos] with u hu
  intro y
  have e := K.pos c (j.1.trans b) x y
  have k : t ∈ Icc (t/2) t := ⟨(half_lt_self j.1).le,le_rfl⟩
  constructor
  · simpa only [iteratedDeriv_zero] using
      (H t k u hu y).trans (mul_le_mul_of_nonneg_right (le_max_left B C) e.le)
  simpa only [iteratedDeriv_one] using
    (J t k u hu y).trans (mul_le_mul_of_nonneg_right (le_max_right B C) e.le)

omit [FiniteDimensional ℝ E] in
theorem potential_two [I.Boundaryless] {Z : DiffusionSymbol I X} {weight α β : ℝ}
    (q : SmoothKernel I p) (j : t ∈ Ioo 0 T)
    (w : 0 < weight) (r : A.RowBound Z p t weight α β)
    (x : X) (v : 0 < ∫ y, p t x y ∂τ) :
    A.TwoAt Z (fun s z => ∫ y, p s z y ∂τ) t weight α β x := by
  have H := K.potential_jet_regular h d m a l z L i 1 j x
  have P := K.potential_jet_regular h d m a l z L i 0 j x
  refine r.potential q j.1 w (K.symm _ j.1) (jet_bound K m a l z L i j x) v (i t j x) ?_ ?_
  · simpa only [iteratedDeriv_one] using H.1
  simpa only [potentialJet,iteratedDeriv_zero,zero_add,iteratedDeriv_one] using P.2.2
end DiffusionSymbol
end
end LiYau
