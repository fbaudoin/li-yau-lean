import LiYau.VectorDelayedLip

/-! # Passing each positive-time gradient bound to the form domain -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
include B K

omit [CompactSpace X] [I.Boundaryless] in
theorem extend_gradient (q : WeakRegular μ V) {C : ℝ} (ht : 0 < t)
    (b : ∀ g : X → ℝ, CMDiff ∞ g →
      ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * g y ∂μ) x ≤
        C * ∫ y, p t x y * horizontalNorm V g y ∂μ)
    (m : ∃ v, ⇑((form μ V).j v) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, √((D₁).localGamma d₁ (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
        C * ∫ y, p t x y * √((D₁).localGamma d₁ f y) ∂μ := by
  obtain ⟨a,e⟩ := m
  have l : Dense {v : Space μ V | v.val ∈ core μ V} := by
    intro w
    obtain ⟨u,i,k⟩ := seq w
    exact mem_closure_of_tendsto k (Eventually.of_forall i)
  refine K.gradient_dense D₁ d₁ ht l ?_ e
  rintro v ⟨g,i,k,n⟩
  have j : ⇑((form μ V).j v) =ᵐ[μ] g := n none
  apply (K.real_gradient_iff D₁ d₁ ht j).mpr
  have c := q.pair B K ht (i.continuous.memLp_of_hasCompactSupport (p := 2) k)
  filter_upwards [gamma_smooth (adjointsOf B) c] with x w
  rw [w]
  refine (b g i x).trans_eq (congrArg (C * ·) ?_)
  apply integral_congr_ae
  filter_upwards [gamma_smooth (adjointsOf B) i] with y hy
  rw [hy]; rfl


omit B K in
def Delayed (V : ι → Field I X) (A : ι → X → ℝ)
    (B : ∀ i, Adjoint μ (V i) (A i)) (p : ℝ → X → X → ℝ) (r s : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s,
    (∀ g : X → ℝ, CMDiff ∞ g →
      ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * g y ∂μ) x ≤
        C * exp (-(r*t)) * ∫ y, p t x y * horizontalNorm V g y ∂μ) ∧
    ∀ f : X → ℝ, (∃ v, ⇑((form μ V).j v) =ᵐ[μ] f) →
      ∀ᵐ x ∂μ, √((dirichlet μ V (adjointsOf B)).localGamma (dominant (adjointsOf B))
        (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
          C * exp (-(r*t)) * ∫ y, p t x y *
            √((dirichlet μ V (adjointsOf B)).localGamma (dominant (adjointsOf B)) f y) ∂μ

theorem delayed [Nontrivial X] (q : WeakRegular μ V) (w : SubunitDistance V)
    (l : IsLeast (form μ V).positiveSpectrum r)
    (a : ∃ P : ℝ, 0 ≤ P ∧ ∀ f : X → ℝ, CMDiff ∞ f → ∃ z : ℝ,
      (∫ y, |f y - z| ∂μ) ≤ P * ∫ z, horizontalNorm V f z ∂μ)
    (j : 0 < s) : Delayed V A B p r s := by
  obtain ⟨C,c,i⟩ := delayed_gradient B K q w l a j
  exact ⟨C,c,fun t h => ⟨i t h,fun _ e => extend_gradient B K q (j.trans_le h) (i t h) e⟩⟩

end
end LiYau.VectorForm
