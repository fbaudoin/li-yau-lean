import LiYau.VectorOrbitLog

/-! # Li–Yau away from the initial face for kernels and solutions -/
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
variable {T : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
local notation "L" => Ioo (0:ℝ) T
include B K

def TailLY (μ : Measure X) (V : ι → Field I X) (A : ι → X → ℝ)
    (p : ℝ → X → X → ℝ) (s M : ℝ) :=
  (∀ t ≥ s, ∀ x y, LogBound V (fun r => p r x) t y 1 M) ∧
  (∀ T > 0, ∀ u, (form μ V).PositiveWeak T u → ∃ w,
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T → w t =ᵐ[μ] u t) ∧
    Caloric V A w (Ioo 0 T ×ˢ univ) ∧ (∀ t ∈ Ioo 0 T, ∀ x, 0 < w t x) ∧
    ∀ t ∈ Ioo 0 T, s ≤ t → ∀ x, LogBound V w t x 1 M) ∧
  ∀ T > 0, ∀ u, Caloric V A u (Ioo 0 T ×ˢ univ) → (∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x) →
    ∀ t ∈ Ioo 0 T, s ≤ t → ∀ x, LogBound V u t x 1 M

theorem tail_ly [Nontrivial X] (q : WeakRegular μ V) (w : SubunitDistance V)
    (l : IsLeast (form μ V).positiveSpectrum r) (j : 0 < s) :
    ∃ M > 0, TailLY μ V A p s M := by
  obtain ⟨M,m,g⟩ := orbit_log B K q w l j
  have weak : ∀ T > 0, ∀ u, (form μ V).PositiveWeak T u → ∃ w,
      (∀ᵐ t ∂volume, t ∈ Ioo 0 T → w t =ᵐ[μ] u t) ∧
      Caloric V A w (Ioo 0 T ×ˢ univ) ∧ (∀ t ∈ Ioo 0 T, ∀ x, 0 < w t x) ∧
      ∀ t ∈ Ioo 0 T, s ≤ t → ∀ x, LogBound V w t x 1 M := by
    intro T h u b
    obtain ⟨v,e⟩ := (D₁).compact_orbit isOpen_Ioo ordConnected_Ioo b.1
    exact ⟨K.version v,K.version_agrees e half_strip,q.orbit_caloric B K h b e,
      fun _ => K.version_pos e isOpen_Ioo half_strip b.2,g T h u b v e⟩
  have smooth : ∀ T > 0, ∀ u, Caloric V A u (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x) →
      ∀ t ∈ Ioo 0 T, s ≤ t → ∀ x, LogBound V u t x 1 M := by
    intro T h u c a t i k x
    obtain ⟨v,e,b,_,d⟩ := weak T h u (c.positive B a)
    have z {r : ℝ} (hr : r ∈ Ioo 0 T) := agree isOpen_Ioo c.continuous b.continuous e hr
    have y : (fun r => log (v r x)) =ᶠ[𝓝 t] fun r => log (u r x) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds i) fun _ m => congrArg log (congrFun (z m) x)
    specialize d t i k x
    unfold LogBound at *
    rwa [z i,y.deriv_eq] at d
  refine ⟨M,m,?_,weak,smooth⟩
  intro t i x
  have ht := j.trans_le i
  exact smooth (t+1) (by linarith) _ ((kernel_caloric B K (q.rows B K) x).mono
    (fun _ hz => ⟨hz.1.1,hz.2⟩)) (fun _ hz => K.pos _ hz.1 x) t ⟨ht,by linarith⟩ i

end
end LiYau.VectorForm
