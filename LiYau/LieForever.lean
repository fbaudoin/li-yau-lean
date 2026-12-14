import LiYau.LiePositiveStrips
import LiYau.FormInfiniteTest

/-! # Testing Li–Yau solely on solutions defined at every positive time -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

def SmoothForever (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (a b δ : ℝ) :=
  ∀ u, Solution μ V (Ioi 0) univ u → (∀ t > 0, ∀ x, 0 < u t x) →
    ∀ t > 0, ∀ x, horizontalPair V (log ∘ u t) (log ∘ u t) x -
      δ * timeD (fun z => log ∘ u z) t x ≤ b + a/t

def WeakForever (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (a b δ : ℝ) :=
  (dirichlet μ V).ForeverLY ((identify μ V).dominant (dirichlet μ V)) a b δ

variable {a b δ : ℝ}
theorem forever_of_smooth (l : SmoothEstimate μ V a b δ) : SmoothForever μ V a b δ :=
  fun _ q p => q.on_strip l isOpen_Ioi ordConnected_Ioi self_mem_nhdsWithin (fun _ i => i) p

variable [PreconnectedSpace X] (h : Hormander V)
include h
namespace Hormander

theorem kernel_forever {p : ℝ → X → X → ℝ} (K : (dirichlet μ V).Kernel p) (x : X) :
    Solution μ V (Ioi 0) univ (fun t => p t x) := by
  have s (t : ℝ) := h.kernel_solution K x (t+1)
  exact ⟨fun t i => (s t).1 t ⟨i,lt_add_one _⟩,fun t i => (s t).2 t ⟨i,lt_add_one _⟩⟩

theorem kernel_of_forever {p : ℝ → X → X → ℝ} (K : (dirichlet μ V).Kernel p)
    (l : SmoothForever μ V a b δ) :
    (dirichlet μ V).HasLY ((identify μ V).dominant (dirichlet μ V)) p a b δ := by
  intro t j x
  have q := (h.smooth_kernel K).rows
  have c : CMDiff ∞ (fun z => Real.log (p t x z)) := fun z =>
    (Real.contDiffAt_log.mpr (K.pos _ j x z).ne').contMDiffAt.comp z (q x _ j z).space
  have m := l _ (h.kernel_forever K x) (fun s i => K.pos s i x) t j
  filter_upwards [(identify μ V).gamma_smooth ((identify μ V).dominant (dirichlet μ V)) c] with y hy
  have r := m y
  change horizontalPair V (fun z => log (p t x z)) (fun z => log (p t x z)) y -
    δ * deriv (fun s => log (p s x y)) t ≤ b + a/t at r
  rw [((q x t j y).time.log (K.pos t j x y).ne').deriv] at r
  rw [hy,add_assoc]
  exact sub_le_iff_le_add'.mp r


theorem forever_iff (μ : Measure X) [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      (KernelEstimate μ V a b δ ↔ SmoothForever μ V a b δ) ∧
      (KernelEstimate μ V a b δ ↔ WeakForever μ V a b δ) := by
  have q := h.smooth_iff μ
  have e := h.estimates μ
  have c := h.generates.control
  have j := h
  intro _ a b δ l m n
  obtain ⟨_,_,_,_,_,_,⟨p,K,_⟩,_⟩ := e
  have g : Hormander V := j
  have D : ControlDistance V := c
  let : IsIsometricSMul X X := D.isometric
  let : CompleteSpace X := complete_left X
  have i := (identify μ V).intrinsic (dirichlet μ V) D.metric
  refine ⟨⟨fun z => forever_of_smooth ((q a b δ l m n).mp z),
    fun z => ⟨p,K,g.kernel_of_forever K z⟩⟩,⟨?_,fun z => ⟨p,K,K.of_forever_LY _ z⟩⟩⟩
  rintro ⟨f,H,F⟩
  exact (H.forever_iff _ i l m n).mp F


theorem polynomial_forever (μ : Measure X) [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 0 < δ ∧ SmoothForever μ V a 0 δ) ∧
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 0 < δ ∧ WeakForever μ V a 0 δ) := by
  have q := h.characterization μ
  have g := h.forever_iff μ
  intro
  rw [q.2.1]
  constructor
  · exact exists_congr fun a => exists_congr fun δ =>
      and_congr_right fun i => and_congr_right fun j => (g a 0 δ i le_rfl j).1
  exact exists_congr fun a => exists_congr fun δ =>
    and_congr_right fun i => and_congr_right fun j => (g a 0 δ i le_rfl j).2

theorem entropy_forever (μ : Measure X) [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      SmoothForever μ V a b δ ∨ WeakForever μ V a b δ →
        0 ≤ entropyRate μ 1 ∧ (entropyRate μ 1)^2 ≤ b := by
  have g := h.forever_iff μ
  have e := h.entropy μ
  intro _ a b δ i j k l
  obtain ⟨p,q⟩ := g a b δ i j k
  exact e a b δ i j k (.inl (l.elim p.mpr q.mpr))

end Hormander
end Horizontal
end
end LiYau
