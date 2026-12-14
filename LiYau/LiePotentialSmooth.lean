import LiYau.LieCharacterization
import LiYau.FormTraceRegular
import LiYau.VectorOpenHormander

/-! # Smoothness of continuous weak heat potentials on invariant groups -/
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

variable [PreconnectedSpace X] (h : Hormander V)
variable {p : ℝ → X → X → ℝ} {ν : Measure X} {a b δ : ℝ}
namespace Hormander
include h

theorem smooth_version [Nontrivial X] (o : IsOpen J)
    (w : (form μ V).Weak J univ u) (c : ContinuousOn u.uncurry (J ×ˢ univ)) :
    Solution μ V J univ u := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let ρ := (Measure.addHaar : Measure E)
  have m := HaarChart.smooth I μ ρ
  let _ := m.nontrivial_model
  have B (i : ι) : CMDiff ∞ (fun _ : X => -haarDiv μ (V i)) ∧
      VectorForm.Adjoint μ (invariant V i) (fun _ => -haarDiv μ (V i)) :=
    ⟨contMDiff_const,invariant_adjoint μ V i⟩
  obtain ⟨v,e,r,k⟩ := m.caloric_on B isOpen_univ (fun x _ => h.bracket_rank x) o w
  have j := k u (Eventually.of_forall fun _ _ => rfl) c
  apply (solution_iff_caloric o isOpen_univ).mpr
  apply (VectorForm.caloric_iff (invariant_adjoint μ V) o isOpen_univ).mpr
  refine ⟨w,fun t i x l => ?_⟩
  filter_upwards [(o.prod isOpen_univ).mem_nhds (show (t,x) ∈ J ×ˢ univ from ⟨i,l⟩)]
    with z g
  exact ((r z g).self_of_nhds.1).congr_of_eventuallyEq
    (Filter.Eventually.mono ((o.prod isOpen_univ).mem_nhds g) fun _ a => j a)


theorem potential_solution (K : (dirichlet μ V).Kernel p) (o : IsOpen J)
    (hp : ∀ t ∈ J, 0 < t)
    (w : (form μ V).Weak J univ (fun t x => ∫ y, p t x y ∂ν))
    (c : ContinuousOn (fun z : ℝ × X => ∫ y, p z.1 z.2 y ∂ν) (J ×ˢ univ)) :
    Solution μ V J univ (fun t x => ∫ y, p t x y ∂ν) := by
  rcases subsingleton_or_nontrivial X with i|i
  · apply (solution_iff_caloric o isOpen_univ).mpr
    apply (VectorForm.caloric_iff (invariant_adjoint μ V) o isOpen_univ).mpr
    refine ⟨w,fun t j x _ => ?_⟩
    have e : (fun z : ℝ × X => ∫ y, p z.1 z.2 y ∂ν) =
        fun z => ν.real univ * p z.1 1 z.2 := by
      funext z
      have l : p z.1 z.2 = fun _ => p z.1 1 z.2 := by
        funext y
        rw [Subsingleton.elim z.2 1,Subsingleton.elim y 1]
      rw [l,integral_const,smul_eq_mul]
    filter_upwards [(h.smooth_kernel K).rows 1 t (hp t j) x] with z g
    change ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × X => ∫ y, p z.1 z.2 y ∂ν) z
    rw [e]
    exact contMDiffAt_const.mul g
  exact h.smooth_version o w c


theorem trace_solution (D : ControlDistance V) (K : (dirichlet μ V).Kernel p)
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ)
    (L : (dirichlet μ V).HasLY ((identify μ V).dominant (dirichlet μ V)) p a b δ)
    (o : IsOpen J) (c : OrdConnected J)
    (r : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ J) (s : ∀ t ∈ J, 0 < t)
    (q : PositiveTrace μ p J u ν) :
    Solution μ V J univ (fun t x => ∫ y, p t x y ∂ν) := by
  let : IsIsometricSMul X X := D.isometric
  let : CompleteSpace X := complete_left X
  let : ν.Regular := q.1
  have m := (identify μ V).intrinsic (dirichlet μ V) D.metric
  have w := K.potential_regular _ _ m ha hb hd L o c r s
    (ν := ν) (fun t j x => (q.2.2.2.1 t j x).1) 0
  have e : potentialJet p ν 0 = fun t x => ∫ y, p t x y ∂ν := by
    ext t x
    simp [potentialJet]
  rw [e] at w
  exact h.potential_solution K o s w.1 q.2.2.2.2

end Hormander
end Horizontal
end
end LiYau
