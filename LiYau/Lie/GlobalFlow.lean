import LiYau.Lie.ScaledArc

/-! # Complete horizontal flows by uniform existence time -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


set_option backward.isDefEq.respectTransparency false
variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Large
open Weighted


def Line (v : GroupLieAlgebra I X) (γ : ℝ → X) : Prop :=
  γ 0 = 1 ∧ ∀ t, Moves v γ t

omit [Fintype ι] in
theorem line_exists (v : GroupLieAlgebra I X) : ∃ γ, Line v γ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
  have j := (contMDiff_mulInvariantVectorField v).of_le (show 1 ≤ minSmoothness ℝ 2 by simp)
  obtain ⟨γ,i,k⟩ := flow_exists v
  obtain ⟨ε,p,q⟩ := Metric.mem_nhds_iff.mp k
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn j p _ 1
  intro x
  refine ⟨fun s => x*γ s,by simp [i],fun s hs => ?_⟩
  have a : Moves v γ s := q (by simpa [mem_ball,Real.dist_eq,abs_lt] using hs)
  have b := (leftD (I:=I) x (γ s)).hasMFDerivAt.comp s a
  apply HasMFDerivAt.hasMFDerivWithinAt
  convert b using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro r
  change r • mulInvariantVectorField v (x*γ s) =
    mfderiv I I (x * ·) (γ s) (r • mulInvariantVectorField v (γ s))
  rw [map_smul,frame_left]

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem regular_at (h : ∀ᶠ t in 𝓝 t, Velocity V γ t a) :
    ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ t := by
  have : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
  let v := ∑ i, a i • V i
  let e := extChartAt I (γ t)
  let D := fun x => mvfderiv I e x (mulInvariantVectorField v x)
  have c := HasMFDerivAt.continuousAt h.self_of_nhds
  have j : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H (γ t)).source :=
    c.preimage_mem_nhds (chart_source_mem_nhds _ _)
  obtain ⟨U,l,o,p⟩ := _root_.mem_nhds_iff.mp (h.and j)
  have k (s) (i : s ∈ U) : ContMDiffAt I 𝓘(ℝ,E) ∞ e (γ s) :=
    contMDiffAt_extChartAt' (l i).2
  have d (s) (i : s ∈ U) : HasDerivAt (e ∘ γ) (D (γ s)) s := by
    have m := ((((k s i).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      (l i).1).hasFDerivAt).hasDerivAt
    convert m using 1 <;> try rfl
    change D (γ s) = mvfderiv I e (γ s) ((1:ℝ) • mulInvariantVectorField v (γ s))
    rw [one_smul]
  have b : ContinuousOn (D ∘ γ) U := by
    intro s i
    exact (((k s i).mvfderiv (contMDiff_mulInvariantVectorField v (γ s)) (by simp)).continuousAt.comp
      (HasMFDerivAt.continuousAt (l i).1)).continuousWithinAt
  have w : ContDiffOn ℝ (0+1) (e ∘ γ) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen o).mpr
      ⟨fun s i => (d s i).differentiableAt.differentiableWithinAt,by simp,
        contDiffOn_zero.mpr (b.congr fun s i => (d s i).deriv)⟩
  refine contMDiffAt_iff.mpr ⟨c,?_⟩
  simpa [mfld_simps,e,contDiffWithinAt_univ] using w.contDiffAt (o.mem_nhds p)


omit [I.Boundaryless] [FiniteDimensional ℝ E] [Fintype ι] in
theorem Line.regular (h : Line v γ) (t : ℝ) : ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ t := by
  apply regular_at (V:=fun _ : Fin 1 => v) (a:=fun _ => 1)
  exact Eventually.of_forall fun s => by simpa [Velocity,Moves] using h.2 s

omit [I.Boundaryless] [FiniteDimensional ℝ E] [LieGroup I ∞ X] in
theorem Line.travel {i : ι} (h : Line (V i) γ) (t : ℝ) : Travel V 1 (γ t) |t| := by
  classical
  let a := fun j => if i = j then (1:ℝ) else 0
  have b : ∑ j, a j ^ 2 ≤ 1 := by simp [a,ite_pow]
  have k (s : ℝ) : Velocity V γ s a := by
    simpa [Velocity,Moves,a,ite_smul] using h.2 s
  have j (s : ℝ) : Velocity V (fun w => γ (-w)) s (-a) := by
    simpa using (Velocity.reverse (r:=0) (t:=s) (k (0-s)))
  rcases le_total 0 t with l|l
  · rw [abs_of_nonneg l,← h.1]
    exact Travel.arc l (fun s _ => (HasMFDerivAt.continuousAt (k s)).continuousWithinAt)
      (fun s _ => ⟨a,b,k s⟩)
  have m := Travel.arc (V:=V) (γ:=fun w => γ (-w)) (neg_nonneg.mpr l)
    (fun s _ => (HasMFDerivAt.continuousAt (j s)).continuousWithinAt)
    (fun s _ => ⟨-a,by simpa using b,j s⟩)
  simpa [abs_of_nonpos l,h.1] using m

end Large
end Horizontal
end
end LiYau
