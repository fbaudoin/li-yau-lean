import LiYau.Lie.EndpointMap

/-! # Regularity and two-sided path budgets of horizontal flow arcs -/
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

theorem regular_arc (h : ∀ᶠ t in 𝓝 0, Velocity V γ t a) :
    ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ 0 := by
  have : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
  let v := ∑ i, a i • V i
  let e := extChartAt I (γ 0)
  let D := fun x => mvfderiv I e x (mulInvariantVectorField v x)
  have c := HasMFDerivAt.continuousAt h.self_of_nhds
  have j : ∀ᶠ t in 𝓝 0, γ t ∈ (chartAt H (γ 0)).source :=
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

omit [LieGroup I ∞ X] in
theorem arc_budget (h : ∀ᶠ t in 𝓝 0, Velocity V γ t a)
    (k : (∑ i, a i ^ 2) ≤ 1) (q : 0 < r) :
    ∀ᶠ t in 𝓝 0, ∃ s < r, Travel V (γ 0) (γ t) s := by
  have j : ∀ᶠ t in 𝓝 0, Velocity V (fun w => γ (-w)) t (-a) := by
    filter_upwards [((continuous_neg.tendsto (0:ℝ)).eventually (by simpa using h :
      ∀ᶠ t in 𝓝 (-(0:ℝ)), Velocity V γ t a))] with t ht
    simpa using (Velocity.reverse (r:=0) (t:=t) (show Velocity V γ (0-t) a by simpa using ht))
  have v := short_arc j (by simpa using k)
  have d := eventually_nhdsWithin_iff.mp v
  have e : ∀ᶠ t : ℝ in 𝓝 0, -t ∈ Ioi (0:ℝ) → Travel V (γ (-0)) (γ (- -t)) (-t) :=
    (continuous_neg.tendsto (0:ℝ)).eventually (by simpa using d)
  filter_upwards [e,eventually_nhdsWithin_iff.mp (short_arc h k),gt_mem_nhds q,
    lt_mem_nhds (neg_neg_of_pos q)] with t m n p l
  rcases lt_trichotomy t 0 with a|a|a
  · exact ⟨-t,by linarith,by simpa using m (neg_pos.mpr a)⟩
  · subst t; exact ⟨0,q,Travel.refl _ _⟩
  exact ⟨t,p,n a⟩

end Horizontal
end
end LiYau
