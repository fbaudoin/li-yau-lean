import LiYau.SymbolScalarContact
import LiYau.SymbolLocalContact

/-! # Propagation of conformal overlap along subunit paths -/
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
variable [I.Boundaryless] {Z : DiffusionSymbol I X} {a : X → ℝ}
  (j : (A.calculus s Z).Commutes)
variable (d : A.SubunitDistance) (c : Continuous a)
include j d c


/-- Above a threshold only the lower comparison and the representative
of each smooth lower test are needed. The bound propagates from any pole. -/
theorem scalar_bound {M : ℝ} (o : X) (b : ∀ x, M < a x →
    ∀ f : X → ℝ, a x * A.pair f f x ≤ Z.pair f f x)
    (t : ∀ x, M < a x → ∀ g : X → ℝ, CMDiff ∞ g →
      ∃ w : TangentSpace I x →L[ℝ] ℝ, A.map x w = A.map x (mvfderiv I g x) ∧
        Z.map x w = a x • A.map x w) (x : X) : a x ≤ max M (a o) := by
  by_contra! h
  obtain ⟨B,p,q⟩ := exists_between h
  obtain ⟨_,⟨γ,σ,H,e,l,_⟩,_⟩ := (d o x).exists_between (lt_add_one _)
  let F := fun u => -max B (a (γ u))
  have C : ContinuousOn F (Icc 0 1) :=
    ((continuous_const.max c).comp_continuousOn H.continuous).neg
  let ε := (a x-B)/2
  have P : 0 < ε := half_pos (sub_pos.mpr q)
  have L : F 0 + ε*0 ≤ F 1 + ε*1 := by
    apply Envelope.compare_right zero_le_one C
    intro u hu
    suffices ∀ᶠ w in 𝓝[>] u, F u ≤ F w by
      filter_upwards [this,self_mem_nhdsWithin] with w hw i
      exact add_lt_add_of_le_of_lt hw (mul_lt_mul_of_pos_left i P)
    by_cases U : M < a (γ u)
    · have R : ∀ᶠ w in 𝓝[>] u, -a (γ u) ≤ -a (γ w) := by
        apply H.local_zero hu c.neg
        filter_upwards [c.continuousAt.eventually (lt_mem_nhds U)] with y hy
        intro r hr g dg i
        refine scalar_touch s j (a:=a) hr dg ?_ ?_ (t y hy g dg)
        · simpa only [neg_mul,mul_neg,Pi.neg_apply] using i
        exact (c.continuousAt.eventually (lt_mem_nhds (show M < a y from hy))).mono
          fun z hz => b z hz
      exact R.mono fun w hw => neg_le_neg (max_le_max le_rfl (neg_le_neg_iff.mp hw))
    have i : a (γ u) < B := (le_of_not_gt U).trans_lt ((le_max_left _ _).trans_lt p)
    have D := (c.comp_continuousOn H.continuous u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGT hu.2) (Icc_subset_Icc hu.1 le_rfl))
    filter_upwards [D.eventually (gt_mem_nhds i)] with w hw
    exact neg_le_neg ((max_le le_rfl (le_of_lt hw)).trans (le_max_left _ _))
  simp only [F,e,l,max_eq_left ((le_max_right _ _).trans p.le),max_eq_right q.le,ε] at L
  linarith

theorem ScalarOverlap.constant (h : A.ScalarOverlap Z a) (x y : X) : a x = a y := by
  have H (u v : X) : a v ≤ a u := by
    simpa using scalar_bound s j d c (M:=a u) u (fun z _ f => (h z).lower f)
      (fun z _ g _ => h z (mvfderiv I g z)) v
  exact le_antisymm (H y x) (H x y)
end DiffusionSymbol
end
end LiYau
