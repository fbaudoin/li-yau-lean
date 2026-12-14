import LiYau.FormTraceRegular
import LiYau.FormWeakIffLY

/-! # Testing the kernel inequality on positive weak solutions defined for all positive times -/
open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  [SecondCountableTopology X] {A Λ δ : ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] [μ.IsOpenPosMeasure]
def ForeverLY (h : D.IsDirichlet) (d : h.EnergyDominant) (A Λ δ : ℝ) : Prop :=
  ∀ u, D.Weak (Ioi 0) univ u → Positive μ (Ioi 0 ×ˢ univ) u →
    ∃ w, ∀ T > 0, h.SolutionLY d T A Λ δ u w

namespace Kernel
variable (K : h.Kernel p)
include K

omit [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem row_forever (x : X) :
    D.Weak (Ioi 0) univ (fun t => p t x) ∧ Positive μ (Ioi 0 ×ˢ univ) (fun t => p t x) := by
  classical
  have c : ContinuousOn (fun q : ℝ × X => p q.1 x q.2) (Ioi 0 ×ˢ univ) := by
    simpa using! (K.point_joint 0).comp
      (show ContinuousOn (fun q : ℝ × X => (q.1,x,q.2)) (Ioi 0 ×ˢ univ) from
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn)
      (fun _ i => ⟨i.1,trivial⟩)
  refine ⟨⟨?_,?_⟩,Eventually.of_forall fun z i => K.pos _ i.1 x z.2⟩
  · convert c.measurable_piecewise (g := fun _ => 0) continuousOn_const
      (measurableSet_Ioi.prod MeasurableSet.univ) using 1
    ext z
    simp [indicator,piecewise]
  intro J j o s
  obtain ⟨T,t,l,_⟩ := strip_window (I := Ioi 0) isOpen_Ioi ordConnected_Ioi self_mem_nhdsWithin
    (fun _ i => i) j s
  exact (K.row_weak x t).1.2 J j o l

variable
  (d : h.EnergyDominant)

theorem of_forever_LY (e : h.ForeverLY d A Λ δ) : h.HasLY d p A Λ δ := by
  intro t ht x
  obtain ⟨w,q⟩ := e _ (K.row_forever x).1 (K.row_forever x).2
  have j : t ∈ Ioo 0 (t+1) := ⟨ht,lt_add_one _⟩
  have r := q (t+1) (by linarith)
  have k := r.agree d (K.row_cont x)
  have z := (r.2.2.2.2 t j).2
  rw [k j] at z
  filter_upwards [z] with y hy
  have l : (fun s => w s y) =ᶠ[𝓝 t] (fun s => p s x y) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds j) fun _ i => congrFun (k i) y
  rw [l.deriv_eq] at hy
  exact hy

theorem forever_iff [Nonempty X] [CompleteSpace X] (m : h.Intrinsic d)
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    h.HasLY d p A Λ δ ↔ h.ForeverLY d A Λ δ :=
  ⟨fun l _ => K.positive_weak_forever_LY _ _ m hA hΛ hδ l,K.of_forever_LY d⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
