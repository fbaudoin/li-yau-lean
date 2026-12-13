import LiYau.TreeBoundedLog
import LiYau.TreeContinuous

/-! # The bounded harmonic Lipschitz estimate at the manuscript radii -/
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}
variable [μ.IsOpenPosMeasure] [ProperSpace X] {h d} (P : Radial h d)
open Real
variable {v : X → ℝ}
variable (m : h.Intrinsic d) {R K : ℝ} (L : LinearGrowth μ R K) (hK : 0 ≤ K)



variable {M : ℝ}

include L m P hK
/-- Lemma tree-CY with any essential bound M, including M = 0. -/
theorem Radial.bounded_harmonic (p : 0 < s) (i : s ≤ R/2) (j : 0 ≤ M)
    (w : D.WeakPoisson (ball z (4*s)) v (fun _ => 0))
    (b : ∀ᵐ x ∂μ.restrict (ball z (4*s)), |v x| ≤ M) :
    ∃ g, ContinuousOn g (ball z (4*s)) ∧ g =ᵐ[μ.restrict (ball z (4*s))] v ∧
      LipschitzOnWith (4 * logCost K * M / s).toNNReal g (ball z (s/2)) := by
  rcases j.eq_or_lt with rfl|j
  · refine ⟨fun _ => 0,continuousOn_const,b.mono fun _ h => (abs_nonpos_iff.mp h).symm,?_⟩
    simp
  obtain ⟨g,c,e⟩ := P.continuous_version isOpen_ball (w.localDomain isOpen_ball)
  have h₁ : ∀ᵐ x ∂μ, x ∈ ball z (4*s) → 0 < v x + 2*M := by
    refine (ae_restrict_iff' measurableSet_ball).mp ?_
    exact b.mono fun x h => by linarith [(abs_le.mp h).1]
  have u := harmonic_shift h w (2*M)
  have d₁ : closure (ball z (7*s/2)) ⊆ ball z (4*s) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  obtain ⟨f,a,q,n,t,l,y⟩ := P.harmonic u h₁ d₁ (by positivity)
  have h₂ : ball z (s/2) ⊆ ball z (7*s/2) := ball_subset_ball (by linarith)
  have h₃ := h₂.trans (subset_closure.trans d₁)
  have h₄ : EqOn (fun x => min (f x) (3*M)) f (ball z (s/2)) := by
    refine Measure.eqOn_of_ae_eq (μ := μ) ?_ (q.min continuous_const).continuousOn q.continuousOn
      (by rw [isOpen_ball.interior_eq]; exact subset_closure)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h₂ y,
      ae_restrict_of_ae_restrict_of_subset h₃ b] with x hx h'
    exact min_eq_left (by linarith [(abs_le.mp h').2])
  have h₅ : EqOn g (fun x => f x - 2*M) (ball z (s/2)) := by
    refine Measure.eqOn_of_ae_eq (μ := μ) ?_ (c.mono h₃) (q.sub continuous_const).continuousOn
      (by rw [isOpen_ball.interior_eq]; exact subset_closure)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h₂ y,
      ae_restrict_of_ae_restrict_of_subset h₃ e] with x hx h'
    simp [hx,h']
  have t₁ := P.shift_lip m L hK q n t l p i j
    (fun x hx => (h₄ hx).symm.trans_le (min_le_right _ _))
  exact ⟨g,c,e,fun x hx y hy => by rw [h₅ hx,h₅ hy];exact t₁ hx hy⟩

end Tree
end
end LiYau
