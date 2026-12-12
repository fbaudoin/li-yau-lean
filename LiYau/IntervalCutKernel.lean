import LiYau.CutTransition
import LiYau.IntervalAverageGradient
import LiYau.IntervalGeneratorChain
import LiYau.RevCut

/-! # Smooth generator cutoffs for the reflecting interval -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval
noncomputable section

def cutKernel : CutKernel X := by
  let a := transition_bounds.choose
  let b := transition_bounds.choose_spec.choose
  have ha : ∀ t, |deriv transition t| ≤ a := transition_bounds.choose_spec.choose_spec.1
  have hb : ∀ t, |deriv (deriv transition) t| ≤ b := transition_bounds.choose_spec.choose_spec.2
  have d : ContDiff ℝ 1 (deriv transition) := transition_smooth.deriv'
  have chain {f : X → ℝ} {K L : ℝ} (h : generatorBound f K)
      (hg : ∀ᵐ x ∂volume, gamma f x ≤ L) :=
    h.chain hg (fun t => (transition_smooth.differentiable (by norm_num) t).hasDerivAt)
      (fun t => (d.differentiable (by norm_num) t).hasDerivAt) (d.continuous_deriv le_rfl) ha hb
  exact {
    toPIKernel := piKernel
    Θ := transition
    Θ_cont := transition_smooth.continuous
    Θ_zero := fun _ h => transition_zero h
    Θ_one := fun _ h => transition_one h
    Θ_range := fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    aΘ := a
    bΘ := b
    aΘ_nonneg := (abs_nonneg _).trans (ha 0)
    bΘ_nonneg := (abs_nonneg _).trans (hb 0)
    avg_dom := fun _ hc h _ hs _ he => avg_dom (hc.integrable_of_hasCompactSupport h) hs he
    grad_avg := fun _ hc h _ _ _ hs _ he => grad_avg (hc.integrable_of_hasCompactSupport h) hs he
    lap_comp := fun _ _ _ h hg _ => (chain h hg).1
    Γ_comp := fun _ _ _ h hg => (chain h hg).2 }

end
end LiYau.Interval
