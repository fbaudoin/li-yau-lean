import LiYau.IntervalAverageGradient
import LiYau.IntervalGeneratorChain
import LiYau.RevCut

/-! # Smooth generator cutoffs for the reflecting interval -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval
noncomputable section

def transition (t : ℝ) := Real.smoothTransition (2*t - 1/2)

lemma transition_zero {t : ℝ} (h : t ≤ 1/4) : transition t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma transition_one {t : ℝ} (h : 3/4 ≤ t) : transition t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma transition_smooth : ContDiff ℝ 2 transition :=
  Real.smoothTransition.contDiff.comp (f := fun t : ℝ => 2*t-1/2) (by fun_prop)

lemma transition_compact : HasCompactSupport (deriv transition) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1:ℝ)/4) (b := 3/4))
  intro t ht
  constructor
  · by_contra! h
    have e : transition =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds h).mono fun _ i => transition_zero (le_of_lt i)
    exact ht (e.deriv_eq.trans (deriv_const _ _))
  by_contra! h
  have e : transition =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds h).mono fun _ i => transition_one (le_of_lt i)
  exact ht (e.deriv_eq.trans (deriv_const _ _))

lemma transition_bounds : ∃ a b : ℝ, (∀ t, |deriv transition t| ≤ a) ∧
    ∀ t, |deriv (deriv transition) t| ≤ b := by
  obtain ⟨a,ha⟩ := transition_compact.exists_bound_of_continuous
    (transition_smooth.continuous_deriv (by norm_num))
  have d : ContDiff ℝ 1 (deriv transition) := transition_smooth.deriv'
  obtain ⟨b,hb⟩ := transition_compact.deriv.exists_bound_of_continuous
    (d.continuous_deriv le_rfl)
  exact ⟨a,b,ha,hb⟩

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
