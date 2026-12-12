import LiYau.IntervalTKernel
import LiYau.IntervalLiYau
import LiYau.TheoremC

/-! # Theorem B on the Neumann interval for all form data -/

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

/-- The coefficient is independent of time. Absolute continuity supplies
the bounded continuous version needed in the kernel proof. -/
theorem theoremB {f : X → ℝ} (hf : localForm univ f) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume, ENNReal.ofReal (Real.sqrt (gamma (heat t f) x)) ≤
      ENNReal.ofReal (TKernel.CB (1/2) 1 (thetaA (1/2))) *
        ∫⁻ y, ENNReal.ofReal (kernel t x y) * ENNReal.ofReal (Real.sqrt (gamma f y)) := by
  obtain ⟨a,ha⟩ := localForm_lift hf
  obtain ⟨p,hp,he,_⟩ := representative a
  let g : X → ℝ := fun x => p x
  have hc : Continuous g := acContinuous hp
  have hg : localForm univ g := localForm_iff.mpr ⟨a,he⟩
  have e : f =ᵐ[volume] g := ha.symm.trans he
  have eq : heat t f = heat t g := by
    ext x
    exact integral_congr_ae (e.mono fun y hy => congrArg (kernel t x y * ·) hy)
  have eg : gamma f = gamma g := by
    ext x
    rw [gamma,gamma,slopeD_eq isOpen_univ (mem_univ x) (ae_restrict_of_ae e)]
  rw [eq,eg]
  have hA : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hθ,h4,ha⟩ := thetaA_spec hA
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have H := tKernel.theoremB hA (le_refl 0) zero_lt_one hθ h4 ha li_yau ht
    hc.measurable hg (Mf := M) (fun x => hm x (mem_univ _))
  simp only [zero_mul,mul_zero,Real.exp_zero,mul_one] at H
  exact H

end LiYau.Interval
