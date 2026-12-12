import LiYau.IntervalLocalEstimate
import LiYau.FormTimeBounds

/-! # Interior time regularity of weak solutions on the interval -/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace LiYau.Interval

variable {I : Set ℝ} {U : Set X} {u v : ℝ → X → ℝ}

lemma smooth_of_derivatives {f : ℝ → ℝ} (hi : IsOpen I)
    (hd : ∀ k : ℕ, ∀ t ∈ I, DifferentiableAt ℝ (iteratedDeriv k f) t) :
    ContDiffOn ℝ ∞ f I := by
  have H (n k : ℕ) : ContDiffOn ℝ n (iteratedDeriv k f) I := by
    induction n generalizing k with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun t ht => (hd k t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hi]
      refine ⟨fun t ht => (hd k t ht).differentiableWithinAt,by simp,?_⟩
      rw [← iteratedDeriv_succ]
      exact ih _
  exact contDiffOn_infty.mpr (fun n => by simpa only [iteratedDeriv_zero] using H n 0)

/-- Applies also to signed weak solutions with a continuous version. -/
theorem time_regular (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
      u q.1 q.2 = v q.1 q.2) :
    (∀ x ∈ U, ContDiffOn ℝ ∞ (fun t => v t x) I) ∧
    (∀ k : ℕ, ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun t => v t q.2) q.1)
      (I ×ˢ U)) ∧
    ∀ (s : ℝ) (z : X) (r M : ℝ), 0 < r → cyl s z r ⊆ I ×ˢ U →
      (∀ q ∈ cyl s z r, |v q.1 q.2| ≤ M) → ∀ k : ℕ, 0 < k →
        |iteratedDeriv k (fun t => v t z) s| ≤
          (8 * theta0 3 (Real.exp 2162) * (k:ℝ)^2 / r^2)^k * M := by
  have : IsLocallyFiniteMeasure energyStructure.μ :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure X))
  have hC : 1 ≤ Real.exp 2162 := Real.one_le_exp (by norm_num)
  obtain ⟨w,hr,hl⟩ := hw.time_derivatives (G := energyStructure) (S := localClass) (v := v)
    hi ho compatible dirichlet accepts_regular
    (regular_phi 1) hC one_pos hv he
  refine ⟨fun x hx => smooth_of_derivatives hi (fun k t ht =>
    ((hl k).2.2 (t,x) ⟨ht,hx⟩).differentiableAt),fun k => (hl k).1,?_⟩
  intro s z r M hR hs hm k hk
  refine localClass.limit_bound (w := w) (s := s) (z := z) (M := M)
    (f := fun k q => iteratedDeriv k (fun t => v t q.2) q.1) (regular_phi r) hC (hi.prod ho) hr
    (fun k => (hl k).2.1) hR le_rfl hs ?_ k hk
  simpa only [iteratedDeriv_zero] using hm

/-- No continuity or evolution law is assumed for the initial representative. -/
theorem smooth_version (hi : IsOpen I) (ho : IsOpen U) (hw : form.Weak I U u)
    (hp : ∀ᵐ y ∂(volume : Measure ℝ).prod (volume : Measure X),
      y ∈ I ×ˢ U → 0 ≤ u y.1 y.2) :
    ∃ v : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
        u q.1 q.2 = v q.1 q.2) ∧
      (∀ x ∈ U, ContDiffOn ℝ ∞ (fun t => v t x) I) ∧
      ∀ k : ℕ, ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun t => v t q.2) q.1)
        (I ×ˢ U) := by
  obtain ⟨v,hv,he⟩ := continuous_version hi ho hw hp
  obtain ⟨hs,hc,_⟩ := time_regular hi ho hw hv he
  exact ⟨v,he,hs,hc⟩

end LiYau.Interval
