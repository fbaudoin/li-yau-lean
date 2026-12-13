import LiYau.TransportChange

/-! # A one-dimensional variation bound and integration over a compact rectangle -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm.Transport
noncomputable section
variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {x : E} {s : P} {F : P × E → E}
  {U W : Set E}
local notation "J" => 𝓘(ℝ,E)

theorem segment {f g h : ℝ → ℝ} {a b d : ℝ} (l : a ≤ b) (s : Icc a b ⊆ Icc (-d) d)
    (j : ∀ t ∈ Icc (-d) d, HasDerivAt f (h t) t)
    (c : ContinuousOn h (Icc (-d) d)) (k : ContinuousOn g (Icc (-d) d))
    (p : ∀ t ∈ Icc (-d) d, |h t| ≤ g t) :
    |f b - f a| ≤ ∫ t in Icc (-d) d, g t := by
  have i : uIcc a b ⊆ Icc (-d) d := by rwa [uIcc_of_le l]
  rw [← Real.norm_eq_abs,← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x w => j x (i w)) (c.mono i).intervalIntegrable]
  have z : ∀ᵐ t ∂volume, t ∈ Ioc a b → ‖h t‖ ≤ g t :=
    ae_of_all _ fun t y => p t (s (Ioc_subset_Icc_self y))
  refine (intervalIntegral.norm_integral_le_of_norm_le l z (k.mono i).intervalIntegrable).trans ?_
  rw [intervalIntegral.integral_of_le l]
  exact setIntegral_mono_set (k.integrableOn_compact isCompact_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun t w => (abs_nonneg _).trans (p t w))
    (Eventually.of_forall (Ioc_subset_Icc_self.trans s))

theorem variation {f g h : ℝ → ℝ} {t d : ℝ} (l : t ∈ Icc (-d) d)
    (j : ∀ t ∈ Icc (-d) d, HasDerivAt f (h t) t)
    (c : ContinuousOn h (Icc (-d) d)) (k : ContinuousOn g (Icc (-d) d))
    (p : ∀ t ∈ Icc (-d) d, |h t| ≤ g t) :
    |f t - f 0| ≤ ∫ s in Icc (-d) d, g s := by
  rcases le_total 0 t with a|a
  · exact segment a (Icc_subset_Icc (by linarith [l.2]) l.2) j c k p
  rw [abs_sub_comm]
  exact segment a (Icc_subset_Icc l.1 (by linarith [l.1])) j c k p


variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
local notation "τ" => (volume : Measure ℝ)

theorem integrated {g : ℝ × E → ℝ} {a : E → ℝ} {C : ℝ} {L : Set ℝ}
    (j : IsCompact W) (l : IsCompact L) (c : ContinuousOn g (L ×ˢ W))
    (d : ContinuousOn a W) (m : ∀ y ∈ W, a y ≤ ∫ t in L, g (t,y))
    (b : ∀ t ∈ L, (∫ y in W, g (t,y) ∂ν) ≤ C) :
    (∫ y in W, a y ∂ν) ≤ (τ).real L * C := by
  have i := c.integrableOn_compact (l.prod j) (μ := (τ).prod ν)
  have h := i
  rw [IntegrableOn,← Measure.prod_restrict] at h
  have r : IsFiniteMeasure ((τ).restrict L) := isFiniteMeasure_restrict.mpr l.measure_lt_top.ne
  calc
    _ ≤ ∫ y in W, (∫ t in L, g (t,y)) ∂ν :=
      setIntegral_mono_on (d.integrableOn_compact j) h.integral_prod_right j.measurableSet m
    _ = ∫ t in L, ∫ y in W, g (t,y) ∂ν := by
      exact (integral_integral_swap (f := fun t y => g (t,y)) h).symm
    _ ≤ ∫ _ in L, C := setIntegral_mono_on h.integral_prod_left (integrable_const _)
      l.measurableSet b
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

end
end LiYau.VectorForm.Transport
