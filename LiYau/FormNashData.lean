import LiYau.FormDaviesKernel
import LiYau.FormKernelMass

/-! # Heat mass and energy estimates for local Nash iteration -/
open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
namespace Kernel
variable (K : h.Kernel p)

omit [LocallyCompactSpace X] [μ.Regular] in
include K in
theorem indicator_mass [μ.IsOpenPosMeasure] {E : Set X} (i : MeasurableSet E)
    (k : μ E < ⊤) (ht : 0 < t) :
    Integrable (h.heat t (indicatorConstLp 2 i k.ne (1:ℝ))) μ ∧
    (∫ y, |h.heat t (indicatorConstLp 2 i k.ne (1:ℝ)) y| ∂μ) ≤ (μ E).toReal := by
  let : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.mpr k.ne
  let f := fun q : X × X => p t q.1 q.2
  have c : Continuous f := K.spatial _ ht
  have j : Integrable f ((μ.restrict E).prod μ) := by
    refine (integrable_prod_iff c.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (K.integrable ht),?_⟩
    refine (integrable_const (1:ℝ)).mono'
      (c.aestronglyMeasurable.norm.integral_prod_right') ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simpa only [f,Real.norm_of_nonneg (K.pos _ ht _ _).le] using K.mass_le_one ht x
  have e := K.heat_indicator h i k ht
  refine ⟨j.integral_prod_right.congr e.symm,?_⟩
  have l : (fun y => |h.heat t (indicatorConstLp 2 i k.ne (1:ℝ)) y|) =ᵐ[μ]
      fun y => ∫ x in E, p t x y ∂μ := by
    filter_upwards [e] with y hy
    rw [hy,abs_of_nonneg (integral_nonneg fun x => (K.pos _ ht x y).le)]
  rw [integral_congr_ae l,← integral_integral_swap j]
  exact (integral_mono j.integral_prod_left (integrable_const 1)
    (K.mass_le_one ht)).trans_eq (by simp [Measure.real])

end Kernel

omit [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] [SigmaFinite μ] in
theorem heat_energy_step (v : Lp ℝ 2 μ) (hr : 0 < r) :
    r^2 * D.energy (h.heatLift v (r^2)) (h.heatLift v (r^2)) ≤
      2 * ‖h.heat ((r/2)^2) v‖^2 := by
  let s := (r/2)^2
  have p : 0 < s := by unfold s; positivity
  have l : 0 < r^2-s := by unfold s; nlinarith
  obtain ⟨g,⟨a,e,z⟩,b⟩ := h.heat_operator_estimate l (h.heat s v)
  have f := h.heat_add l.le p.le v
  rw [sub_add_cancel] at f
  have w := (h.j_heatLift v (pow_pos hr 2)).trans (f.trans e.symm)
  rw [h.injective w,z]
  have u := (norm_inner_le_norm (𝕜:=ℝ) g (D.j a)).trans
    (mul_le_mul_of_nonneg_left (show ‖D.j a‖ ≤ ‖h.heat s v‖ by rw [e];exact h.heat_contract _ _) (norm_nonneg _))
  have J : r^2*‖g‖ ≤ 2*‖h.heat s v‖ := by
    have I : r^2 ≤ 2*(r^2-s) := by unfold s; nlinarith
    linarith [mul_le_mul_of_nonneg_right I (norm_nonneg g)]
  change _ ≤ 2*‖h.heat s v‖^2
  rw [Real.norm_eq_abs] at u
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans u) (sq_nonneg _)).trans
    (by linarith [mul_le_mul_of_nonneg_right J (norm_nonneg (h.heat s v))])

end
end LiYau.FormData.IsDirichlet
