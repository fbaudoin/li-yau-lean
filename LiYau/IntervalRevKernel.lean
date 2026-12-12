import LiYau.IntervalDavies
import LiYau.Conservative

/-! # Off-diagonal bounds and conservativity for the Neumann interval -/

open MeasureTheory Set Filter Topology Real

namespace LiYau.Interval

variable {E S : Set X} {t D : ℝ}

/-- The extended-integral version used in the solution interface.
No measurability of the supporting set is required. -/
theorem dg_L2 {f : X → ℝ} (hm : Measurable f) (hS : MeasurableSet S)
    (hs : ∀ᵐ z ∂volume, z ∉ E → f z = 0) (hD : 0 ≤ D)
    (hsep : ∀ x ∈ S, ∀ z ∈ E, D ≤ dist x z) (ht : 0 < t) :
    ∫⁻ x in S, ENNReal.ofReal (heat t (fun z => |f z|) x ^ 2) ≤
      ENNReal.ofReal (exp (-D ^ 2 / (2*t))) * ∫⁻ x, ENNReal.ofReal (f x ^ 2) := by
  by_cases h : (∫⁻ x, ENNReal.ofReal (f x ^ 2)) = ⊤
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
    exact le_top
  have hi : Integrable (fun x => f x ^ 2) volume :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hf : MemLp (fun z => |f z|) 2 volume := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).abs
  have H := davies_l2 (E := E) hf (hs.mono fun _ e hz => by simp [e hz]) hS hD
    (fun z hz x hx => by rw [dist_comm]; exact hsep x hx z hz) ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (exp_pos _).le,← ofReal_integral_eq_lintegral_ofReal
      (heat_memLp ht (hf.integrable (by norm_num))).integrable_sq.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sq_abs] using H

lemma integral_square_bound {g : X → ℝ} (hg : MemLp g 2 volume) (S : Set X) :
    (∫ x in S, g x)^2 ≤ (∫ x in S, g x ^ 2) * (volume S).toReal := by
  let μ := (volume : Measure X).restrict S
  have h : MemLp g 2 μ := hg.restrict _
  have i : MemLp (fun _ => (1:ℝ)) 2 μ := memLp_const _
  let u := h.toLp g
  let v := i.toLp _
  have L : inner ℝ u v = ∫ x in S, g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp,i.coeFn_toLp] with x a b
    change u x = _ at a
    change v x = _ at b
    rw [a,b]
    simp
  have A : ‖u‖^2 = ∫ x in S, g x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x a
    change u x = _ at a
    rw [a,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have B : ‖v‖^2 = (volume S).toReal := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have e : (fun x => inner ℝ (v x) (v x)) =ᵐ[μ] (fun _ => (1:ℝ)) := by
      filter_upwards [i.coeFn_toLp] with x a
      change v x = _ at a
      simp [a]
    rw [integral_congr_ae e]
    simp [μ,Measure.real]
  rw [← L,← A,← B,← mul_pow]
  exact sq_le_sq.mpr ((norm_inner_le_norm (𝕜 := ℝ) u v).trans (le_abs_self _))

/-- The double integral in equation `eq:ana-Davies-Gaffney` for any
nonnegative lower bound on the separation of the two sets. -/
theorem davies_gaffney (hE : MeasurableSet E) (hS : MeasurableSet S)
    (ht : 0 < t) (hD : 0 ≤ D) (hsep : ∀ z ∈ E, ∀ w ∈ S, D ≤ dist z w) :
    (∫ w in S, ∫ z in E, kernel t z w) ≤
      Real.sqrt ((volume E).toReal * (volume S).toReal) * exp (-D ^ 2 / (4*t)) := by
  let f := E.indicator (fun _ => (1:ℝ))
  have hf : MemLp f 2 volume := (memLp_const (1:ℝ)).indicator hE.nullMeasurableSet
  have he : (∫ x, f x ^ 2) = (volume E).toReal := by
    rw [show (fun x => f x ^ 2) = E.indicator (fun _ => (1:ℝ)) from by
      ext x; by_cases h : x ∈ E <;> simp [f,h],integral_indicator hE]
    simp [Measure.real]
  have h := davies_l2 (E := E) hf (ae_of_all _ fun x hx => by simp [f,hx]) hS hD hsep ht
  rw [he] at h
  have eq : (fun w => ∫ z in E, kernel t z w) = heat t f :=
    funext fun w => (heat_indicator hE t w).symm
  rw [eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_natCast_mul,
    show (↑(2:ℕ) : ℝ) * (-D^2/(4*t)) = -D^2/(2*t) by push_cast; ring]
  refine (integral_square_bound (heat_memLp ht (hf.integrable (by norm_num))) S).trans ?_
  exact (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg).trans_eq (by ring)

theorem davies_gaffney_avg (hE : MeasurableSet E) (hS : MeasurableSet S)
    (ht : 0 < t) (hD : 0 ≤ D) (hsep : ∀ z ∈ E, ∀ w ∈ S, D ≤ dist z w)
    (c : ℝ) (hc : ∀ w ∈ S, c ≤ ∫ z in E, kernel t z w) :
    c * (volume S).toReal ≤ Real.sqrt ((volume E).toReal * (volume S).toReal) *
      exp (-D ^ 2 / (4*t)) := by
  refine le_trans ?_ (davies_gaffney hE hS ht hD hsep)
  rw [mul_comm,← smul_eq_mul,← Measure.real_def,← setIntegral_const]
  have hi := heat_continuous ht ((integrable_const (1:ℝ)).indicator hE)
  rw [show (fun w => ∫ z in E, kernel t z w) = heat t (E.indicator (fun _ => 1)) from
    funext fun w => (heat_indicator hE t w).symm]
  apply integral_mono_ae (integrable_const _)
    (hi.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)).integrableOn
  exact (ae_restrict_mem hS).mono fun x hx => (hc x hx).trans_eq (heat_indicator hE t x).symm

noncomputable def shortTimeKernel : ShortTimeKernel X where
  toHeatKernelSpace := heatKernelSpace
  davies_gaffney_avg _ _ hE hS _ _ _ ht _ hD hsep := davies_gaffney_avg hE hS ht hD hsep
  inner_tendsto _ hE _ := inner_tendsto hE

noncomputable def revKernel : RevKernel X := { vKernel, shortTimeKernel with }

noncomputable def cKernel : CKernel X where
  toRevKernel := revKernel
  sturm _ _ ht := ae_of_all _ (kernel_mass ht)

end LiYau.Interval
