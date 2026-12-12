import LiYau.IntervalFlow
import LiYau.FormApprox

/-! # Evolution of weak Neumann solutions on a compact time window -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

variable {a b s t : ℝ} {f : ℝ → F}

/-- Determine an L² heat step by testing all cosine modes. -/
theorem eq_P_of_modes {u v : H} (ht : 0 ≤ t)
    (h : ∀ n, inner ℝ (form.j (mode n)) v = decay n t * inner ℝ (form.j (mode n)) u) :
    v = P t u := by
  have coeff (n : ℕ) : (innerSL ℝ (form.j (mode n))).comp (P t) =
      decay n t • innerSL ℝ (form.j (mode n)) := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr mode_complete)
    rintro _ ⟨m,rfl⟩
    rw [ContinuousLinearMap.comp_apply,P_mode ht]
    change inner ℝ (form.j (mode n)) (decay m t • form.j (mode m)) = decay n t * inner ℝ (form.j (mode n)) (form.j (mode m))
    rw [real_inner_smul_right]
    by_cases he : m = n
    · rw [he]
    rw [show inner ℝ (form.j (mode n)) (form.j (mode m)) = 0 from mode_orthogonal he]
    simp
  have he : innerSL ℝ v = innerSL ℝ (P t u) := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr mode_complete)
    rintro _ ⟨n,rfl⟩
    change inner ℝ v _ = inner ℝ (P t u) _
    rw [real_inner_comm,real_inner_comm _ (P t u),h]
    exact (DFunLike.congr_fun (coeff n) u).symm
  exact ext_inner_right ℝ fun w => DFunLike.congr_fun he w

open FormData in
theorem smooth_limit (hf : MemLp f 2 volume) :
    ∀ᵐ r ∂volume, Tendsto (fun n => smoothTime f (FormData.kernel n) r) atTop (𝓝 (f r)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) (K := 2) radius_limit
    (Eventually.of_forall fun n => by simp [bump]; linarith)
    (hf.locallyIntegrable (by norm_num))
  simpa only [smoothTime,FormData.kernel,convolution_flip] using h

open FormData in
private lemma smoothed_mode (he : form.Equation (Icc a b) univ f) (hf : MemLp f 2 volume)
    (n m : ℕ) (hs : s ∈ Ioo (a + (bump n).rOut) (b - (bump n).rOut))
    (ht : t ∈ Ioo (a + (bump n).rOut) (b - (bump n).rOut)) :
    form.mass (mode m) (smoothTime f (FormData.kernel n) t) =
      decay m (t-s) * form.mass (mode m) (smoothTime f (FormData.kernel n) s) := by
  let g := smoothTime f (FormData.kernel n)
  have hk : HasCompactSupport (FormData.kernel n) := (bump n).hasCompactSupport_normed (μ := volume)
  have hc : ContDiff ℝ ∞ (FormData.kernel n) := (bump n).contDiff_normed
  have hg : ContDiff ℝ ∞ g := smoothTime_smooth hf hk hc
  let J := Ioo (a + (bump n).rOut) (b - (bump n).rOut)
  have hd : ∀ r ∈ J, HasDerivAt (fun z => decay m (t-z) * form.mass (mode m) (g z)) 0 r := by
    intro r hr
    have hh := he.slice hf hk hc (t := r) (by
      intro z hz
      rw [FormData.kernel,ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,
        Real.dist_eq,sub_zero,abs_le] at hz
      rw [interior_Icc]
      exact ⟨by linarith [hr.1],by linarith [hr.2]⟩)
      (show form.Test univ (mode m) from ⟨univ,isCompact_univ,Subset.rfl,by simp⟩)
    have hm : form.mass (mode m) (deriv g r) = -rate m * form.mass (mode m) (g r) := by
      change form.mass (mode m) (deriv g r) + form.energy (g r) (mode m) = 0 at hh
      rw [dirichlet.symm,mode_eigen,show form.mass (g r) (mode m) = form.mass (mode m) (g r)
        from real_inner_comm (form.j (mode m)) (form.j (g r))] at hh
      linarith
    have hmass : HasDerivAt (fun z => form.mass (mode m) (g z))
        (form.mass (mode m) (deriv g r)) r :=
      (form.mass (mode m)).hasFDerivAt.comp_hasDerivAt r
        ((hg.differentiable (by simp)) r).hasDerivAt
    refine (((decay_deriv m (t-r)).comp_const_sub t r).fun_mul hmass).congr_deriv ?_
    rw [hm]
    ring
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) ht hs
  simpa only [sub_self,show decay m 0 = 1 by simp [decay],one_mul] using h

open FormData in
theorem window_evolution (he : form.Equation (Icc a b) univ f) (hf : MemLp f 2 volume)
    (hs : a < s) (ht : t < b) (hst : s < t)
    (ls : Tendsto (fun n => smoothTime f (FormData.kernel n) s) atTop (𝓝 (f s)))
    (lt : Tendsto (fun n => smoothTime f (FormData.kernel n) t) atTop (𝓝 (f t))) :
    form.j (f t) = P (t-s) (form.j (f s)) := by
  apply eq_P_of_modes (sub_nonneg.mpr hst.le)
  intro m
  apply tendsto_nhds_unique_of_eventuallyEq
    ((form.mass (mode m)).continuous.continuousAt.tendsto.comp lt)
    (((form.mass (mode m)).continuous.continuousAt.tendsto.comp ls).const_mul (decay m (t-s)))
  filter_upwards [radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hs)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ht))] with n ha hb
  exact smoothed_mode he hf n m ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩

end LiYau.Interval
