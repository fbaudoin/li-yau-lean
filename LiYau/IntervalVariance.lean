import LiYau.IntervalTKernel
import LiYau.IntervalLiYau
import LiYau.Variance

/-! # Energy and continuity estimates for Neumann variance interpolation -/

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {a v f : X → ℝ} {t : ℝ}

theorem heat_form (ht : 0 < t) (hm : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M) :
    localForm univ (heat t f) :=
  (tKernel.grad_rep_cpt t ht f hm hb (HasCompactSupport.of_compactSpace _)).1

theorem heat_energy (ht : 0 < t) (hm : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M) :
    ∫⁻ x, ENNReal.ofReal (gamma (heat t f) x) < ⊤ := by
  obtain ⟨u,hu⟩ := localForm_lift (heat_form ht hm hb)
  rw [← ofReal_integral_eq_lintegral_ofReal (gamma_energy hu).1
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

theorem cross_sq (a : X → ℝ) (hv : localForm univ v) :
    ∀ᵐ y ∂volume, cross a (fun x => v x ^ 2) y = 2 * v y * cross a v y := by
  obtain ⟨b,hb⟩ := localForm_lift hv
  filter_upwards [(product_lift hb hb).2] with y e
  simp only [cross,sq,e]
  ring

theorem cross_mul (ha : localForm univ a) (hv : localForm univ v) :
    ∀ᵐ y ∂volume, cross (fun x => a x * v x) v y =
      a y * gamma v y + v y * cross a v y := by
  obtain ⟨b,hb⟩ := localForm_lift hv
  obtain ⟨c,hc⟩ := localForm_lift ha
  filter_upwards [(product_lift hc hb).2] with y e
  rw [cross,cross,gamma,e]
  ring

theorem heat_toLp_ae (hf : MemLp f 2 volume) (ht : 0 < t) :
    ⇑(P t (hf.toLp f)) =ᵐ[volume] heat t f := by
  filter_upwards [P_ae ht (hf.toLp f)] with x e
  exact e.trans (integral_congr_ae (hf.coeFn_toLp.mono fun y hy =>
    congrArg (kernel t x y * ·) hy))

theorem heat_l2_zero (hf : MemLp f 2 volume) :
    Tendsto (fun r => eLpNorm (fun x => heat r f x - f x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have H := (P_strong (hf.toLp f)).edist tendsto_const_nhds
    (b := hf.toLp f)
  rw [edist_self] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((heat_toLp_ae hf hr).sub hf.coeFn_toLp)

theorem heat_l2_cont (hf : MemLp f 2 volume) (ht : 0 < t) :
    Tendsto (fun r => eLpNorm (fun x => heat r f x - heat t f x) 2 volume)
      (𝓝 t) (𝓝 0) := by
  have H := ((P_continuous (hf.toLp f)).continuousAt (Ici_mem_nhds ht)).tendsto.edist
    (tendsto_const_nhds (x := P t (hf.toLp f)))
  rw [edist_self] at H
  apply H.congr'
  filter_upwards [Ioi_mem_nhds ht] with r hr
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((heat_toLp_ae hf hr).sub (heat_toLp_ae hf ht))

end LiYau.Interval
