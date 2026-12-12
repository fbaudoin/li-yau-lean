import LiYau.IntervalDaviesEnergy
import LiYau.IntervalHeatPoisson

/-! # The sharp Neumann jump estimate on the interval -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval
variable {f : X → ℝ} {a : F} {t : ℝ}

private lemma shift_deriv (hc : Continuous f) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x, (heat r f x - (f x + f x)) ^ 2)
      (2 * ∫ x, heatJet 1 f t x * (heat t f x - (f x + f x))) t := by
  have hf := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have c : ContinuousOn (fun q : ℝ × X => heat q.1 f q.2) (Ioi 0 ×ˢ univ) := by
    simpa only [heatJet,timeSeries_zero,heat] using heatJet_cont 0 hf
  have d (r : ℝ) (hr : 0 < r) (y : X) :
      HasDerivAt (fun z => heat z f y) (heatJet 1 f r y) r := by
    simpa only [timeSeries_zero,heat,heatJet] using timeSeries_integral_deriv 0 hr y hf
  have H := pair_time (A := fun _ _ => 1) (B := fun r x => heat r f x - (f x + f x))
    (A' := fun _ _ => 0) (B' := heatJet 1 f)
    continuousOn_const (c.sub (((hc.add hc).comp continuous_snd).continuousOn))
    continuousOn_const (heatJet_cont 1 hf)
    (fun r _ _ => hasDerivAt_const r 1) (fun r hr y => (d r hr y).sub_const _)
    (show t+t-t ∈ Ioo 0 (t+t) from ⟨by linarith,by linarith⟩)
  simpa only [Function.comp_def,sub_sub_cancel,zero_mul,zero_sub,integral_neg,neg_neg,
    integral_const_mul,one_mul] using H.comp_const_sub (t+t) t

private lemma shift_limit (ha : ⇑(form.j a) =ᵐ[volume] f) :
    Tendsto (fun r => ∫ x, (heat r f x - (f x + f x)) ^ 2)
      (𝓝[>] 0) (𝓝 (∫ x, f x ^ 2)) := by
  let v := form.j a
  have e : (∫ x, f x ^ 2) = ‖v - (v + v)‖^2 := by
    rw [show v - (v + v) = -v by abel,norm_neg,norm_sq]
    exact integral_congr_ae (ha.symm.mono fun _ h => congrArg (· ^ 2) h)
  rw [e]
  apply (((P_strong v).sub_const (v + v)).norm.pow 2).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [norm_sq]
  apply integral_congr_ae
  have eh : heat r v = heat r f := funext fun x => integral_congr_ae
    (ha.mono fun z hz => congrArg (kernel r x z * ·) hz)
  filter_upwards [Lp.coeFn_sub (P r v) (v+v),Lp.coeFn_add v v,P_ae hr v,ha] with x s d p h
  change v x = f x at h
  rw [s,Pi.sub_apply,p,eh,d,Pi.add_apply,h]

theorem shift_energy (ha : ⇑(form.j a) =ᵐ[volume] f) (hc : Continuous f) (ht : 0 < t) :
    (∫ x, (heat t f x - (f x + f x)) ^ 2) ≤ (∫ x, f x ^ 2) + 2*t*form.energy a a := by
  let g := fun r => (∫ x, (heat r f x - (f x + f x)) ^ 2) - r*(2*form.energy a a)
  have d (r : ℝ) (hr : 0 < r) := (shift_deriv hc hr).sub ((hasDerivAt_id' r).mul_const
    (2*form.energy a a))
  have m : AntitoneOn g (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun r hr => (d r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun r hr => (d r hr).differentiableAt.differentiableWithinAt
    intro r hr
    have h : 0 < r := interior_subset hr
    rw [show deriv g r = _ from (d r h).deriv,one_mul]
    obtain ⟨u,b,hu,hb,hp⟩ := heat_poisson h
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have ev : ⇑(form.j (u-(a+a))) =ᵐ[volume] fun x => heat r f x - (f x + f x) := by
      rw [map_sub,map_add]
      exact (Lp.coeFn_sub _ _).trans (hu.sub ((Lp.coeFn_add _ _).trans (ha.add ha)))
    have ie := integral_congr_ae (hb.mul ev)
    simp only [Pi.mul_apply] at ie
    rw [← ie,eq_neg_of_add_eq_zero_left (hp _)]
    have n : 0 ≤ form.energy (u-a) (u-a) := by rw [energy_self]; positivity
    rw [energy_eq] at n
    rw [energy_eq,energy_eq]
    simp only [map_sub,map_add,inner_sub_left,inner_sub_right,inner_add_right] at n ⊢
    rw [real_inner_comm (grad u) (grad a)] at n
    linarith
  have l : Tendsto g (𝓝[>] 0) (𝓝 (∫ x, f x ^ 2)) := by
    simpa [g] using (shift_limit ha).sub
      ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
        (2*form.energy a a))
  have e := ge_of_tendsto l (show ∀ᶠ r in 𝓝[>] (0:ℝ), g t ≤ g r from by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds ht)] with r hr h
    exact m hr ht (le_of_lt h))
  unfold g at e
  linarith


private lemma row_jump (hc : Continuous f) (ht : 0 < t) (x : X) :
    (∫ y, kernel t x y * (f x - f y)^2) ≤
      heat t (fun z => f z ^ 2) x + (heat t f x - (f x + f x)) ^ 2 - 2 * f x ^ 2 := by
  have i := (kernel_slice ht x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have j := row_integrable ht (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) x
  have k := row_integrable ht ((hc.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) x
  have e : (∫ y, kernel t x y * (f x - f y)^2) =
      heat t (fun z => f z ^ 2) x + f x ^ 2 - 2*f x * heat t f x := by
    calc
      _ = ∫ y, kernel t x y * f y ^ 2 + kernel t x y * f x ^ 2 -
            2*f x * (kernel t x y * f y) := integral_congr_ae (ae_of_all _ fun y => by dsimp; ring)
      _ = _ := by
        erw [integral_sub (k.add (i.mul_const (f x ^ 2))) (j.const_mul (2*f x)),integral_add k (i.mul_const (f x ^ 2)),
          integral_mul_const,integral_const_mul,kernel_mass ht,one_mul]
        rfl
  rw [e]
  nlinarith [sq_nonneg (heat t f x - f x)]

theorem global_jump (ha : ⇑(form.j a) =ᵐ[volume] f) (hc : Continuous f) (ht : 0 < t) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (kernel t x y) * ENNReal.ofReal ((f x - f y)^2)) ≤
      ENNReal.ofReal (2*t*form.energy a a) := by
  let G := fun x => heat t (fun z => f z ^ 2) x + (heat t f x - (f x + f x)) ^ 2 - 2 * f x ^ 2
  have i {g : X → ℝ} (h : Continuous g) := h.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have j := i (heat_continuous ht (i (hc.pow 2)))
  have k := i (((heat_continuous ht (i hc)).sub (hc.add hc)).pow 2)
  have n (x y) : 0 ≤ kernel t x y * (f x - f y)^2 :=
    mul_nonneg (kernel_pos ht x y).le (sq_nonneg _)
  have p (x) : 0 ≤ G x := (integral_nonneg (n x)).trans (row_jump hc ht x)
  apply le_trans (b := ∫⁻ x, ENNReal.ofReal (G x))
  · apply lintegral_mono
    intro x
    simp_rw [← ENNReal.ofReal_mul (kernel_pos ht x _).le]
    erw [← ofReal_integral_eq_lintegral_ofReal
      (row_integrable ht (i ((continuous_const.sub hc).pow 2)) x) (ae_of_all _ (n x))]
    exact ENNReal.ofReal_le_ofReal (row_jump hc ht x)
  have ig : Integrable G volume := (j.add k).sub ((i (hc.pow 2)).const_mul 2)
  rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ p)]
  apply ENNReal.ofReal_le_ofReal
  unfold G
  erw [integral_sub (j.add k) ((i (hc.pow 2)).const_mul 2),integral_add j k,
    heat_integral ht (i (hc.pow 2)),integral_const_mul]
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
  linarith [shift_energy ha hc ht]

end LiYau.Interval
