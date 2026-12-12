import LiYau.IntervalHeatContent

/-! # The exponentially weighted Neumann heat energy -/

open MeasureTheory Set Filter Topology Real

namespace LiYau.Interval

variable {f φ : X → ℝ} {t : ℝ}

noncomputable def weightExp (l : ℝ) (φ : X → ℝ) (x : X) := exp (2*l*φ x)

lemma weight_cont (l : ℝ) (h : Continuous φ) : Continuous (weightExp l φ) := by
  unfold weightExp
  fun_prop

lemma weight_slope (l : ℝ) (h : LipschitzWith 1 φ) :
    localForm univ (weightExp l φ) ∧ ∀ᵐ x ∂volume,
      slopeD (weightExp l φ) x = 2*l*weightExp l φ x*slopeD φ x ∧ slopeD φ x ^ 2 ≤ 1 := by
  obtain ⟨hl,he⟩ := local_lipschitz isOpen_univ h.lipschitzOnWith
  obtain ⟨a,b⟩ := slopeD_chain (Φ := fun z => exp (2*l*z))
    (Φ' := fun z => 2*l*exp (2*l*z)) (fun _ => mem_univ _)
    (fun z _ => by simpa [mul_comm] using ((hasDerivAt_id' z).const_mul (2*l)).exp)
    (by fun_prop) h.continuous hl
  refine ⟨a,?_⟩
  rw [Measure.restrict_univ] at he
  filter_upwards [b,he] with x hx h'
  exact ⟨hx,by simpa [gamma] using h'⟩

lemma weighted_parts (l : ℝ) (h : LipschitzWith 1 φ)
    {u b : X → ℝ} {A : F} {B : H} (ha : ⇑(form.j A) =ᵐ[volume] u)
    (hb : ⇑B =ᵐ[volume] b) (hp : Poisson A B) :
    (∫ x, b x * (weightExp l φ x * u x)) ≤ l^2 * ∫ x, weightExp l φ x * u x ^ 2 := by
  obtain ⟨hw,hd⟩ := weight_slope l h
  obtain ⟨W,hW⟩ := localForm_lift hw
  obtain ⟨⟨P,hP⟩,hm⟩ := product_lift hW ha
  have eq := hp P
  obtain ⟨hi,e⟩ := cross_energy ha hP
  rw [e,integral_congr_ae (show (fun x => B x * form.j P x) =ᵐ[volume]
    (fun x => b x * (weightExp l φ x * u x)) from hb.mul hP)] at eq
  rw [eq_neg_of_add_eq_zero_left eq,← integral_neg,← integral_const_mul]
  have hu := (Lp.memLp (form.j A)).ae_eq ha
  have H := (weight_cont l h.continuous).memLp_of_hasCompactSupport
    (μ := (volume : Measure X)) (p := ⊤) (HasCompactSupport.of_compactSpace _)
  apply integral_mono_ae hi.neg ((hu.integrable_sq.mul_of_top_right H).const_mul _)
  filter_upwards [hd,hm] with x d m
  change -cross u (fun y => weightExp l φ y * u y) x ≤ l^2 * (weightExp l φ x * u x ^ 2)
  rw [cross,m,d.1]
  have hw' : 0 ≤ weightExp l φ x := (Real.exp_pos _).le
  have h1 := mul_nonneg hw' (sq_nonneg (slopeD u x + l*u x*slopeD φ x))
  have h2 := mul_le_mul_of_nonneg_left d.2 (mul_nonneg hw' (sq_nonneg (l*u x)))
  nlinarith only [h1,h2]

lemma weighted_deriv (w : X → ℝ) (hw : Continuous w) (hf : Integrable f volume)
    (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x, w x * heat r f x ^ 2)
      (2 * ∫ x, heatJet 1 f t x * (w x * heat t f x)) t := by
  have c : ContinuousOn (fun q : ℝ × X => heat q.1 f q.2) (Ioi 0 ×ˢ univ) := by
    simpa only [heatJet,timeSeries_zero,heat] using heatJet_cont 0 hf
  have d (r : ℝ) (hr : 0 < r) (y : X) :
      HasDerivAt (fun z => heat z f y) (heatJet 1 f r y) r := by
    simpa only [timeSeries_zero,heat,heatJet] using timeSeries_integral_deriv 0 hr y hf
  have H := pair_time (A := fun _ => w) (B := fun r => heat r f)
    (A' := fun _ _ => 0) (B' := heatJet 1 f)
    (hw.comp continuous_snd).continuousOn c continuousOn_const (heatJet_cont 1 hf)
    (fun r _ y => hasDerivAt_const r (w y)) d
    (show t+t-t ∈ Ioo 0 (t+t) from ⟨by linarith,by linarith⟩)
  simpa only [Function.comp_def,sub_sub_cancel,zero_mul,zero_sub,integral_neg,neg_neg,
    integral_const_mul] using H.comp_const_sub (t+t) t

theorem weighted_antitone (l : ℝ) (h : LipschitzWith 1 φ) (hf : Integrable f volume) :
    AntitoneOn (fun r => exp (-(2*l^2)*r) * ∫ x, weightExp l φ x * heat r f x ^ 2)
      (Ioi 0) := by
  let G := fun r => exp (-(2*l^2)*r) * ∫ x, weightExp l φ x * heat r f x ^ 2
  have D (r : ℝ) (hr : 0 < r) :=
    (((hasDerivAt_id' r).const_mul (-(2*l^2))).exp).fun_mul
      (weighted_deriv _ (weight_cont l h.continuous) hf hr)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun r hr => (D r hr).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun r hr => (D r hr).differentiableAt.differentiableWithinAt
  intro r hr
  rw [interior_Ioi] at hr
  obtain ⟨A,B,ha,hb,hp⟩ := heat_poisson hr hf
  change deriv G r ≤ 0
  rw [(D r hr).deriv]
  have H := mul_le_mul_of_nonneg_left (weighted_parts l h ha hb hp) (exp_pos (-(2*l^2)*r)).le
  linarith only [H]

end LiYau.Interval
