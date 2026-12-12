import LiYau.IntervalRiemann
import LiYau.IntervalOperator

/-! # Restriction of form-valued paths and differentiation of local representatives -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

def Matches (V : Set X) (a : F) (f : X → ℝ) : Prop :=
  ⇑(form.j a) =ᵐ[volume.restrict V] f

variable {V : Set X} {a b : F} {f g : X → ℝ}

lemma Matches.add (ha : Matches V a f) (hb : Matches V b g) :
    Matches V (a+b) (fun x => f x + g x) := by
  unfold Matches
  rw [map_add]
  exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add _ _)) (EventuallyEq.add ha hb)

lemma Matches.sub (ha : Matches V a f) (hb : Matches V b g) :
    Matches V (a-b) (fun x => f x - g x) := by
  unfold Matches
  rw [map_sub]
  exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_sub _ _)) (EventuallyEq.sub ha hb)

lemma Matches.smul (ha : Matches V a f) (c : ℝ) :
    Matches V (c • a) (fun x => c * f x) := by
  unfold Matches at *
  rw [map_smul]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (form.j a)),ha] with x h e
  rw [h,Pi.smul_apply,smul_eq_mul,e]

lemma Matches.sum {A : ℕ → F} {v : ℕ → X → ℝ} (n : ℕ)
    (h : ∀ i ∈ Finset.range n, Matches V (A i) (v i)) :
    Matches V (∑ i ∈ Finset.range n, A i) (fun x => ∑ i ∈ Finset.range n, v i x) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Matches,map_zero]
    exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (Finset.range_mono (Nat.le_succ n) hi))).add
      (h n (Finset.mem_range.mpr (Nat.lt_succ_self _)))

lemma Matches.energy_limit {A : ℕ → F} {v : ℕ → X → ℝ} (ho : IsOpen V)
    (h : ∀ n, Matches V (A n) (v n)) (ht : Tendsto A atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in V, ENNReal.ofReal (gamma (v n) x)) atTop (𝓝 0) := by
  have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((grad.continuous.continuousAt.tendsto.comp ht).norm.pow 2)
  simp only [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun _ => bot_le) ?_
  intro n
  have he := slopeD_lift ho (show ⇑(form.j (A n)) =ᵐ[volume.restrict V] v n from h n)
  have eq : (∫⁻ x in V, ENNReal.ofReal (gamma (v n) x)) =
      ∫⁻ x in V, ENNReal.ofReal ((grad (A n)) x ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [gamma,hx]
  dsimp only [Function.comp_apply]
  rw [eq]
  refine (lintegral_mono' (Measure.restrict_le_self (μ := volume) (s := V)) le_rfl).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (grad (A n))).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _),← norm_sq]

/-- Identify the L² derivative by a subsequence of difference quotients. -/
lemma Matches.derivative {I : Set ℝ} {a : ℝ → F} {v : ℝ → X → ℝ} {t : ℝ}
    (hi : IsOpen I) (hv : IsOpen V) (ht : t ∈ I)
    (hc : ContDiffOn ℝ ∞ a I) (h : ∀ r ∈ I, Matches V (a r) (v r))
    (hd : ∀ x ∈ V, HasDerivAt (fun r => v r x) (g x) t) :
    Matches V (deriv a t) g := by
  obtain ⟨r,hl⟩ := exists_seq_tendsto (𝓝[≠] t)
  have ha := ((hc.differentiableOn (by simp)).differentiableAt (hi.mem_nhds ht)).hasDerivAt
  have hj := form.j.continuous.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp ha).comp hl)
  obtain ⟨p,hp,he⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  have hh : ∀ᵐ x ∂volume.restrict V, ∀ n : ℕ, r n ∈ I →
      form.j (slope a t (r n)) x = slope (fun s => v s x) t (r n) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
    have hm := ((h _ hn).sub (h _ ht)).smul (r n - t)⁻¹
    simp only [slope_def_module,smul_eq_mul]
    exact hm
  unfold Matches
  filter_upwards [ae_restrict_mem hv.measurableSet,hh,ae_restrict_of_ae he] with x hx e l
  have H := hl.comp hp.tendsto_atTop
  exact tendsto_nhds_unique_of_eventuallyEq l ((hasDerivAt_iff_tendsto_slope.mp (hd x hx)).comp H)
    ((H.eventually (mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht))).mono fun n hn => e _ hn)

end LiYau.Interval
