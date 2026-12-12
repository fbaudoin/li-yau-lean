import LiYau.IntervalInteriorMass
import LiYau.IntervalNeumannLoss

/-! # The short-time energy of compactly supported form elements -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {f : X → ℝ} {a : F} {t M : ℝ}

lemma part_comparison (ho : IsOpen U) (ht : 0 < t) (u : H)
    (b : ∀ᵐ y ∂volume, |u y| ≤ M) :
    ∀ᵐ x ∂volume, |P t u x - (part_subHeat ho).op t u x| ≤
      (1 - ∫ y, partKernel U t x y) * M := by
  let h := part_subHeat ho
  filter_upwards [h.op_error ht u,P_ae ht |u|,h.op_ae ht |u|] with x l e d
  apply l.trans
  rw [e,d]
  have i := (kernel_slice ht x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have j := part_mass_int ho ht x
  rw [← kernel_mass ht x,← integral_sub i j,← integral_mul_const,heat,act,
    ← integral_sub (row_integrable ht (intH |u|) x) ((part_good ho ht).applied (intH |u|) x)]
  apply integral_mono_ae ((row_integrable ht (intH |u|) x).sub
    ((part_good ho ht).applied (intH |u|) x)) ((i.sub j).mul_const M)
  filter_upwards [b,Lp.coeFn_abs u] with y by' ey
  simp only [Pi.sub_apply,ey,← sub_mul]
  exact mul_le_mul_of_nonneg_left by' (sub_nonneg.mpr (part_le ho ht x y))

lemma part_compact_error (ho : IsOpen U) (c : Continuous f) (s : tsupport f ⊆ U)
    (e : ⇑(form.j a) =ᵐ[volume] f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |(part_subHeat ho).loss t (form.j a) - neumann_subHeat.loss t (form.j a)| ≤ t * ε := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have b (x) : |f x| ≤ M := hM x (mem_univ _)
  have m : 0 ≤ M := (abs_nonneg _).trans (b 0)
  let δ := ε / (M^2+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδε : δ * (M^2+1) = ε := div_mul_cancel₀ _ (by positivity)
  have k := part_interior_mass ho (isClosed_tsupport f).isCompact s hd
  filter_upwards [k,self_mem_nhdsWithin] with t d ht
  have hp : 0 < t := ht
  rw [SubHeat.loss,SubHeat.loss,neumann_op hp,sub_sub_sub_cancel_left,← inner_sub_left,
    H_pair,← Real.norm_eq_abs]
  have l := part_comparison ho hp (form.j a) (e.mono fun y ey => ey.symm ▸ b y)
  have v : (∫ _ : X, t * ε) = t*ε := by simp
  refine le_trans (norm_integral_le_of_norm_le (integrable_const (t*ε)) ?_) v.le
  filter_upwards [l,e,Lp.coeFn_sub (P t (form.j a)) ((part_subHeat ho).op t (form.j a))]
    with x h ex j
  rw [Real.norm_eq_abs,abs_mul,ex,j,Pi.sub_apply]
  by_cases hx : x ∈ tsupport f
  · have g := h.trans (mul_le_mul_of_nonneg_right (d x hx) m)
    apply (mul_le_mul g (b x) (abs_nonneg _) (by positivity)).trans
    calc
      t * δ * M * M ≤ t * δ * M * M + t * δ := le_add_of_nonneg_right (by positivity)
      _ = t * ε := by rw [← hδε]; ring
  rw [image_eq_zero_of_notMem_tsupport hx,abs_zero,mul_zero]
  positivity

theorem part_compact_limit (ho : IsOpen U) (c : Continuous f) (s : tsupport f ⊆ U)
    (e : ⇑(form.j a) =ᵐ[volume] f) :
    Tendsto (fun t => (part_subHeat ho).loss t (form.j a) / t) (𝓝[>] 0)
      (𝓝 (form.energy a a)) := by
  have d : Tendsto (fun t => ((part_subHeat ho).loss t (form.j a) -
      neumann_subHeat.loss t (form.j a))/t) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [part_compact_error ho c s e (half_pos he),self_mem_nhdsWithin] with t l ht
    have hp : 0 < t := ht
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    exact l.trans_lt (by nlinarith)
  simpa only [sub_div,sub_add_cancel,zero_add] using d.add (neumann_loss_limit a)

end LiYau.Interval
