import LiYau.IntervalDifference
import LiYau.IntervalPart

/-! # Energy regularization for symmetric semigroups dominated by Neumann heat -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

/-- Only comparison, measurability and algebraic semigroup properties enter. -/
structure SubHeat (q : ℝ → MatrixKernel) : Prop where
  good : ∀ {t}, 0 < t → KernelBound (q t) (∑' i, timeBound 0 t i)
  symm : ∀ t x y, q t x y = q t y x
  le : ∀ {t}, 0 < t → ∀ x y, q t x y ≤ kernel t x y
  compose : ∀ {s t}, 0 < s → 0 < t → ∀ x y, q (s+t) x y = ∫ z, q s x z * q t z y

theorem killed_subHeat {U : Set X} (ho : IsOpen U) : SubHeat (killed U) :=
  ⟨killed_good ho,killed_symm U,killed_le ho,killed_semigroup ho⟩

theorem part_subHeat {U : Set X} (ho : IsOpen U) : SubHeat (partKernel U) :=
  ⟨part_good ho,part_symm U,part_le ho,part_semigroup ho⟩

namespace SubHeat
variable {q : ℝ → MatrixKernel} (h : SubHeat q) {t s : ℝ}

include h

lemma pairing (hs : 0 < s) (ht : 0 < t) (x y : X) :
    q (s+t) x y = ∫ z, q s x z * q t y z := by
  rw [h.compose hs ht]
  exact integral_congr_ae (ae_of_all _ fun z => congrArg (q s x z * ·) (h.symm t z y))

lemma row_mem (ht : 0 < t) (x : X) : MemLp (q t x) 2 volume :=
  MemLp.of_bound ((h.good ht).row x).aestronglyMeasurable _ (ae_of_all _ ((h.good ht).norm_le x))

lemma midpoint (hs : 0 < s) (ht : 0 < t) (x : X) :
    2 * q (s+t) x x ≤ q (s+s) x x + q (t+t) x x := by
  have i := h.row_mem hs x
  have j := h.row_mem ht x
  rw [h.pairing hs ht,h.pairing hs hs,h.pairing ht ht,← integral_const_mul,
    ← integral_add (f := fun z => q s x z * q s x z) (g := fun z => q t x z * q t x z) (i.integrable_mul i) (j.integrable_mul j)]
  apply integral_mono ((i.integrable_mul j).const_mul _) ((i.integrable_mul i).add (j.integrable_mul j))
  intro z
  change 2 * (q s x z * q t x z) ≤ q s x z * q s x z + q t x z * q t x z
  nlinarith [sq_nonneg (q s x z - q t x z)]

lemma diagonal_loss (ht : 0 < t) (x : X) (n : ℕ) :
    q (t+t) x x - q (t+t+t/2^n) x x ≤ t/2^n * (kernel t x x / t) := by
  have b (m : ℕ) : t / 2^m ≤ t :=
    div_le_self ht.le (one_le_pow₀ (by norm_num))
  have a (m : ℕ) : q (t+t-t/2^m) x x - q (t+t) x x ≤ t/2^m * (kernel t x x / t) := by
    induction m with
    | zero =>
      rw [pow_zero,div_one,add_sub_cancel_right,mul_div_cancel₀ _ ht.ne']
      exact (sub_le_self _ ((h.good (add_pos ht ht)).nonneg x x)).trans (h.le ht x x)
    | succ m ih =>
      have d := h.midpoint (show 0 < (t+t-t/2^m)/2 by linarith [b m]) ht x
      rw [show (t+t-t/2^m)/2+t = t+t-t/2^(m+1) by rw [pow_succ]; ring,
        add_halves] at d
      have e : t/2^(m+1) * (kernel t x x / t) = t/2^m * (kernel t x x / t) / 2 := by
        rw [pow_succ]
        ring
      rw [e]
      linarith
  have d := h.midpoint (show 0 < (t+t-t/2^n)/2 by linarith [b n])
    (show 0 < (t+t+t/2^n)/2 by positivity) x
  rw [show (t+t-t/2^n)/2 + (t+t+t/2^n)/2 = t+t by ring,add_halves,add_halves] at d
  linarith [a n]

lemma row_loss (ht : 0 < t) (hs : 0 < s) (x : X) {u : H} (e : ⇑u =ᵐ[volume] q t x) :
    ‖u‖^2 - inner ℝ (P s u) u ≤ q (t+t) x x - q (t+t+s) x x := by
  have l : ‖u‖^2 = q (t+t) x x := by
    rw [norm_sq,h.pairing ht ht]
    exact integral_congr_ae (e.mono fun y hy => by dsimp; rw [hy,sq])
  rw [l]
  apply sub_le_sub_left
  rw [add_assoc,add_comm t s,h.pairing ht (add_pos hs ht),L2.inner_def]
  have i := h.row_mem ht x
  apply integral_mono_ae (i.integrable_mul (h.row_mem (add_pos hs ht) x))
    ((Lp.memLp u).integrable_mul (Lp.memLp (P s u)))
  filter_upwards [e,P_ae hs u] with y ey ep
  rw [Pi.mul_apply,Pi.mul_apply,ey,ep]
  apply mul_le_mul_of_nonneg_left _ ((h.good ht).nonneg x y)
  rw [h.symm _ x y,h.pairing hs ht]
  apply integral_mono_ae ((h.row_mem hs y).integrable_mul i)
    (row_integrable hs ((Lp.memLp u).integrable (by norm_num)) y)
  filter_upwards [e] with z ez
  simp only [Pi.mul_apply,ez]
  exact mul_le_mul_of_nonneg_right (h.le hs y z) ((h.good ht).nonneg x z)

/-- The energy bound is independent of the subdomain. -/
theorem row_form (ht : 0 < t) (x : X) :
    ∃ a : F, ⇑(form.j a) =ᵐ[volume] q t x ∧ form.energy a a ≤ kernel t x x / t := by
  have hs : Tendsto (fun n : ℕ => t / 2^n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),Eventually.of_forall fun n =>
        show 0 < t / 2^n by positivity⟩
  have i := h.row_mem ht x
  obtain ⟨a,e,b⟩ := form_of_heat_loss (i.toLp _) hs fun n =>
    (h.row_loss ht (by positivity) x i.coeFn_toLp).trans (h.diagonal_loss ht x n)
  exact ⟨a,e ▸ i.coeFn_toLp,b⟩

end SubHeat
end LiYau.Interval
