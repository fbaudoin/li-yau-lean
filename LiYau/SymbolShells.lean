import LiYau.SymbolExhaustion

/-! # Locally finite sums of nested cutoff complements -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X]
namespace DiffusionSymbol

/-- Each layer has height a n. The plateau of every later cutoff contains
a neighborhood of every earlier support. -/
structure Shells (u : ℕ → X → ℝ) (a : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < a n
  compact : ∀ n, HasCompactSupport (u n)
  bounds : ∀ n x, 0 ≤ u n x ∧ u n x ≤ a n
  nested : ∀ m n, m < n → ∀ x ∈ tsupport (u m), ∀ᶠ y in 𝓝 x, u n y = a n
  cover : ∀ x, ∃ n, x ∈ tsupport (u n)
  large : ∀ r : ℝ, ∃ n : ℕ, r < ∑ i ∈ Finset.range n, a i

def stairs (u : ℕ → X → ℝ) (a : ℕ → ℝ) (x : X) :=
  1 + ∑' n, (a n - u n x)

variable {u : ℕ → X → ℝ} {a : ℕ → ℝ}
namespace Shells
variable (h : Shells u a)
include h
theorem local_step (x : X) :
    ∃ n : ℕ, ∃ c : ℝ, stairs u a =ᶠ[𝓝 x] fun y => (-1:ℝ)*u n y + c := by
  classical
  let n := Nat.find (h.cover x)
  have i : x ∈ tsupport (u n) := Nat.find_spec (h.cover x)
  have k : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range n, u j y = 0 := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact notMem_tsupport_iff_eventuallyEq.mp (Nat.find_min (h.cover x) (Finset.mem_range.mp hj))
  refine ⟨n,1 + (∑ j ∈ Finset.range n, a j) + a n,?_⟩
  have P := h.positive (n+1)
  filter_upwards [k,h.nested n (n+1) (by omega) x i] with y hy ey
  have b : y ∈ tsupport (u (n+1)) :=
    subset_tsupport _ (show u (n+1) y ≠ 0 from ey.trans_ne P.ne')
  unfold stairs
  rw [tsum_eq_sum (s:=Finset.range (n+1)),Finset.sum_range_succ]
  · have E : ∑ j ∈ Finset.range n, (a j - u j y) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => by rw [hy j hj,sub_zero]
    rw [E]
    ring
  intro j hj
  simp only [Finset.mem_range,not_lt] at hj
  apply sub_eq_zero.mpr
  rcases hj.eq_or_lt with rfl|e
  · exact ey.symm
  exact (h.nested _ _ e y b).self_of_nhds.symm

theorem partial_le (x : X) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, (a j - u j x) ≤ stairs u a x := by
  obtain ⟨m,i⟩ := h.cover x
  let k := max n (m+1)
  unfold stairs
  rw [tsum_eq_sum (s:=Finset.range k)]
  · exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left _ _)) fun j _ _ => sub_nonneg.mpr (h.bounds j x).2)
  intro j hj
  have b : m < j := lt_of_lt_of_le (Nat.lt_succ_self _)
    ((le_max_right _ _).trans (not_lt.mp (mt Finset.mem_range.mpr hj)))
  exact sub_eq_zero.mpr (h.nested m j b x i).self_of_nhds.symm

theorem one_le (x : X) : 1 ≤ stairs u a x := by simpa using h.partial_le x 0

theorem proper (c : Continuous (stairs u a)) (r : ℝ) :
    IsCompact {x | stairs u a x ≤ r} := by
  obtain ⟨n,b⟩ := h.large r
  apply (h.compact n).isCompact.of_isClosed_subset (isClosed_le c continuous_const)
  intro x hx
  change stairs u a x ≤ r at hx
  by_contra v
  have Z (j) (hj : j ∈ Finset.range n) : u j x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro w
    have e := (h.nested j n (Finset.mem_range.mp hj) x w).self_of_nhds
    exact v (subset_tsupport _ (e.trans_ne (h.positive n).ne'))
  have E : ∑ j ∈ Finset.range n, (a j - u j x) = ∑ j ∈ Finset.range n, a j :=
    Finset.sum_congr rfl fun j hj => by rw [Z j hj,sub_zero]
  have H := h.partial_le x n
  rw [E] at H
  linarith
end Shells
end DiffusionSymbol
end
end LiYau
