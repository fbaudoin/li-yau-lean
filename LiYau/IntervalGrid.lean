import LiYau.IntervalConvolution

/-! # Finite grids of component survival checks -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace LiYau.Interval

variable {U : Set X} {t s : ℝ} {m n : ℕ}

lemma one_step_sub (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) :
    conv (survive U 0 s) (survive U 0 t) ≤ survive U 0 (s+t) := by
  intro x y
  by_cases h : linked U x y
  · rw [survive,ite_eq_left h,← kernel_semigroup hs ht]
    exact integral_mono ((survive_good ho 0 hs).int (survive_good ho 0 ht) x y)
      (((kernel_slice hs x).mul (kernel_column ht y)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun z => mul_le_mul (survive_le U 0 hs x z) (survive_le U 0 ht z y)
        (survive_nonneg U 0 ht z y) (kernel_pos hs x z).le
  rw [survive_zero _ _ h]
  apply le_of_eq
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro z
  change survive U 0 s x z * survive U 0 t z y = 0
  by_cases hz : linked U x z
  · rw [survive_zero _ _ (fun g => h (hz.trans g)),mul_zero]
  rw [survive_zero _ _ hz,zero_mul]

/-- The positive step counts are used below. Zero is a sentinel for
a rounded interval with no steps yet. -/
def grid (U : Set X) (s : ℝ) : ℕ → MatrixKernel
  | 0 => 0
  | 1 => survive U 0 s
  | n+2 => conv (grid U s (n+1)) (survive U 0 s)

lemma grid_succ (U : Set X) (s : ℝ) (hn : 0 < n) :
    grid U s (n+1) = conv (grid U s n) (survive U 0 s) := by
  cases n
  · omega
  rfl

lemma grid_good (ho : IsOpen U) (hs : 0 < s) (hn : 0 < n) :
    KernelBound (grid U s n) ((∑' i, timeBound 0 s i)^n) := by
  induction n,hn using Nat.le_induction with
  | base => rw [pow_one]; exact survive_good ho 0 hs
  | succ n h ih =>
    rw [grid_succ U s h,pow_succ]
    exact ih.comp (survive_good ho 0 hs)

theorem grid_add (ho : IsOpen U) (hs : 0 < s) (hm : 0 < m) (hn : 0 < n) :
    grid U s (m+n) = conv (grid U s m) (grid U s n) := by
  induction n,hn using Nat.le_induction with
  | base => exact grid_succ U s hm
  | succ n h ih =>
    rw [← Nat.add_assoc,grid_succ U s (show 0 < m+n by omega),ih,grid_succ U s h,
      (grid_good ho hs hm).assoc (grid_good ho hs h) (survive_good ho 0 hs)]

theorem grid_le (ho : IsOpen U) (hs : 0 < s) (hn : 0 < n) :
    grid U s n ≤ survive U 0 (n*s) := by
  induction n,hn using Nat.le_induction with
  | base => rw [Nat.cast_one,one_mul]; exact le_rfl
  | succ n h ih =>
    have p : 0 < (n:ℝ)*s := by positivity
    rw [grid_succ U s h,Nat.cast_succ,add_mul,one_mul]
    exact ((grid_good ho hs h).mono (survive_good ho 0 hs) (survive_good ho 0 p)
      (survive_good ho 0 hs) ih le_rfl).trans (one_step_sub ho p hs)

theorem dyadic_grid (ho : IsOpen U) (ht : 0 < t) (n : ℕ) :
    grid U (t/2^n) (2^n) = survive U n t := by
  induction n generalizing t with
  | zero => simp [grid]
  | succ n ih =>
    have e : t/2^(n+1) = (t/2)/2^n := by rw [pow_succ',div_div]
    rw [e,show 2^(n+1) = (2^n:ℕ) + 2^n by rw [pow_succ,mul_two],
      grid_add ho (by positivity) (by positivity) (by positivity),ih (half_pos ht)]
    rfl

end LiYau.Interval
