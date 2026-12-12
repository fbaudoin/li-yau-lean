import LiYau.IntervalGrid

/-! # Comparison of dyadic survival with arbitrary subdivisions

A fixed finite subdivision is approximated by rounding its cuts to the
mesh of a uniform grid. Short or empty pieces can occur at early indices.
Only eventual domination is needed, and the continuous majorants are
bounded uniformly by clamping their times away from zero.
-/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {s t : ℝ} {A B : MatrixKernel}

/-- Uniform grids of vanishing mesh and total time tending to `s`
are eventually dominated by kernels converging to `A`. -/
def GridMajorant (U : Set X) (s : ℝ) (A : MatrixKernel) : Prop :=
  ∀ (u : ℕ → ℝ) (m : ℕ → ℕ), (∀ n, 0 < u n) → Tendsto u atTop (𝓝 0) →
    Tendsto (fun n => (m n : ℝ)*u n) atTop (𝓝 s) →
    ∃ (F : ℕ → MatrixKernel) (C : ℝ), (∀ n, KernelBound (F n) C) ∧
      (∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (A x y))) ∧
      ∀ᶠ n in atTop, grid U (u n) (m n) ≤ F n

lemma steps_pos {u : ℕ → ℝ} {m : ℕ → ℕ} (hs : 0 < s)
    (h : Tendsto (fun n => (m n : ℝ)*u n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 0 < m n := by
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn
  by_contra! e
  have z : m n = 0 := by omega
  change 0 < (m n : ℝ)*u n at hn
  simp [z] at hn

lemma one_step_majorant (ho : IsOpen U) (hs : 0 < s) :
    GridMajorant U s (survive U 0 s) := by
  intro u m hu _ hm
  let r := fun n => max (s/2) ((m n:ℝ)*u n)
  have lr : Tendsto r atTop (𝓝 s) := by
    simpa only [max_eq_right (half_lt_self hs).le] using
      (tendsto_const_nhds (x := s/2)).max hm
  have l (n) : s/2 ≤ r n := le_max_left _ _
  have p (n) := (half_pos hs).trans_le (l n)
  refine ⟨fun n => survive U 0 (r n),∑' i, timeBound 0 (s/2) i,?_,?_,?_⟩
  · intro n
    refine ⟨survive_meas ho 0 (p n),survive_nonneg U 0 (p n),fun x y => ?_⟩
    apply (survive_le U 0 (p n) x y).trans
    apply (le_abs_self _).trans
    simpa only [timeSeries_zero,Real.norm_eq_abs] using timeSeries_bound 0 (half_pos hs) (l n) x y
  · intro x y
    by_cases h : linked U x y
    · simp only [survive,ite_eq_left h]
      have c : ContinuousOn (fun a => kernel a x y) (Ioi 0) :=
        kernel_continuous.comp (f := fun a => (a,x,y)) (by fun_prop) fun _ i => ⟨i,trivial⟩
      exact (c.continuousAt (Ioi_mem_nhds hs)).tendsto.comp lr
    simp only [survive_zero _ _ h]
    exact tendsto_const_nhds
  filter_upwards [steps_pos hs hm,hm.eventually (lt_mem_nhds (half_lt_self hs))] with n i j
  change s/2 < (m n : ℝ)*u n at j
  unfold r
  rw [max_eq_right j.le]
  exact grid_le ho (hu n) i

lemma round_split (hs : 0 < s) (ht : 0 < t)
    {u : ℕ → ℝ} {m : ℕ → ℕ} (hu : ∀ n, 0 < u n) (hz : Tendsto u atTop (𝓝 0))
    (hm : Tendsto (fun n => (m n : ℝ)*u n) atTop (𝓝 (s+t))) :
    ∃ i j : ℕ → ℕ, Tendsto (fun n => (i n : ℝ)*u n) atTop (𝓝 s) ∧
      Tendsto (fun n => (j n : ℝ)*u n) atTop (𝓝 t) ∧ ∀ᶠ n in atTop, m n = i n + j n := by
  let i := fun n => ⌊s / u n⌋₊
  have le (n) : (i n : ℝ)*u n ≤ s :=
    (le_div_iff₀ (hu n)).mp (Nat.floor_le (div_nonneg hs.le (hu n).le))
  have ge (n) : s - u n ≤ (i n : ℝ)*u n := by
    have e : s < ((i n : ℝ)+1)*u n := (div_lt_iff₀ (hu n)).mp (Nat.lt_floor_add_one _)
    linarith
  have li : Tendsto (fun n => (i n : ℝ)*u n) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => s - u n) atTop (𝓝 s) by simpa using hz.const_sub s)
      tendsto_const_nhds ge le
  have h : ∀ᶠ n in atTop, i n ≤ m n := by
    filter_upwards [hm.eventually (lt_mem_nhds (show s < s+t by linarith))] with n hn
    have e := le_of_mul_le_mul_right ((le n).trans (show s < (m n:ℝ)*u n from hn).le) (hu n)
    exact_mod_cast e
  refine ⟨i,fun n => m n - i n,li,?_,h.mono fun _ e => (Nat.add_sub_of_le e).symm⟩
  apply Tendsto.congr' _ (show Tendsto (fun n => (m n:ℝ)*u n - (i n:ℝ)*u n) atTop (𝓝 t) by
    simpa using hm.sub li)
  filter_upwards [h] with n hn
  rw [Nat.cast_sub hn,sub_mul]

lemma GridMajorant.comp (ha : GridMajorant U s A) (hb : GridMajorant U t B)
    (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) :
    GridMajorant U (s+t) (conv A B) := by
  intro u m hu hz hm
  obtain ⟨i,j,li,lj,e⟩ := round_split hs ht hu hz hm
  obtain ⟨F,a,hF,lF,eF⟩ := ha u i hu hz li
  obtain ⟨G,b,hG,lG,eG⟩ := hb u j hu hz lj
  refine ⟨fun n => conv (F n) (G n),a*b,fun n => (hF n).comp (hG n),
    KernelBound.limit hF hG lF lG,?_⟩
  filter_upwards [e,eF,eG,steps_pos hs li,steps_pos ht lj] with n h l r pi pj
  rw [h,grid_add ho (hu n) pi pj]
  exact (grid_good ho (hu n) pi).mono (grid_good ho (hu n) pj) (hF n) (hG n) l r

end LiYau.Interval
