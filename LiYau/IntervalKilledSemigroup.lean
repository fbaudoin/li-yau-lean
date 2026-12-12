import LiYau.IntervalRefinement

/-! # Chapman–Kolmogorov for interval survival at arbitrary positive times -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {s t : ℝ} {A : MatrixKernel}

lemma GridMajorant.dominates (h : GridMajorant U t A) (ho : IsOpen U) (ht : 0 < t) :
    killed U t ≤ A := by
  have l : Tendsto (fun n : ℕ => t/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨F,_,_,e,b⟩ := h (fun n => t/2^n) (fun n => 2^n) (fun _ => by positivity) l (by
    apply (tendsto_const_nhds (x := t)).congr'
    exact Eventually.of_forall fun n => by simp only [Nat.cast_pow,Nat.cast_ofNat]; field_simp)
  intro x y
  apply le_of_tendsto_of_tendsto (killed_limit ho ht x y) (e x y)
  filter_upwards [b] with n hn
  rw [dyadic_grid ho ht] at hn
  exact hn x y

lemma survive_majorant (ho : IsOpen U) (ht : 0 < t) (n : ℕ) :
    GridMajorant U t (survive U n t) := by
  induction n generalizing t with
  | zero => exact one_step_majorant ho ht
  | succ n ih =>
    have h := ih (half_pos ht)
    have e := h.comp h ho (half_pos ht) (half_pos ht)
    rw [add_halves] at e
    exact e

theorem killed_sub (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) :
    killed U (s+t) ≤ conv (killed U s) (killed U t) := by
  intro x y
  have l := KernelBound.limit (fun n => survive_good ho n hs) (fun n => survive_good ho n ht)
    (killed_limit ho hs) (killed_limit ho ht) x y
  apply ge_of_tendsto' l
  intro n
  exact ((survive_majorant ho hs n).comp (survive_majorant ho ht n) ho hs ht).dominates
    ho (add_pos hs ht) x y

/-- Insert the midpoint in whichever of the two time intervals contains it. -/
lemma killed_comp_le (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    conv (killed U s) (killed U t) ≤ survive U n (s+t) := by
  induction n generalizing s t with
  | zero =>
    exact ((killed_good ho hs).mono (killed_good ho ht) (survive_good ho 0 hs)
      (survive_good ho 0 ht) (killed_le_survive ho 0 hs) (killed_le_survive ho 0 ht)).trans
      (one_step_sub ho hs ht)
  | succ n ih =>
    let r := (s+t)/2
    have hr : 0 < r := half_pos (add_pos hs ht)
    have g := survive_good ho n hr
    have b := killed_good ho hr
    have d := killed_le_survive ho n hr
    change _ ≤ conv (survive U n r) (survive U n r)
    rcases lt_trichotomy s r with l|l|l
    · have h := sub_pos.mpr l
      have j := killed_good ho h
      have e : killed U t ≤ conv (killed U (r-s)) (killed U r) := by
        simpa only [show r-s+r = t by unfold r; ring] using killed_sub ho h hr
      apply le_trans ((killed_good ho hs).mono (killed_good ho ht)
        (killed_good ho hs) (j.comp b) le_rfl e)
      rw [← (killed_good ho hs).assoc j b]
      apply ((killed_good ho hs).comp j).mono b g g _ d
      simpa only [add_sub_cancel] using ih hs h
    · have e : t = r := by unfold r at *; linarith
      rw [l,e]
      exact b.mono b g g d d
    have h := sub_pos.mpr l
    have j := killed_good ho h
    have e : killed U s ≤ conv (killed U r) (killed U (s-r)) := by
      simpa only [add_sub_cancel] using killed_sub ho hr h
    apply le_trans ((killed_good ho hs).mono (killed_good ho ht)
      (b.comp j) (killed_good ho ht) e le_rfl)
    rw [b.assoc j (killed_good ho ht)]
    apply b.mono (j.comp (killed_good ho ht)) g g d _
    simpa only [show s-r+t = r by unfold r; ring] using ih h ht

theorem killed_semigroup (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    killed U (s+t) x y = ∫ z, killed U s x z * killed U t z y :=
  le_antisymm (killed_sub ho hs ht x y)
    (ge_of_tendsto' (killed_limit ho (add_pos hs ht) x y) fun n => killed_comp_le ho hs ht n x y)

theorem killed_ck (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    ENNReal.ofReal (killed U (s+t) x y) =
      ∫⁻ z in U, ENNReal.ofReal (killed U s x z) * ENNReal.ofReal (killed U t z y) := by
  rw [killed_semigroup ho hs ht,ofReal_integral_eq_lintegral_ofReal
    ((killed_good ho hs).int (killed_good ho ht) x y)
    (ae_of_all _ fun z => mul_nonneg (killed_nonneg _ _ _ _) (killed_nonneg _ _ _ _)),
    ← lintegral_indicator ho.measurableSet]
  apply lintegral_congr_ae
  apply ae_of_all
  intro z
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz]
    exact ENNReal.ofReal_mul (killed_nonneg U s x z)
  simp [hz,killed_zero t (show ¬ linked U z y from fun e => hz e.1)]

end LiYau.Interval
