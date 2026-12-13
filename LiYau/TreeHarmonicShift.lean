import LiYau.TreeLogLip

/-! # Translation of weakly harmonic functions and a logarithmic comparison -/
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}
variable [μ.IsOpenPosMeasure] [ProperSpace X] {h d} (P : Radial h d)
open Real
variable {v : X → ℝ}
variable (m : h.Intrinsic d) {R K : ℝ} (L : LinearGrowth μ R K) (hK : 0 ≤ K)


variable {M : ℝ}

omit [CompleteSpace F] [μ.IsOpenPosMeasure] [ProperSpace X] [SecondCountableTopology X]
  [μ.Regular] [SigmaFinite μ] in
theorem harmonic_shift (h : D.IsDirichlet) (w : D.WeakPoisson U v (fun _ => 0)) (c : ℝ) :
    D.WeakPoisson U (fun x => v x + c) (fun _ => 0) := by
  intro V o n k i
  obtain ⟨a,b,e,g,q⟩ := w V o n k i
  obtain ⟨u,j⟩ := h.oneOn k
  have t : ∀ᵐ x ∂μ, x ∈ V → D.j (c • u) x = c := by
    rw [map_smul]
    filter_upwards [j,Lp.coeFn_smul c (D.j u)] with x hx he h'
    rw [he,Pi.smul_apply,smul_eq_mul,hx (subset_closure h'),mul_one]
  refine ⟨a + c • u,b,?_,g,fun φ l => ?_⟩
  · rw [FormData.Matches,map_add]
    filter_upwards [e,ae_restrict_of_ae (Lp.coeFn_add (D.j a) (D.j (c • u))),
      ae_restrict_of_ae t,ae_restrict_mem o.measurableSet] with x he hj ht m
    rw [hj,Pi.add_apply,he,ht m]
  rw [map_add]
  change inner ℝ (D.j φ) b + (D.energy a φ + D.energy (c • u) φ) = 0
  rw [h.stronglyLocal V o φ l _ c t,add_zero]
  exact q φ l

omit [MetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] [μ.IsOpenPosMeasure] [ProperSpace X] in
theorem log_back {u v : ℝ} (p : 0 < u) (q : 0 < v) (a : u ≤ M) (b : v ≤ M) :
    |u-v| ≤ M * |log u - log v| := by
  have e (x y : ℝ) (i : 0 < x) (j : 0 < y) (l : x ≤ M) :
      x-y ≤ M * |log x-log y| := by
    have z := Real.log_le_sub_one_of_pos (div_pos j i)
    rw [Real.log_div j.ne' i.ne',le_sub_iff_add_le,le_div_iff₀ i] at z
    refine le_trans ?_ (mul_le_mul_of_nonneg_right l (abs_nonneg _))
    nlinarith [le_abs_self (log x - log y)]
  exact abs_sub_le_iff.mpr ⟨e u v p q a,by rw [abs_sub_comm (log u)]; exact e v u q p b⟩

end Tree
end
end LiYau
