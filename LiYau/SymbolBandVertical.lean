import LiYau.SymbolBandTests
import LiYau.SymbolSplitVertical
import LiYau.SymbolSplitBern

/-! # The localized vertical estimate and its dependence on the overlap -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)

open Curvature
variable [I.Boundaryless]

variable [IsLocallyFiniteMeasure μ] {Z : DiffusionSymbol I X}
  {ρ κ R N T c a t B ε δ : ℝ} {D S : Set X} {u : ℝ → X → ℝ}

def verticalFactor (T R κ c : ℝ) := 1+1000*T+2*|R| *T+4*κ/c

include s in
theorem scaled_vertical {σ : ℝ} (co : (A.calculus s Z).Commutes)
    (cd : (A.calculus s Z).CD (-R) ρ κ N) (n : 0 < N) (K : 0 ≤ κ)
    (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (i : 0 < a) (l : t ∈ Icc a T)
    (k : IsCompact D) (b : δ ≤ 1)
    (test : A.EnergyTest Z μ (c*T) D S (fun r => splitWeight A Z T c (u r)) (a/2) T δ ε σ)
    (P : ∀ r ∈ Icc (a/2) T, Integrable (S.indicator (A.pair (u r) (u r))) μ ∧
      (∫ x, S.indicator (A.pair (u r) (u r)) x ∂μ) ≤ B) :
    (∫ x in D, Z.pair (u t) (u t) x ∂μ)*σ^4 ≤ (verticalFactor T R κ c * B + ε)/(c*(a/2)) := by
  obtain ⟨g,J,d,kg,w,h,sub,tr,E⟩ := test
  have ht := i.trans_le l.1
  have H := ht.trans_le l.2
  have Q : ∀ r ∈ Icc (a/2) t, ∃ E : X → ℝ, Integrable E μ ∧ (∫ x, E x ∂μ) ≤ ε ∧
      ∀ x, splitWeight A Z T c (u r) x * max (J x - 1) 0 ≤ E x := by
    intro r hr
    obtain ⟨F,m,y,v⟩ := E r ⟨hr.1,hr.2.trans l.2⟩
    refine ⟨F,m,y,fun x => le_trans ?_ (v x)⟩
    have := A.pair_nonneg (u r) x
    have := Z.pair_nonneg (u r) x
    apply mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left b _) le_rfl)
    unfold splitWeight
    positivity
  have L := varying_time s tr co cd n K p C j e d kg w Q (half_pos i)
    ((half_lt_self i).trans_le l.1) l.2 sub P
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ L
  have M := (Z.pair_reg (j.slice ht) (j.slice ht)).continuous
  apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [l.1]) p.le) _
    (mul_nonneg (integral_nonneg (Z.pair_nonneg _)) (by positivity)) (mul_nonneg p.le (by linarith [l.1]))
  rw [← integral_indicator k.measurableSet,← integral_mul_const]
  apply integral_mono (((M.continuousOn.integrableOn_compact k).integrable_indicator k.measurableSet).mul_const _)
    ((M.mul ((d.mul d).mul (d.mul d)).continuous).integrable_of_hasCompactSupport
      kg.mul_right.mul_right.mul_left)
  intro x
  by_cases hx : x ∈ D
  · simp only [indicator_of_mem hx,Pi.mul_apply,h x hx]
    exact le_of_eq (by ring)
  simp only [indicator_of_notMem hx,zero_mul]
  exact mul_nonneg (Z.pair_nonneg _ _) (mul_self_nonneg _)

include s in
theorem tested_vertical (co : (A.calculus s Z).Commutes)
    (cd : (A.calculus s Z).CD (-R) ρ κ N) (n : 0 < N) (K : 0 ≤ κ)
    (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (i : 0 < a) (l : t ∈ Icc a T)
    (k : IsCompact D) (b : δ ≤ 1)
    (test : A.EnergyTest Z μ (c*T) D S (fun r => splitWeight A Z T c (u r)) (a/2) T δ ε)
    (P : ∀ r ∈ Icc (a/2) T, Integrable (S.indicator (A.pair (u r) (u r))) μ ∧
      (∫ x, S.indicator (A.pair (u r) (u r)) x ∂μ) ≤ B) :
    (∫ x in D, Z.pair (u t) (u t) x ∂μ) ≤ (verticalFactor T R κ c * B + ε)/(c*(a/2)) := by
  simpa only [one_pow,mul_one] using scaled_vertical s co cd n K p C j e i l k b test P

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem splitWeight_continuous (j : Smooth I (Ioi 0) u) (i : 0 < a) :
    ContinuousOn (fun r => splitWeight A Z T c (u r)).uncurry (Icc a t ×ˢ univ) := by
  intro x hx
  have L := i.trans_le hx.1.1
  exact ((continuousAt_const.mul (A.pair_smooth isOpen_Ioi j _ L _).continuousAt).add
    (continuousAt_const.mul (Z.pair_smooth isOpen_Ioi j _ L _).continuousAt)).continuousWithinAt

theorem vertical_scaling {Λ F : ℝ} (m : 1 ≤ Λ) (p : 0 < c) (i : 0 < a)
    (h : 0 < T) (b : 0 ≤ B) (e : 0 ≤ F) :
    (verticalFactor T R κ (c/Λ) * (B*F) + F)/(c/Λ*(a/2)) ≤
      ((verticalFactor T R κ c*B + 1)/(c*(a/2)))*Λ^2*F := by
  have k := zero_lt_one.trans_le m
  have D : verticalFactor T R κ (c/Λ)*B + 1 ≤ Λ*(verticalFactor T R κ c*B+1) := by
    unfold verticalFactor
    rw [div_div_eq_mul_div,show 4*κ*Λ/c = 4*κ/c*Λ by ring]
    linarith only [mul_le_mul_of_nonneg_right m
      (show 0 ≤ (1+1000*T+2*|R| *T)*B+1 by positivity)]
  have Q := mul_le_mul_of_nonneg_right D e
  apply le_trans (b:=(Λ*(verticalFactor T R κ c*B+1)*F)/(c/Λ*(a/2)))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [Q]
  exact le_of_eq (by field_simp)

include s in
/-- Moving from a central time window to a band with comparison constant Λ
costs Λ² and rescaling the plateau costs another Λ⁴. Only the horizontal energy in the larger band S enters. -/
theorem band_vertical {Λ F : ℝ} (co : (A.calculus s Z).Commutes)
    (cd : (A.calculus s Z).CD (-R) ρ κ N) (n : 0 < N) (K : 0 ≤ κ)
    (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ) (L : c*T ≤ 1)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (i : 0 < a) (l : t ∈ Icc a T)
    (k : IsCompact D) (sub : D ⊆ S) (m : 1 ≤ Λ) (b : 0 ≤ B) (h : 0 < F)
    (test : A.CollarTests μ D (S \ D) Λ) (O : A.OverlapOn Z Λ S)
    (P : ∀ r ∈ Icc (a/2) T, Integrable (S.indicator (A.pair (u r) (u r))) μ ∧
      (∫ x, S.indicator (A.pair (u r) (u r)) x ∂μ) ≤ B*F) :
    (∫ x in D, Z.pair (u t) (u t) x ∂μ) ≤
      ((verticalFactor T R κ c*B + 1)/(c*(a/2)))*Λ^6*F := by
  have M := zero_lt_one.trans_le m
  have H := (i.trans_le l.1).trans_le l.2
  have W : c/Λ*(2+1000*T) ≤ 2*ρ :=
    (mul_le_mul_of_nonneg_right (div_le_self p.le m) (by positivity)).trans C
  have U : c/Λ*T*Λ ≤ 1 := by rw [mul_right_comm,div_mul_cancel₀ _ M.ne']; exact L
  have Q := scaled_vertical s co cd n K (by positivity) W j e i l k le_rfl
    (test.local_test O m (by positivity) U sub h (splitWeight_continuous j (half_pos i))) P
  have Y := mul_le_mul_of_nonneg_right (Q.trans (vertical_scaling m p i H b h.le))
    (show 0 ≤ Λ^4 by positivity)
  rw [mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ M.ne',one_pow,mul_one] at Y
  exact Y.trans_eq (by ring)
end DiffusionSymbol
end
end LiYau
