import LiYau.SymbolBands
import LiYau.SymbolBandVertical
import LiYau.SymbolHeatTail

/-! # Trading localized heat decay against the cost of the cutoff -/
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
    {M T c B V F Λ : ℝ} {D : Set X}

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
    [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E] in
theorem splitCost_nonneg (m : 0 ≤ M) (h : 0 < T) (p : 0 < c) (x : X) :
    0 ≤ splitCost A Z T c M f x := by
  have := A.pair_nonneg f x
  have := Z.pair_nonneg f x
  unfold splitCost splitWeight
  positivity

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [LocallyCompactSpace X]
    [SecondCountableTopology X] [FiniteDimensional ℝ E] in
theorem band_cost (m : 0 ≤ M) (h : 0 < T) (p : 0 < c) (k : IsCompact D)
    (b : 0 ≤ B) (e : 0 < F) (l : 1 ≤ Λ)
    (H : Integrable (D.indicator (A.pair f f)) μ ∧ (∫ x, D.indicator (A.pair f f) x ∂μ) ≤ B*F)
    (U : Integrable (D.indicator (fun x => (f x)^2)) μ ∧
      (∫ x, D.indicator (fun x => (f x)^2) x ∂μ) ≤ B*F)
    (z : Continuous (Z.pair f f)) (q : (∫ x in D, Z.pair f f x ∂μ) ≤ V*Λ^6*F) :
    Integrable (D.indicator (splitCost A Z T c M f)) μ ∧
      Λ^3*Λ^2*(∫ x, D.indicator (splitCost A Z T c M f) x ∂μ) ≤
        (1000*T*B + 1000*c*T^2*V + 4*M*B)*(Λ^11*F) := by
  have L := zero_lt_one.trans_le l
  have j := k.measurableSet
  have I := (z.continuousOn.integrableOn_compact (μ:=μ) k).integrable_indicator j
  rw [← integral_indicator j] at q
  have E : D.indicator (splitCost A Z T c M f) =
      fun x => 1000*T*D.indicator (A.pair f f) x + 1000*c*T^2*D.indicator (Z.pair f f) x +
        4*M*D.indicator (fun x => (f x)^2) x := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx,splitCost,splitWeight]
  rw [E]
  have A₁ := H.1.const_mul (1000*T)
  have A₂ := I.const_mul (1000*c*T^2)
  have A₃ := U.1.const_mul (4*M)
  refine ⟨(A₁.add A₂).add A₃,?_⟩
  erw [integral_add (A₁.add A₂) A₃,integral_add A₁ A₂,integral_const_mul,
    integral_const_mul,integral_const_mul]
  have O : B*F ≤ B*Λ^6*F := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right b (one_le_pow₀ l)) e.le
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (H.2.trans O) (by positivity : 0 ≤ 1000*T))
    (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 1000*c*T^2)))
    (mul_le_mul_of_nonneg_left (U.2.trans O) (by positivity : 0 ≤ 4*M))) (by positivity))
  exact le_of_eq (by ring)

variable [CompleteSpace X] [μ.Regular] {ρ κ R N a ε : ℝ} {o : X} {u : ℝ → X → ℝ}
include s

/-- On the outer collar use c/Λ to bound the auxiliary energy. Then
on the inner collar use c, charging the factor Λ⁵ to the heat tail.
The first step loses Λ⁶, which explains the eleventh power in BandAt. -/
theorem band_test (d : A.SubunitDistance) (h : A.BandAt Z o T)
    (co : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ) (L : c*T ≤ 1)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (i : 0 < a) (H : 0 < T) (tail : A.HeatTail μ u o (a/2) T)
    (m : 0 ≤ M) (k : IsCompact D) (y : 0 < ε) :
    A.EnergyTest Z μ (c*T) D univ (fun r => splitCost A Z T c M (u r)) a T 0 ε := by
  obtain ⟨B,R₀,b,r,q⟩ := tail
  let V := (verticalFactor T R κ c*B + 1)/(c*(a/2))
  let Y := 1000*T*B + 1000*c*T^2*V + 4*M*B
  have P : 0 < |Y|+1 := by positivity
  obtain ⟨R',Λ,F,U,J,S,l,w,small,df,uj,js,sub,kj,ms,O,F₁,F₂⟩ :=
    two_collars s d h (by positivity : 0 < (ε/2)/(|Y|+1)) r k
  have W := zero_lt_one.trans_le w
  have W₁ : (c*T*Λ)^3 ≤ Λ^3 := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left W.le L) 3
  have E : ContinuousOn (fun r => splitCost A Z T c M (u r)).uncurry (Icc a T ×ˢ univ) := by
    intro x hx
    have H₁ := i.trans_le hx.1.1
    exact ((splitWeight_continuous (A:=A) (Z:=Z) (T:=T) (c:=c) j i x hx).add
      (continuousWithinAt_const.mul ((j _ H₁ _).continuousAt.continuousWithinAt.pow 2)))
  have P₀ (t) (ht : t ∈ Icc a T) :
      Integrable (J.indicator (splitCost A Z T c M (u t))) μ ∧
      Λ^3*Λ^2*(∫ x, J.indicator (splitCost A Z T c M (u t)) x ∂μ) ≤ ε/2 := by
    have t₀ : t ∈ Icc (a/2) T := ⟨(half_lt_self i).le.trans ht.1,ht.2⟩
    have t₁ := j.slice (i.trans_le ht.1)
    obtain ⟨G,Q⟩ := q R' l t t₀ J kj.measurableSet (js.trans sub)
    have Z₁ := band_vertical s co cd n K p C L j e i ht kj js w b (exp_pos _) F₂ O
      (fun r hr => (q R' l r hr S ms sub).1)
    obtain ⟨I,Q₁⟩ := band_cost m H p kj b (exp_pos _) w G Q (Z.pair_reg t₁ t₁).continuous Z₁
    refine ⟨I,Q₁.trans ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self Y).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)).trans ((le_div_iff₀ P).mp small)
  have O₀ : A.OverlapOn Z Λ U := (uj.trans js).trans O
  obtain ⟨g,Z₀,dg,tg,u₀,g₀,g₁,tr,q₀⟩ := F₁.global_test O₀ W.le (one_le_pow₀ w)
    W₁ y E (fun _ _ x => splitCost_nonneg m H p x) P₀ uj
  exact ⟨g,Z₀,dg,tg,u₀,fun x hx => g₀ x (df hx),g₁,tr,q₀⟩
end DiffusionSymbol
end
end LiYau
